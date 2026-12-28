/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.PointwiseC2AlphaOfApproximation

/-!
# Geometric facts in Savin's setting for the adapter to Theorem 7.1

In `SavinSetting` (`Boundary/Localization/SavinSetting.lean`), `F = ℝ^{m+1}`:

* `exists_frontier_ray`: a ray from an interior point leaves `Ω̄` through `∂Ω`;
* `exists_ne_zero_inner_eq_zero`: for `m ≥ 1` there is a nonzero tangential vector;
* `le_of_frontier_bound`: if `u ≤ K` on `∂Ω ∩ {x_n ≤ ρ}`, then `u ≤ K` on `Ω ∩ {x_n ≤ ρ}`
  (convexity along a tangential line through the point);
* `face_bounds`: the face quadratic `p` of the boundary data satisfies
  `ρ |y|² ≤ p(y, y) ≤ ρ⁻¹ |y|²` for tangential `y` ([S] p. 28: (7.4) and the expansion of
  `u|_{∂Ω}` at `0`, along boundary points `s y + t e`, `t ≤ s² |y|²/ρ`, as `s → 0`).
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.GlobalRegularity

open MongeAmpere.BoundaryLocalization MongeAmpere.BoundaryExpansion

variable {m : ℕ} {ρ μ lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin (m + 1))}
  {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-- A ray `t ↦ x + t v` (`t ≥ 0`) from `x ∈ Ω` meets `∂Ω` at some `t > 0`. -/
theorem exists_frontier_ray (hS : SavinSetting ρ μ lam Lam e Ω u) {x v : F} (hx : x ∈ Ω)
    (hv : v ≠ 0) : ∃ t : ℝ, 0 < t ∧ x + t • v ∈ frontier Ω := by
  set g : ℝ → F := fun t => x + t • v with hg
  have hgc : Continuous g := by fun_prop
  set S : Set ℝ := Ici 0 ∩ g ⁻¹' closure Ω with hSdef
  have hSc : IsClosed S := isClosed_Ici.inter (isClosed_closure.preimage hgc)
  have hg0 : g 0 = x := by simp only [hg, zero_smul, add_zero]
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, by rw [mem_preimage, hg0]; exact subset_closure hx⟩
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hSb : BddAbove S := by
    refine ⟨(‖x‖ + 1 / ρ) / ‖v‖, fun t ht => ?_⟩
    have h1 := hS.norm_le_of_mem_closure ht.2
    have h2 : ‖t • v‖ ≤ ‖x + t • v‖ + ‖x‖ := by
      have := norm_sub_le (x + t • v) x
      rwa [add_sub_cancel_left] at this
    rw [norm_smul, Real.norm_of_nonneg ht.1] at h2
    rw [le_div_iff₀ hvpos]
    simp only [hg] at h1
    linarith
  -- an interior point of the ray can be pushed further
  have hpush : ∀ t ∈ S, g t ∈ Ω → ∃ t' ∈ S, t < t' := by
    intro t ht hΩ
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hS.isOpen.preimage hgc) t hΩ
    refine ⟨t + ε / 2, ⟨mem_Ici.2 (by linarith [mem_Ici.1 ht.1]), subset_closure (hball ?_)⟩,
      by linarith⟩
    rw [Real.ball_eq_Ioo, mem_Ioo]; constructor <;> linarith
  set T := sSup S with hT
  have hTS : T ∈ S := hSc.csSup_mem ⟨0, h0⟩ hSb
  refine ⟨T, ?_, ?_⟩
  · obtain ⟨t', ht', ht'0⟩ := hpush 0 h0 (by rw [hg0]; exact hx)
    exact ht'0.trans_le (le_csSup hSb ht')
  · rw [hS.isOpen.frontier_eq]
    refine ⟨hTS.2, fun hΩ => ?_⟩
    obtain ⟨t', ht', hlt⟩ := hpush T hTS hΩ
    exact absurd (le_csSup hSb ht') (not_le.2 hlt)

/-- For `m ≥ 1` there is a nonzero vector orthogonal to `e`. -/
theorem exists_ne_zero_inner_eq_zero (hm : 1 ≤ m) (e : F) : ∃ v : F, v ≠ 0 ∧ ⟪v, e⟫ = 0 := by
  rcases eq_or_ne e 0 with rfl | he
  · obtain ⟨v, hv⟩ := exists_ne (0 : F)
    exact ⟨v, hv, inner_zero_right _⟩
  set K : Submodule ℝ F := ℝ ∙ e
  have h1 := K.finrank_add_finrank_orthogonal
  have h2 : Module.finrank ℝ K ≤ 1 := (finrank_span_singleton he).le
  rw [finrank_euclideanSpace_fin] at h1
  have h3 : 0 < Module.finrank ℝ Kᗮ := by omega
  obtain ⟨w, hw⟩ := Module.finrank_pos_iff_exists_ne_zero.1 h3
  refine ⟨(w : F), fun h => hw (Subtype.ext h), ?_⟩
  have := (Submodule.mem_orthogonal_singleton_iff_inner_right).1 w.property
  rw [real_inner_comm]; exact this

/-- If `u ≤ K` on `∂Ω ∩ {x_n ≤ ρ}`, then `u ≤ K` on `Ω ∩ {x_n ≤ ρ}`: convexity along a
tangential line, whose two exit points lie at the same height. -/
theorem le_of_frontier_bound (hS : SavinSetting ρ μ lam Lam e Ω u) (hm : 1 ≤ m) {K : ℝ}
    (hup : ∀ y ∈ frontier Ω, ⟪y, e⟫ ≤ ρ → u y ≤ K) {x : F} (hx : x ∈ Ω)
    (hxn : ⟪x, e⟫ ≤ ρ) : u x ≤ K := by
  obtain ⟨v, hv, hve⟩ := exists_ne_zero_inner_eq_zero hm e
  obtain ⟨t₁, ht₁, h₁⟩ := exists_frontier_ray hS hx hv
  obtain ⟨t₂, ht₂, h₂⟩ := exists_frontier_ray hS hx (neg_ne_zero.2 hv)
  have hn : ∀ t : ℝ, ∀ w : F, ⟪w, e⟫ = 0 → ⟪x + t • w, e⟫ = ⟪x, e⟫ := fun t w hw => by
    rw [inner_add_left, inner_smul_left, hw, mul_zero, add_zero]
  have hve' : ⟪-v, e⟫ = 0 := by rw [inner_neg_left, hve, neg_zero]
  have hu₁ := hup _ h₁ (by rw [hn t₁ v hve]; exact hxn)
  have hu₂ := hup _ h₂ (by rw [hn t₂ (-v) hve']; exact hxn)
  have hs : 0 < t₁ + t₂ := by linarith
  set a := t₂ / (t₁ + t₂)
  set b := t₁ / (t₁ + t₂)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hab : a + b = 1 := by simp only [a, b]; field_simp; ring
  have hcomb : a • (x + t₁ • v) + b • (x + t₂ • -v) = x := by
    have hc : a * t₁ - b * t₂ = 0 := by simp only [a, b]; field_simp; ring
    calc a • (x + t₁ • v) + b • (x + t₂ • -v) = (a + b) • x + (a * t₁ - b * t₂) • v := by
          module
      _ = x := by rw [hab, hc, one_smul, zero_smul, add_zero]
  have := hS.convexOn.2 (frontier_subset_closure h₁) (frontier_subset_closure h₂) ha hb hab
  rw [hcomb] at this
  calc u x ≤ a * u (x + t₁ • v) + b * u (x + t₂ • -v) := this
    _ ≤ a * K + b * K := by gcongr
    _ = K := by rw [← add_mul, hab, one_mul]

/-- `u` is bounded by `ρ⁻³` on `Ω ∩ {x_n ≤ ρ}` given the upper separation on `∂Ω ∩ {x_n ≤ ρ}`. -/
theorem le_of_sep_upper (hS : SavinSetting ρ μ lam Lam e Ω u) (hm : 1 ≤ m)
    (hup : ∀ y ∈ frontier Ω, ⟪y, e⟫ ≤ ρ → u y ≤ ρ⁻¹ * ‖y‖ ^ 2) {x : F} (hx : x ∈ Ω)
    (hxn : ⟪x, e⟫ ≤ ρ) : u x ≤ ρ⁻¹ * (1 / ρ) ^ 2 := by
  refine le_of_frontier_bound hS hm (fun y hy hyn => (hup y hy hyn).trans ?_) hx hxn
  have := hS.norm_le_of_mem_closure (frontier_subset_closure hy)
  have hρ := hS.rho_pos
  gcongr

/-- **Face bounds** ([S] p. 28): if `ρ |x|² ≤ u ≤ ρ⁻¹ |x|²` on `∂Ω ∩ {x_n ≤ ρ}` and
`|u - p(x', x')| ≤ M |x|^{2+α}` on `∂Ω ∩ B_ρ`, then `ρ |y|² ≤ p(y, y) ≤ ρ⁻¹ |y|²` for every
tangential `y`. -/
theorem face_bounds (hS : SavinSetting ρ μ lam Lam e Ω u) {α M : ℝ} (hα : 0 < α) (hM : 0 ≤ M)
    {Bp : F →L[ℝ] F →L[ℝ] ℝ}
    (hsep : ∀ x ∈ frontier Ω, ⟪x, e⟫ ≤ ρ → ρ * ‖x‖ ^ 2 ≤ u x ∧ u x ≤ ρ⁻¹ * ‖x‖ ^ 2)
    (hp : ∀ x ∈ frontier Ω, ‖x‖ < ρ →
      |u x - Bp (tanPart e x) (tanPart e x)| ≤ M * ‖x‖ ^ (2 + α))
    {y : F} (hy : ⟪y, e⟫ = 0) : ρ * ‖y‖ ^ 2 ≤ Bp y y ∧ Bp y y ≤ ρ⁻¹ * ‖y‖ ^ 2 := by
  have hρ := hS.rho_pos
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  set a := ‖y‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 hy0
  set K := 4 * M * a ^ 2 * (2 * a) ^ α with hK
  have hK0 : 0 ≤ K := by positivity
  have key : ∀ s : ℝ, 0 < s → s * a < ρ / 2 →
      ρ * a ^ 2 - K * s ^ α ≤ Bp y y ∧
        Bp y y ≤ ρ⁻¹ * a ^ 2 + ρ⁻¹ ^ 3 * a ^ 4 * s ^ 2 + K * s ^ α := by
    intro s hs hsa
    set z : F := s • y with hz
    have hze : ⟪z, e⟫ = 0 := by rw [hz, inner_smul_left, hy, mul_zero]
    have hzn : ‖z‖ = s * a := by rw [hz, norm_smul, Real.norm_of_nonneg hs.le]
    have hzT : z + ρ • e ∈ closure Ω := by
      refine subset_closure (hS.ball_subset ?_)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right, hzn]; linarith
    obtain ⟨t, ⟨ht0, htρ⟩, hfr⟩ := hS.exists_frontier_on_line hze hρ.le hzT
    set x := z + t • e with hx
    have hee := hS.inner_self_e
    have hxe : ⟪x, e⟫ = t := by
      rw [hx, inner_add_left, hze, inner_smul_left, hee]; simp
    have hxn2 : ‖x‖ ^ 2 = s ^ 2 * a ^ 2 + t ^ 2 := by
      have h := norm_add_sq_real z (t • e)
      rw [inner_smul_right, hze, mul_zero, mul_zero, add_zero, hzn, norm_smul, hS.norm_e,
        mul_one, Real.norm_eq_abs, sq_abs] at h
      rw [hx, h]; ring
    have h2ρ := hS.two_rho_inner_le hfr
    rw [hxe, hxn2] at h2ρ
    have htt : ρ * t ≤ s ^ 2 * a ^ 2 := by nlinarith
    have hts : t ≤ s * a / 2 := by
      have h1 : s ^ 2 * a ^ 2 ≤ (s * a) * (ρ / 2) := by
        have := mul_le_mul_of_nonneg_left hsa.le (by positivity : 0 ≤ s * a)
        nlinarith
      have h2 : ρ * t ≤ ρ * (s * a / 2) := by nlinarith
      exact le_of_mul_le_mul_left h2 hρ
    have hxn : ‖x‖ ≤ 2 * (s * a) := by
      have h1 : ‖x‖ ^ 2 ≤ (2 * (s * a)) ^ 2 := by rw [hxn2]; nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
    have hxρ : ‖x‖ < ρ := by linarith
    have htan : tanPart e x = z := by
      rw [tanPart, hxe, hx, add_sub_cancel_right]
    have hBz : Bp z z = s ^ 2 * Bp y y := by
      rw [hz]
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    have hpx := hp x hfr hxρ
    rw [htan, hBz] at hpx
    have hsx := hsep x hfr (by rw [hxe]; exact htρ)
    -- the error term
    have herr : M * ‖x‖ ^ (2 + α) ≤ s ^ 2 * (K * s ^ α) := by
      have h1 : ‖x‖ ^ (2 + α) ≤ (2 * (s * a)) ^ (2 + α) :=
        Real.rpow_le_rpow (norm_nonneg _) hxn (by linarith)
      have h2 : (2 * (s * a)) ^ (2 + α) = 4 * s ^ 2 * a ^ 2 * ((2 * a) ^ α * s ^ α) := by
        rw [rpow_two_add_eq (by positivity) hα.le,
          show 2 * (s * a) = (2 * a) * s by ring, Real.mul_rpow (by positivity) hs.le]
        ring
      calc M * ‖x‖ ^ (2 + α) ≤ M * (2 * (s * a)) ^ (2 + α) := by gcongr
        _ = s ^ 2 * (K * s ^ α) := by rw [h2, hK]; ring
    rw [abs_le] at hpx
    have hs2 : 0 < s ^ 2 := by positivity
    constructor
    · have : s ^ 2 * (ρ * a ^ 2 - K * s ^ α) ≤ s ^ 2 * Bp y y := by
        have h3 : ρ * (s ^ 2 * a ^ 2) ≤ ρ * ‖x‖ ^ 2 := by
          rw [hxn2]; nlinarith
        nlinarith [hsx.1, hpx.2]
      exact le_of_mul_le_mul_left this hs2
    · have : s ^ 2 * Bp y y ≤ s ^ 2 * (ρ⁻¹ * a ^ 2 + ρ⁻¹ ^ 3 * a ^ 4 * s ^ 2 + K * s ^ α) := by
        have ht2 : t ^ 2 ≤ (s ^ 2 * a ^ 2 / ρ) ^ 2 := by
          have : t ≤ s ^ 2 * a ^ 2 / ρ := by rw [le_div_iff₀ hρ]; linarith
          exact pow_le_pow_left₀ ht0 this 2
        have h4 : ρ⁻¹ * ‖x‖ ^ 2 ≤ s ^ 2 * (ρ⁻¹ * a ^ 2 + ρ⁻¹ ^ 3 * a ^ 4 * s ^ 2) := by
          rw [hxn2]
          have : ρ⁻¹ * t ^ 2 ≤ ρ⁻¹ * (s ^ 2 * a ^ 2 / ρ) ^ 2 := by gcongr
          have e1 : ρ⁻¹ * (s ^ 2 * a ^ 2 / ρ) ^ 2 = s ^ 2 * (ρ⁻¹ ^ 3 * a ^ 4 * s ^ 2) := by
            field_simp
          nlinarith
        nlinarith [hsx.2, hpx.1]
      exact le_of_mul_le_mul_left this hs2
  -- let `s → 0`
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s * a < ρ / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ρ / (2 * a) by positivity)] with s hs
    refine ⟨hs.1, ?_⟩
    have := hs.2
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hcont : Continuous fun s : ℝ => s ^ α := Real.continuous_rpow_const hα.le
  have hlim1 : Tendsto (fun s : ℝ => ρ * a ^ 2 - K * s ^ α) (𝓝[>] 0) (𝓝 (ρ * a ^ 2)) := by
    have hc : Continuous fun s : ℝ => ρ * a ^ 2 - K * s ^ α :=
      continuous_const.sub (continuous_const.mul hcont)
    have := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.zero_rpow hα.ne'] using this
  have hlim2 : Tendsto (fun s : ℝ => ρ⁻¹ * a ^ 2 + ρ⁻¹ ^ 3 * a ^ 4 * s ^ 2 + K * s ^ α)
      (𝓝[>] 0) (𝓝 (ρ⁻¹ * a ^ 2)) := by
    have hc : Continuous fun s : ℝ => ρ⁻¹ * a ^ 2 + ρ⁻¹ ^ 3 * a ^ 4 * s ^ 2 + K * s ^ α :=
      (continuous_const.add (continuous_const.mul (continuous_pow 2))).add
        (continuous_const.mul hcont)
    have := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Real.zero_rpow hα.ne'] using this
  constructor
  · exact le_of_tendsto hlim1 (hev.mono fun s hs => (key s hs.1 hs.2).1)
  · exact ge_of_tendsto hlim2 (hev.mono fun s hs => (key s hs.1 hs.2).2)

end MongeAmpere.GlobalRegularity

end
