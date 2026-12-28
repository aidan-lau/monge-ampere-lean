/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.LinearizedHarnack.CriticalDensity
public import MongeAmpere.LinearizedHarnack.CenteredInkSpots
public import MongeAmpere.LinearizedHarnack.ShrinkingRadii

/-!
# One step of the power decay

Step (C) of the shrinking-sections route for [Le] (N. Q. Le, arXiv:1603.04763) Thm 5.3:
`exists_power_decay_step`, conditional on `exists_abs_pow_le_volume_subdifferentialImage` (`h28`),
`exists_volume_section_bounds` (`h46`), `existsUnique_dirichlet_isMongeAmpereMeasure` (`h213`),
`contactSet_eq_singleton_or_exposedPoints_eq_empty` (`h410`),
`exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure` (`hcaf`),
`exists_section_half_subset_homothety_image` (`h338`), verbatim. With the reference sections
`R_k = S(x₀, ρ_k h)` (`ρ_k ∈ [1/2, 1]` for `k ≥ k₀`, `exists_shrinking_radii`) and
`E_k = {v > M^k} ∩ R_k`: `(1 + γ) |E_{k+1}| ≤ |E_k|` for `k ≥ k₀`, when `S(x₀, K̄h) ⋐ Ω`, `v ≥ 0` is
a `C²` supersolution on `S(x₀, K̄h)` and `v ≤ 1` somewhere in `S(x₀, h)`.

Proof: growing ink spots for full centred sections (`exists_centered_ink_spots`) with `A = E_{k+1}`,
`B = E_k`. A `δ`-dense section `S(x, t)`, `x ∈ E_{k+1}`, `t ≤ θh`, has `v > M^k` by critical density
(`exists_critical_density`, on `S(x, t)` with `S(x, 2t) ⋐ Ω`), so `t < θ q^k h` by smallness
(`lt_pow_mul_of_forall_lt`, with engulfing `S(x₀, h) ⊆ S(x, θh)`), so `S(x, t) ⊆ R_k` by the
power-law inclusion (`exists_inclusion_rpow`, with `c₀ (ρ_k - ρ_{k+1})^{p₁} = θ q^k`). The section
`S(x, θh)` is never `δ`-dense: it contains `S(x₀, h)`, where `v ≤ 1` somewhere.
-/

public section

open Matrix Set Metric Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace MongeAmpere.LinearizedHarnack

open MongeAmpere.Compat MongeAmpere.SectionGeometry

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option linter.unusedVariables false in
/-- **One step of the power decay** ([Le] Thm 5.3, step (C) of the shrinking-sections route),
conditional on `h28`, `h46`, `h213`, `h410`, `hcaf`, `h338`, verbatim; see the module docstring.
The constants `M > 1`, `γ > 0`, `K̄ ≥ 2` (named `Kb`), `k₀` and `ρ` depend only on
`d, λ, Λ`. -/
theorem exists_power_decay_step
    (h28 : ∀ {d : ℕ}, 1 ≤ d →
      ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
        ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → (∀ x ∈ frontier Ω, u x = 0) →
        ∀ x ∈ Ω, ENNReal.ofReal (|u x| ^ d) ≤
          ENNReal.ofReal (C * Metric.diam Ω ^ (d - 1) * Metric.infDist x (frontier Ω)) *
            volume (subdifferentialImage Ω u Ω))
    (h46 : ∀ {d : ℕ} {lam Λ : ℝ}, 0 < lam → lam ≤ Λ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ)
          (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
          IsOpen G → Convex ℝ G → ConvexOn ℝ G V → ContDiffOn ℝ 2 V G →
          (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
          x ∈ G → 0 < t → Bornology.IsBounded (mongeAmpereSection G V x t) →
          closure (mongeAmpereSection G V x t) ⊆ G →
          c * t ^ ((d : ℝ) / 2) ≤ (volume (mongeAmpereSection G V x t)).toReal ∧
            (volume (mongeAmpereSection G V x t)).toReal ≤ C * t ^ ((d : ℝ) / 2))
    (h213 : ∀ {d : ℕ} (hd : 1 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
      (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_convex : Convex ℝ Ω)
      (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ : μ Ω < ⊤)
      (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ),
      (∃ u : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧
        IsMongeAmpereMeasure Ω u μ ∧ ∀ x ∈ frontier Ω, u x = ℓ x) ∧
      ∀ u v : EuclideanSpace ℝ (Fin d) → ℝ,
        ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → IsMongeAmpereMeasure Ω u μ →
        (∀ x ∈ frontier Ω, u x = ℓ x) →
        ConvexOn ℝ Ω v → ContinuousOn v (closure Ω) → IsMongeAmpereMeasure Ω v μ →
        (∀ x ∈ frontier Ω, v x = ℓ x) →
        EqOn u v (closure Ω))
    (h410 : ∀ {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
      (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_convex : Convex ℝ Ω)
      {u : EuclideanSpace ℝ (Fin d) → ℝ} {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
      (hu : ConvexOn ℝ Ω u)
      (hMA : ∀ A ⊆ Ω, MeasurableSet A →
        ENNReal.ofReal lam * volume A ≤ volume (subdifferentialImage Ω u A) ∧
          volume (subdifferentialImage Ω u A) ≤ ENNReal.ofReal Λ * volume A)
      {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Ω) (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
      (hℓ_le : ∀ y ∈ Ω, ℓ y ≤ u y) (hℓ_eq : ℓ x₀ = u x₀),
      (∃ z, {y | y ∈ Ω ∧ u y = ℓ y} = {z}) ∨
        Set.exposedPoints ℝ {y | y ∈ Ω ∧ u y = ℓ y} = ∅)
    (hcaf : ∀ {d : ℕ} {lam Λ D ϱ : ℝ} {γ K : ℝ≥0}
      (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hγ : γ ∈ Ioo (0 : ℝ≥0) 1) (hϱ : 0 < ϱ),
      ∃ C : ℝ≥0, ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V F : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
        StrictConvexOn ℝ G V → ContinuousOn V (closure G) → (∀ x ∈ frontier G, V x = 0) →
        (∀ x ∈ G, lam ≤ F x ∧ F x ≤ Λ) → HolderNormLE 0 γ G F K →
        IsMongeAmpereMeasure G V (volume.withDensity fun x => ENNReal.ofReal (F x)) →
        ContDiffOn ℝ 2 V G ∧
          (∀ x ∈ G, ϱ < Metric.infDist x (frontier G) → ‖iteratedFDeriv ℝ 2 V x‖ ≤ C) ∧
          HolderOnWith C γ (iteratedFDeriv ℝ 2 V)
            {x | x ∈ G ∧ ϱ < Metric.infDist x (frontier G)})
    (h338 : ∀ {d : ℕ} {lam Λ D : ℝ}, 0 < lam → lam ≤ Λ →
      ∃ δ t_g : ℝ, δ ∈ Ioo 0 1 ∧ t_g ∈ Ioc 0 1 ∧
        ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ),
          IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
          ConvexOn ℝ G V → ContDiffOn ℝ 2 V G → ContinuousOn V (closure G) →
          (∀ y ∈ frontier G, V y = 0) →
          (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ t : ℝ, 0 < t → t ≤ t_g →
            closure (mongeAmpereSection G V x t) ⊆ G ∧
              mongeAmpereSection G V x (t / 2) ⊆
                AffineMap.homothety x (1 - δ) '' mongeAmpereSection G V x t)
    (hd : 1 ≤ d) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ (M γ Kb : ℝ) (k₀ : ℕ) (ρ : ℕ → ℝ), 1 < M ∧ 0 < γ ∧ 2 ≤ Kb ∧ (∀ k, 1 / 2 ≤ ρ k) ∧
      (∀ k, k₀ ≤ k → ρ k ≤ 1) ∧
      ∀ (Ω : Set E) (u v : E → ℝ) (x₀ : E) (h : ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        x₀ ∈ Ω → 0 < h → Bornology.IsBounded (mongeAmpereSection Ω u x₀ (Kb * h)) →
        closure (mongeAmpereSection Ω u x₀ (Kb * h)) ⊆ Ω →
        ContDiffOn ℝ 2 v (mongeAmpereSection Ω u x₀ (Kb * h)) →
        (∀ y ∈ mongeAmpereSection Ω u x₀ (Kb * h), 0 ≤ v y) →
        (∀ y ∈ mongeAmpereSection Ω u x₀ (Kb * h),
          ∑ i, ∑ j, (hessianMatrix u y).adjugateᵀ i j * hessianMatrix v y i j ≤ 0) →
        (∃ z ∈ mongeAmpereSection Ω u x₀ h, v z ≤ 1) →
        ∀ k : ℕ, k₀ ≤ k →
          (1 + ENNReal.ofReal γ) *
              volume {y | y ∈ mongeAmpereSection Ω u x₀ (ρ (k + 1) * h) ∧ M ^ (k + 1) < v y} ≤
            volume {y | y ∈ mongeAmpereSection Ω u x₀ (ρ k * h) ∧ M ^ k < v y} := by
  obtain ⟨δ, M, hδ, hδ1, hM, hcrit⟩ :=
    exists_critical_density h28 h46 h213 h410 hcaf h338 hd hlam hlamΛ
  obtain ⟨θ, Kb, Cd, hθ, hKb, hCd, hink⟩ :=
    exists_centered_ink_spots h28 h46 h338 hd hlam hlamΛ
  obtain ⟨c₀, p₁, hc₀, hp₁, hincl⟩ := exists_inclusion_rpow h28 h46 h338 hd hlam hlamΛ
  obtain ⟨q, hq2, hq1, hδq⟩ := exists_ring_factor hδ hδ1.le (m := d) (by omega)
  have hq0 : 0 < q := by linarith
  have hθ0 : 0 < θ := by linarith
  obtain ⟨k₀, ρ, hρ2, hρdec, hρ1, hρσ⟩ := exists_shrinking_radii hθ0 hc₀ hp₁ hq0 hq1
  refine ⟨M, δ / Cd, Kb, k₀, ρ, hM, div_pos hδ hCd, hKb, hρ2, hρ1,
    fun Ω u v x₀ h hΩo hΩc hu hu2 hdet hx₀ hh hb hcl hv2 hv0 hL hz k hk => ?_⟩
  obtain ⟨z, hzS, hvz⟩ := hz
  obtain ⟨hE, hrest⟩ := hink Ω u hΩo hΩc hu hu2 hdet
  obtain ⟨hcpt, hgrow⟩ := hrest x₀ h hx₀ hh hb hcl
  have huc : ContinuousOn u Ω := hu2.continuousOn
  set SK := mongeAmpereSection Ω u x₀ (Kb * h) with hSK
  have h2K : mongeAmpereSection Ω u x₀ (2 * h) ⊆ SK :=
    mongeAmpereSection_mono (by nlinarith)
  have hb2 : Bornology.IsBounded (mongeAmpereSection Ω u x₀ (2 * h)) := hb.subset h2K
  have hcl2 : closure (mongeAmpereSection Ω u x₀ (2 * h)) ⊆ Ω := (closure_mono h2K).trans hcl
  have hSKΩ : SK ⊆ Ω := mongeAmpereSection_subset _ _ _ _
  -- critical density at small sections centred in `S(x₀, h)`
  have hcritx : ∀ x ∈ mongeAmpereSection Ω u x₀ h, ∀ s, 0 < s → s ≤ 2 * θ * h → ∀ n : ℕ,
      ENNReal.ofReal (1 - δ) * volume (mongeAmpereSection Ω u x s) <
        volume {y | y ∈ mongeAmpereSection Ω u x s ∧ M ^ (n + 1) < v y} →
      ∀ y ∈ mongeAmpereSection Ω u x s, M ^ n < v y := by
    intro x hx s hs hsθ n hn
    obtain ⟨hbx, hclx⟩ := hcpt x hx (2 * s) (by linarith)
    have hsub : mongeAmpereSection Ω u x (2 * s) ⊆ SK := subset_closure.trans hclx
    exact hcrit Ω u v x s hΩo hΩc hu hu2 hdet hx.1 hs hbx (hclx.trans hSKΩ) (hv2.mono hsub)
      (fun y hy => hv0 y (hsub hy)) (fun y hy => hL y (hsub hy)) n hn
  -- smallness at centres in `S(x₀, h)`
  have hsmall : ∀ x ∈ mongeAmpereSection Ω u x₀ h, ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ θ * h →
      (∀ y ∈ mongeAmpereSection Ω u x t, M ^ n < v y) → t < θ * q ^ n * h := by
    intro x hx n t ht htθ hvt
    have hxΩ : x ∈ Ω := hx.1
    set T := θ * h / q with hT
    have hqT : q * T = θ * h := by rw [hT]; field_simp
    have hT2 : T ≤ 2 * θ * h := by
      rw [hT, div_le_iff₀ hq0]; nlinarith [mul_pos hθ0 hh]
    have hzT : z ∈ mongeAmpereSection Ω u x (q * T) := by
      rw [hqT]; exact hE x₀ h hx₀ hh hb2 hcl2 x hx hzS
    have hres := lt_pow_mul_of_forall_lt (μ := volume) (sec := mongeAmpereSection Ω u x)
      (v := v) (T := T) (m := d) hM hq0 hq1 (fun s s' hss' => mongeAmpereSection_mono hss')
      (fun s hs _ => ((isOpen_mongeAmpereSection hΩo huc x s).measure_pos volume
        ⟨x, mem_mongeAmpereSection_self hxΩ hs⟩).ne')
      (fun s hs hsT => (hcpt x hx s (by nlinarith [mul_pos hθ0 hh])).1.measure_lt_top.ne)
      (fun s hs _ => ofReal_pow_mul_volume_le hΩc hu hxΩ hq0 hq1.le)
      hδq (fun s hs hsT => hcritx x hx s hs (hsT.trans hT2)) hzT hvz n t ht
      (htθ.trans (by rw [hT, le_div_iff₀ hq0]; nlinarith [mul_pos hθ0 hh])) hvt
    calc t < q ^ (n + 1) * T := hres
      _ = θ * q ^ n * h := by rw [hT, pow_succ]; field_simp
  -- the level sets
  have hρk1 : ρ (k + 1) ≤ 1 := (hρdec k).le.trans (hρ1 k hk)
  have hρk : ρ k ≤ 1 := hρ1 k hk
  have hRsub : ∀ j, ρ j ≤ 1 → mongeAmpereSection Ω u x₀ (ρ j * h) ⊆ SK := fun j hj =>
    mongeAmpereSection_mono (by nlinarith)
  have hvc : ContinuousOn v SK := hv2.continuousOn
  have hopen : ∀ (j n : ℕ), ρ j ≤ 1 →
      IsOpen {y | y ∈ mongeAmpereSection Ω u x₀ (ρ j * h) ∧ M ^ n < v y} := by
    intro j n hj
    exact (hvc.mono (hRsub j hj)).isOpen_inter_preimage
      (isOpen_mongeAmpereSection hΩo huc x₀ _) isOpen_Ioi
  set A := {y | y ∈ mongeAmpereSection Ω u x₀ (ρ (k + 1) * h) ∧ M ^ (k + 1) < v y} with hAdef
  set B := {y | y ∈ mongeAmpereSection Ω u x₀ (ρ k * h) ∧ M ^ k < v y} with hBdef
  have hAS : A ⊆ mongeAmpereSection Ω u x₀ h := fun y hy =>
    mongeAmpereSection_mono (by nlinarith) hy.1
  have hAB : A ⊆ B := fun y hy =>
    ⟨mongeAmpereSection_mono (by nlinarith [hρdec k]) hy.1,
      lt_trans (pow_lt_pow_right₀ hM (Nat.lt_succ_self k)) hy.2⟩
  have hdens : ∀ x ∈ A, ∀ s, 0 < s → s ≤ θ * h →
      volume (mongeAmpereSection Ω u x s \ A) <
        ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x s) →
      ∀ y ∈ mongeAmpereSection Ω u x s, M ^ k < v y := by
    intro x hx s hs hsθ hlt
    have hfin := ((hcpt x (hAS hx) s (by nlinarith [mul_pos hθ0 hh])).1.measure_lt_top
      (μ := volume)).ne
    refine hcritx x (hAS hx) s hs (by nlinarith [mul_pos hθ0 hh]) k ?_
    calc ENNReal.ofReal (1 - δ) * volume (mongeAmpereSection Ω u x s)
        < volume (mongeAmpereSection Ω u x s ∩ A) :=
          ofReal_one_sub_mul_lt_volume_inter (hopen _ _ hρk1).measurableSet hfin hδ1.le hlt
      _ ≤ volume {y | y ∈ mongeAmpereSection Ω u x s ∧ M ^ (k + 1) < v y} :=
          measure_mono fun y hy => ⟨hy.1, hy.2.2⟩
  have htop : ∀ x ∈ A, ¬ volume (mongeAmpereSection Ω u x (θ * h) \ A) <
      ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x (θ * h)) := by
    intro x hx hlt
    have hzx : z ∈ mongeAmpereSection Ω u x (θ * h) := hE x₀ h hx₀ hh hb2 hcl2 x (hAS hx) hzS
    have := hdens x hx (θ * h) (by positivity) le_rfl hlt z hzx
    exact absurd hvz (not_le.2 (lt_of_le_of_lt (one_le_pow₀ hM.le) this))
  have hinB : ∀ x ∈ A, ∀ s, 0 < s → s ≤ θ * h →
      volume (mongeAmpereSection Ω u x s \ A) <
        ENNReal.ofReal δ * volume (mongeAmpereSection Ω u x s) →
      mongeAmpereSection Ω u x s ⊆ B := by
    intro x hx s hs hsθ hlt y hy
    have hvs := hdens x hx s hs hsθ hlt
    have hst := hsmall x (hAS hx) k s hs hsθ hvs
    have hsub := hincl Ω u x₀ h hΩo hΩc hu hu2 hdet hx₀ hh hb2 hcl2 (ρ (k + 1)) (ρ k)
      (by linarith [hρ2 (k + 1)]) (hρdec k) hρk x hx.1
    rw [hρσ k] at hsub
    exact ⟨hsub (mongeAmpereSection_mono (by nlinarith) hy), hvs y hy⟩
  exact (hgrow δ A B hδ hδ1.le (hopen _ _ hρk1) hAS (hopen _ _ hρk).measurableSet htop
    hinB).2 hAB

end MongeAmpere.LinearizedHarnack

end
