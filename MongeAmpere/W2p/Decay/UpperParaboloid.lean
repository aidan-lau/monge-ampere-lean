/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.Decay.TangentParaboloid
public import MongeAmpere.W2p.InnerBall
import MongeAmpere.Viscosity.Basic
import MongeAmpere.Convex.ConvexGeometry
import MongeAmpere.Convex.AffineNormalization

/-!
# Lemma U: a tangent paraboloid from above at points of `D_λ`

Lemma U (`w2p:lem:U`): at a point `x₀ ∈ D_λ ∩ Ω_ρ`,
`0 ≤ u(x₀ + z) - ℓ_{x₀}(x₀ + z) ≤ C_U λ^{2γ_n} |z|²` for `|z| < ρ/2`, with `γ_n = 1/β_n - 1/2` and
`C_U = max {1, 2n²/h_ρ} (2 C_{β_n})^{2/β_n}`.

The constant `h_ρ` of Lemma N (c) enters through `IsSectionScale n ρ h` (see
`W2p/Decay/TangentParaboloid.lean`).
-/

@[expose] public section

namespace MongeAmpere

/-- The constant `C_U(n, ρ) = max {1, 2n²/h_ρ} (2 C_{β_n})^{2/β_n}` of Lemma U, for a given value
`h` of `h_ρ`. -/
noncomputable def upperParaboloidConst (n : ℕ) (h : ℝ) : ℝ :=
  max 1 (2 * (n : ℝ) ^ 2 / h) * (2 * holderBarrierConst n (betaN n)) ^ (2 / betaN n)

end MongeAmpere

end

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The inner ball of Lemma U: Lemma 8 applied to `v = t⁻¹ (u - ℓ_{x₀})(x₀ + ·)` on
`S_t(x₀) - x₀ ⊆ B_{√(λ t)}`. -/
theorem lemU_ball_subset (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : NearUnitSolution Ω u ε) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) {x₀ : E n}
    (hx₀ : x₀ ∈ setD Ω u lam) (hcl : closure (sectionAt Ω u x₀ t) ⊆ Ω) :
    ball x₀ ((holderBarrierConst n (betaN n) * Real.sqrt (lam * t) ^ (2 - betaN n) *
        ((2 / t) ^ n) ^ (1 / (n : ℝ))) ^ (-1 / betaN n)) ⊆ sectionAt Ω u x₀ t := by
  set S := sectionAt Ω u x₀ t with hS
  set A := ContinuousLinearEquiv.refl ℝ (E n) with hA
  set T : (E n) → (E n) := fun x => A x + -x₀ with hT
  have hTx : ∀ x, T x = x - x₀ := fun x => by simp [hT, hA, sub_eq_add_neg]
  have hx₀Ω : x₀ ∈ Ω := hx₀.1
  set q := gradient u x₀ with hq
  have hSeq : S = sectionOf Ω u q (u x₀ - ⟪q, x₀⟫ + t) := sectionAt_eq_sectionOf Ω u x₀ t
  obtain ⟨hSo, hSc⟩ := sectionOf_isOpen_convex h.isOpen h.convexOn q (u x₀ - ⟪q, x₀⟫ + t)
  rw [← hSeq] at hSo hSc
  have hSΩ : S ⊆ Ω := fun x hx => hx.1
  set v : (E n) → ℝ := fun X => t⁻¹ * u (A.symm (X - -x₀)) +
    (⟪-(t⁻¹ • q), X⟫ + -(t⁻¹ * u x₀)) with hv
  have hvX : ∀ X, v X = t⁻¹ * (u (X + x₀) - (u x₀ + ⟪q, X + x₀ - x₀⟫)) := fun X => by
    simp only [hv, hA, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl', id,
      sub_neg_eq_add, inner_neg_left, inner_smul_left, add_sub_cancel_right]
    simp only [RCLike.conj_to_real]
    ring
  have hTS : ∀ X, X ∈ T '' S ↔ X + x₀ ∈ S := fun X => by
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [hTx, sub_add_cancel]
    · intro hX
      exact ⟨X + x₀, hX, by rw [hTx, add_sub_cancel_right]⟩
  -- the hypotheses of Lemma 8
  have hO : IsOpen (T '' S) := (affineImageHomeomorph A (-x₀)).isOpenMap _ hSo
  have hC : Convex ℝ (T '' S) := convex_image_equiv_add_const A (-x₀) hSc
  have h0 : (0 : E n) ∈ T '' S := (hTS 0).2 (by rw [zero_add]; exact mem_sectionAt_self hx₀Ω ht)
  have hR : T '' S ⊆ ball 0 (Real.sqrt (lam * t)) := by
    intro X hX
    have hXS := (hTS X).1 hX
    rw [mem_ball_zero_iff]
    refine Real.lt_sqrt_of_sq_lt ?_
    have h1 := hx₀.2 _ hXS.1
    have h2 := hXS.2
    rw [add_sub_cancel_right] at h1 h2
    have h3 : ‖X‖ ^ 2 / lam < t := by linarith
    rwa [div_lt_iff₀ hlam, mul_comm] at h3
  have hclT : closure (T '' S) = T '' closure S := (affine_image_closure A (-x₀) S).symm
  have hfrT : frontier (T '' S) = T '' frontier S := (affine_image_frontier A (-x₀) S).symm
  have hu_cl : ContinuousOn u (closure S) := (h.convexOn.continuousOn h.isOpen).mono hcl
  have hvcont : ContinuousOn v (closure (T '' S)) := by
    rw [hclT]
    have hmaps : MapsTo (fun X => A.symm (X - -x₀)) (T '' closure S) (closure S) := by
      rintro _ ⟨x, hx, rfl⟩
      simpa [hT] using hx
    have h1 : ContinuousOn (fun X => u (A.symm (X - -x₀))) (T '' closure S) :=
      hu_cl.comp (Continuous.continuousOn (by fun_prop)) hmaps
    exact (continuousOn_const.mul h1).add (Continuous.continuousOn (by fun_prop))
  have hvc : ConvexOn ℝ (T '' S) v :=
    convexOn_affine_image (h.convexOn.subset hSΩ hSc) A (-x₀) _ _ (inv_pos.2 ht)
  have hdet : (A : (E n) →L[ℝ] (E n)).det = 1 := by
    rw [hA]; exact LinearMap.det_id
  have hvLE : DetHessianLE (T '' S) v ((2 / t) ^ n) := by
    have := (h.le.mono hSo hSΩ).affine_image A (-x₀) (-(t⁻¹ • q)) (-(t⁻¹ * u x₀))
      (inv_pos.2 ht)
    rw [hdet, one_pow, div_one] at this
    refine this.mono_const ?_
    rw [div_pow, inv_pow, ← div_eq_mul_inv]
    gcongr
    have h1 : 1 + ε ≤ 2 := by linarith [h.Lam_le]
    calc 1 + ε ≤ 2 := h1
      _ = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  have hvnn : ∀ X ∈ closure (T '' S), 0 ≤ v X := by
    rw [hclT]
    rintro _ ⟨x, hx, rfl⟩
    rw [hvX, hTx, sub_add_cancel]
    have := h.supp hn hx₀Ω (hcl hx)
    exact mul_nonneg (inv_nonneg.2 ht.le) (by linarith)
  have hv0 : v 0 = 0 := by rw [hvX]; simp
  have hv1 : ∀ X ∈ frontier (T '' S), v X = 1 := by
    rw [hfrT]
    rintro _ ⟨x, hx, rfl⟩
    rw [hvX, hTx, sub_add_cancel]
    rw [hSeq] at hx
    have := eq_of_mem_frontier_sectionOf h.isOpen h.convexOn (hSeq ▸ hcl) hx
    rw [this, inner_sub_right]
    field_simp
    ring
  have key := ball_subset_of_detHessianLE_of_eq_one_on_frontier (by positivity) hO hC h0 hR
    hvcont hvc hvLE hvnn hv0 hv1
  intro y hy
  have : y - x₀ ∈ T '' S := key (by rwa [mem_ball_zero_iff, ← dist_eq_norm])
  rw [hTS, sub_add_cancel] at this
  exact this

/-- The radius of `lemU_ball_subset`:
`(C_β (λ t)^{1 - β/2} (2/t))^{-1/β} = c_U λ^{-γ} t^{1/2}` with `c_U = (2 C_β)^{-1/β}`,
`γ = 1/β - 1/2`. -/
theorem lemU_radius_eq (hn : 2 ≤ n) {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    (holderBarrierConst n (betaN n) * Real.sqrt (lam * t) ^ (2 - betaN n) *
        ((2 / t) ^ n) ^ (1 / (n : ℝ))) ^ (-1 / betaN n) =
      (2 * holderBarrierConst n (betaN n)) ^ (-1 / betaN n) *
        lam ^ (-(1 / betaN n - 1 / 2)) * Real.sqrt t := by
  set β := betaN n with hβ
  have hβ0 : 0 < β := betaN_pos n
  set C := holderBarrierConst n β with hCdef
  have hC : 0 < C := holderBarrierConst_pos n hβ0 (betaN_lt_one n)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h2t : ((2 / t) ^ n) ^ (1 / (n : ℝ)) = 2 / t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hn0,
      Real.rpow_one]
  have hsq : Real.sqrt (lam * t) ^ (2 - β) = lam ^ (1 - β / 2) * t ^ (1 - β / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      Real.mul_rpow hlam.le ht.le]
    congr 2 <;> ring
  rw [h2t, hsq, Real.sqrt_eq_rpow]
  -- `X = 2C λ^{1-β/2} t^{-β/2}`
  have hX : C * (lam ^ (1 - β / 2) * t ^ (1 - β / 2)) * (2 / t) =
      (2 * C) * lam ^ (1 - β / 2) * t ^ (-(β / 2)) := by
    have : t ^ (1 - β / 2) * (2 / t) = 2 * t ^ (-(β / 2)) := by
      rw [show (1 : ℝ) - β / 2 = -(β / 2) + 1 by ring, Real.rpow_add_one ht.ne']
      field_simp
    calc C * (lam ^ (1 - β / 2) * t ^ (1 - β / 2)) * (2 / t)
        = C * lam ^ (1 - β / 2) * (t ^ (1 - β / 2) * (2 / t)) := by ring
      _ = _ := by rw [this]; ring
  rw [hX, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hlam.le,
    ← Real.rpow_mul ht.le]
  congr 2
  · congr 1; field_simp
  · field_simp

/-- **Lemma U** (`w2p:lem:U`). Let `n ≥ 2`, `ρ ∈ (0, 1/2]` and let `h = h_ρ` be the constant of
Lemma N (c) (any `h` with `IsSectionScale n ρ h`). Let `λ ≥ 1`, let `(Ω, u)` satisfy `(H_ε)` (the
standing hypothesis of Section 4; `ε ≤ ε₁` is not used) and `x₀ ∈ D_λ ∩ Ω_ρ`. Then for `|z| < ρ/2`,
`0 ≤ u(x₀ + z) - ℓ_{x₀}(x₀ + z) ≤ C_U λ^{2γ_n} |z|²`, `γ_n = 1/β_n - 1/2`,
`C_U = max {1, 2n²/h} (2 C_{β_n})^{2/β_n}` (`upperParaboloidConst n h`). Graph dependencies:
`w2p:lem:N.c`
(through `IsSectionScale`), `w2p:lem:D` (part (c), in the strict form of its proof),
`w2p:def:section`, `w2p:lem:A.b`, `w2p:lem:A.d`, `w2p:lem:8`, `w2p:lem:4.d`
(`-n² ≤ u ≤ 0`), `ext:w2p:F:convex`. -/
theorem sub_support_le_upperParaboloidConst_mul (hn : 2 ≤ n) {ρ h : ℝ} (hρ : 0 < ρ)
    (_hρ2 : ρ ≤ 1 / 2)
    (hh : IsSectionScale n ρ h) {lam : ℝ} (hlam : 1 ≤ lam) {Ω : Set (E n)} {u : (E n) → ℝ}
    {ε : ℝ} (hH : IsNearUnitSolution ε Ω u) {x₀ : E n}
    (hx₀ : x₀ ∈ setD Ω u lam ∩ {x ∈ Ω | ρ < infDist x (frontier Ω)}) :
    ∀ z : E n, ‖z‖ < ρ / 2 →
      0 ≤ u (x₀ + z) - (u x₀ + ⟪gradient u x₀, x₀ + z - x₀⟫) ∧
        u (x₀ + z) - (u x₀ + ⟪gradient u x₀, x₀ + z - x₀⟫) ≤
          upperParaboloidConst n h * lam ^ (2 * (1 / betaN n - 1 / 2)) * ‖z‖ ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  have hS := hH.sectHyp
  obtain ⟨hh0, -, hNc⟩ := hh
  have hNc' := hNc Ω u ε hH x₀ hx₀.2
  have hx₀Ω : x₀ ∈ Ω := hx₀.1.1
  have hlam0 : 0 < lam := by linarith
  set β := betaN n with hβ
  have hβ0 : 0 < β := betaN_pos n
  set C := holderBarrierConst n β with hCdef
  have hC : 0 < C := holderBarrierConst_pos n hβ0 (betaN_lt_one n)
  set γ := 1 / β - 1 / 2 with hγ
  set κ := (2 * C) ^ (-1 / β) * lam ^ (-γ) with hκ
  have hκ0 : 0 < κ := by positivity
  -- `C_U λ^{2γ} = max {1, 2n²/h} / κ²`
  have hκ2 : κ ^ 2 = ((2 * C) ^ (2 / β) * lam ^ (2 * γ))⁻¹ := by
    rw [hκ, mul_pow, ← Real.rpow_two ((2 * C) ^ (-1 / β)), ← Real.rpow_two (lam ^ (-γ)),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hlam0.le, mul_inv,
      ← Real.rpow_neg (by positivity), ← Real.rpow_neg hlam0.le]
    congr 2 <;> ring
  have hCU : upperParaboloidConst n h * lam ^ (2 * γ) = max 1 (2 * (n : ℝ) ^ 2 / h) / κ ^ 2 := by
    unfold upperParaboloidConst
    rw [hκ2, div_inv_eq_mul, ← hβ, ← hCdef]
    ring
  -- the inner balls `B_{κ √t}(x₀) ⊆ S_t(x₀)`
  have hball : ∀ t : ℝ, 0 < t → t ≤ h → ball x₀ (κ * Real.sqrt t) ⊆ sectionAt Ω u x₀ t := by
    intro t ht hth
    have := lemU_ball_subset hn hS hlam0 ht hx₀.1 (hNc' t ht hth).2.1
    rwa [lemU_radius_eq hn hlam0 ht] at this
  have hρball : ∀ z : E n, ‖z‖ < ρ → x₀ + z ∈ Ω := by
    intro z hz
    refine ball_infDist_frontier_subset hS.isOpen hS.ne_univ hx₀Ω ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hz.trans hx₀.2.2
  intro z hz
  have hzΩ : x₀ + z ∈ Ω := hρball z (by linarith)
  rw [add_sub_cancel_left]
  set s := u (x₀ + z) - (u x₀ + ⟪gradient u x₀, z⟫) with hs
  have hs0 : 0 ≤ s := by
    have := hS.supp hn hx₀Ω hzΩ
    rw [add_sub_cancel_left] at this
    linarith
  refine ⟨hs0, ?_⟩
  rw [hCU]
  have hmax1 : 1 ≤ max 1 (2 * (n : ℝ) ^ 2 / h) := le_max_left _ _
  have hmax2 : 2 * (n : ℝ) ^ 2 / h ≤ max 1 (2 * (n : ℝ) ^ 2 / h) := le_max_right _ _
  by_cases hzr : ‖z‖ < κ * Real.sqrt h
  · -- small `z`: `s ≤ |z|²/κ²`
    have hs1 : s ≤ ‖z‖ ^ 2 / κ ^ 2 := by
      by_contra hlt
      push Not at hlt
      set s₀ := ‖z‖ ^ 2 / κ ^ 2 with hs₀
      have hs₀h : s₀ < h := by
        rw [hs₀, div_lt_iff₀ (by positivity)]
        have : ‖z‖ ^ 2 < (κ * Real.sqrt h) ^ 2 := pow_lt_pow_left₀ hzr (norm_nonneg _) two_ne_zero
        rwa [mul_pow, Real.sq_sqrt hh0.le, mul_comm] at this
      set t := min h ((s₀ + s) / 2) with htdef
      have hs₀0 : 0 ≤ s₀ := by positivity
      have ht0 : s₀ < t := lt_min hs₀h (by linarith)
      have htpos : 0 < t := lt_of_le_of_lt hs₀0 ht0
      have hts : t < s := (min_le_right _ _).trans_lt (by linarith)
      have hzt : x₀ + z ∈ ball x₀ (κ * Real.sqrt t) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        have : ‖z‖ ^ 2 < (κ * Real.sqrt t) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt htpos.le]
          have := ht0
          rw [hs₀, div_lt_iff₀ (by positivity)] at this
          linarith
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) this
      have hmem := hball t htpos (min_le_left _ _) hzt
      have := hmem.2
      rw [add_sub_cancel_left] at this
      linarith
    calc s ≤ ‖z‖ ^ 2 / κ ^ 2 := hs1
      _ ≤ max 1 (2 * (n : ℝ) ^ 2 / h) / κ ^ 2 * ‖z‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
        nlinarith [sq_nonneg ‖z‖]
  · -- large `z`: `s ≤ 3n²/2 ≤ 2n² |z|²/(κ² h)`
    push Not at hzr
    have hn2 : (0 : ℝ) < n ^ 2 := by positivity
    -- `|∇u(x₀)| ≤ n²/ρ`
    have hgrad : ρ * ‖gradient u x₀‖ ≤ (n : ℝ) ^ 2 := by
      rcases eq_or_ne (gradient u x₀) 0 with hg | hg
      · rw [hg, norm_zero, mul_zero]; exact hn2.le
      have hgn : 0 < ‖gradient u x₀‖ := norm_pos_iff.2 hg
      -- `x₀ + r e ∈ Ω` for `r < ρ`
      have key : ∀ r : ℝ, 0 < r → r < ρ → r * ‖gradient u x₀‖ ≤ (n : ℝ) ^ 2 := by
        intro r hr0 hrρ
        set e := (r / ‖gradient u x₀‖) • gradient u x₀ with he
        have hen : ‖e‖ = r := by
          rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
            div_mul_cancel₀ _ hgn.ne']
        have heΩ := hρball e (by rw [hen]; exact hrρ)
        have h1 := hS.supp hn hx₀Ω heΩ
        rw [add_sub_cancel_left, he, inner_smul_right, real_inner_self_eq_norm_sq] at h1
        have h2 := hS.nonpos _ (subset_closure heΩ)
        have h3 := hS.neg_sectM₂_le (subset_closure hx₀Ω)
        have h4 : r / ‖gradient u x₀‖ * ‖gradient u x₀‖ ^ 2 = r * ‖gradient u x₀‖ := by
          field_simp
        unfold sectM₂ at h3
        linarith
      by_contra hlt
      push Not at hlt
      have hr : (n : ℝ) ^ 2 / ‖gradient u x₀‖ < ρ := by rw [div_lt_iff₀ hgn]; linarith
      have := key (((n : ℝ) ^ 2 / ‖gradient u x₀‖ + ρ) / 2) (by positivity) (by linarith)
      have h5 : ((n : ℝ) ^ 2 / ‖gradient u x₀‖ + ρ) / 2 * ‖gradient u x₀‖ =
          ((n : ℝ) ^ 2 + ρ * ‖gradient u x₀‖) / 2 := by field_simp
      linarith
    have hs32 : s ≤ 2 * (n : ℝ) ^ 2 := by
      have h1 := hS.nonpos _ (subset_closure hzΩ)
      have h2 := hS.neg_sectM₂_le (subset_closure hx₀Ω)
      unfold sectM₂ at h2
      have h3 : -⟪gradient u x₀, z⟫ ≤ ‖gradient u x₀‖ * ‖z‖ := by
        have := real_inner_le_norm (gradient u x₀) (-z)
        rwa [inner_neg_right, norm_neg] at this
      have h4 : ‖gradient u x₀‖ * ‖z‖ ≤ (n : ℝ) ^ 2 / 2 := by
        have : ρ * (‖gradient u x₀‖ * ‖z‖) ≤ ρ * ((n : ℝ) ^ 2 / 2) := by
          nlinarith [norm_nonneg (gradient u x₀), norm_nonneg z]
        exact le_of_mul_le_mul_left this hρ
      linarith
    have hzr2 : κ ^ 2 * h ≤ ‖z‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hzr 2
      rwa [mul_pow, Real.sq_sqrt hh0.le] at this
    calc s ≤ 2 * (n : ℝ) ^ 2 := hs32
      _ ≤ 2 * (n : ℝ) ^ 2 / h / κ ^ 2 * ‖z‖ ^ 2 := by
        rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      _ ≤ max 1 (2 * (n : ℝ) ^ 2 / h) / κ ^ 2 * ‖z‖ ^ 2 := by
        gcongr

end MongeAmpere

end
