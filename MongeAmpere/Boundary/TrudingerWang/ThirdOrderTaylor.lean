/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Third-order Taylor estimates within a compact convex set

The separation argument expands the boundary datum `φ ∈ C³(Ω̄)` and the defining function `ρ` of
`∂Ω` to third order at boundary points, with a remainder `o(|x|³)` **uniform** in the base point.
Since `φ` is only `C³` within `Ω̄`, all derivatives are within-derivatives on `K = Ω̄`:
`D¹f = fderivWithin ℝ f K`, `D²f = fderivWithin ℝ D¹f K`, `D³f = fderivWithin ℝ D²f K`.

* `abs_taylor_three_le`, `abs_taylor_one_le`: one-dimensional Taylor estimates on `[0, 1]` from
  the mean value inequality (no `iteratedDerivWithin`);
* `exists_taylor_three`: for `K` compact, convex, `UniqueDiffOn`, and `f ∈ C³` within `K`, bounds
  `‖Dᵏf‖ ≤ C` on `K` (`k = 1, 2, 3`), the global second-order bound
  `|f y - f z - D¹f(z)(y - z)| ≤ C ‖y - z‖²`, and the uniform third-order expansion
  `|f y - f z - D¹f(z) x - D²f(z) x x / 2 - D³f(z) x x x / 6| ≤ ε ‖x‖³` for `‖x‖ ≤ δ(ε)`,
  `x = y - z` (Heine–Cantor for `D³f`).

The estimates are proved along the segment `t ↦ z + t (y - z)`, whose derivatives are the
within-derivatives applied to `y - z` (chain rule `HasFDerivWithinAt.comp_hasDerivWithinAt`).
-/

public section

open Set Metric Filter
open scoped NNReal Topology

namespace MongeAmpere.BoundarySeparation

/-! ### One-dimensional estimates -/

/-- **Third-order Taylor estimate on `[0, 1]`.** If `g₀' = g₁`, `g₁' = g₂`, `g₂' = g₃` within
`[0, 1]` and `|g₃ t - g₃ 0| ≤ B`, then `|g₀ 1 - g₀ 0 - g₁ 0 - g₂ 0 / 2 - g₃ 0 / 6| ≤ B`. -/
theorem abs_taylor_three_le {g₀ g₁ g₂ g₃ : ℝ → ℝ} {B : ℝ}
    (h₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g₀ (g₁ t) (Icc 0 1) t)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g₁ (g₂ t) (Icc 0 1) t)
    (h₂ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g₂ (g₃ t) (Icc 0 1) t)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, |g₃ t - g₃ 0| ≤ B) :
    |g₀ 1 - g₀ 0 - g₁ 0 - g₂ 0 / 2 - g₃ 0 / 6| ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  -- step 2: `|g₂ t - g₂ 0 - g₃ 0 t| ≤ B t`
  set F₂ : ℝ → ℝ := fun t => g₂ t - g₃ 0 * t with hF₂
  have hF₂d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F₂ (g₃ t - g₃ 0) (Icc 0 1) t := by
    intro t ht
    have := (h₂ t ht).sub ((hasDerivAt_id t).const_mul (g₃ 0)).hasDerivWithinAt
    convert this using 1
    · funext s; simp only [hF₂, Pi.sub_apply, id]
    · ring
  have hF₂b := norm_image_sub_le_of_norm_deriv_le_segment' hF₂d
    (fun t ht => by rw [Real.norm_eq_abs]; exact hB t (Ico_subset_Icc_self ht))
  -- step 1: `|g₁ t - g₁ 0 - g₂ 0 t - g₃ 0 t² / 2| ≤ B t`
  set F₁ : ℝ → ℝ := fun t => g₁ t - g₂ 0 * t - g₃ 0 * t ^ 2 / 2 with hF₁
  have hF₁d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F₁ (F₂ t - F₂ 0) (Icc 0 1) t := by
    intro t ht
    have h2 := ((hasDerivAt_pow 2 t).const_mul (g₃ 0 / 2)).hasDerivWithinAt (s := Icc 0 1)
    have := ((h₁ t ht).sub ((hasDerivAt_id t).const_mul (g₂ 0)).hasDerivWithinAt).sub h2
    convert this using 1
    · funext s; simp only [hF₁, Pi.sub_apply, id]; ring
    · simp only [hF₂]; push_cast; ring
  have hF₁b := norm_image_sub_le_of_norm_deriv_le_segment' hF₁d
    (fun t ht => by
      have := hF₂b t (Ico_subset_Icc_self ht)
      have ht1 : t - 0 ≤ 1 := by linarith [ht.2]
      calc ‖F₂ t - F₂ 0‖ ≤ B * (t - 0) := this
        _ ≤ B * 1 := mul_le_mul_of_nonneg_left ht1 hB0
        _ = B := mul_one B)
  -- step 0
  set F₀ : ℝ → ℝ := fun t => g₀ t - g₁ 0 * t - g₂ 0 * t ^ 2 / 2 - g₃ 0 * t ^ 3 / 6 with hF₀
  have hF₀d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F₀ (F₁ t - F₁ 0) (Icc 0 1) t := by
    intro t ht
    have h2 := ((hasDerivAt_pow 2 t).const_mul (g₂ 0 / 2)).hasDerivWithinAt (s := Icc 0 1)
    have h3 := ((hasDerivAt_pow 3 t).const_mul (g₃ 0 / 6)).hasDerivWithinAt (s := Icc 0 1)
    have := (((h₀ t ht).sub ((hasDerivAt_id t).const_mul (g₁ 0)).hasDerivWithinAt).sub h2).sub h3
    convert this using 1
    · funext s; simp only [hF₀, Pi.sub_apply, id]; ring
    · simp only [hF₁]; push_cast; ring
  have hF₀b := norm_image_sub_le_of_norm_deriv_le_segment' hF₀d
    (fun t ht => by
      have := hF₁b t (Ico_subset_Icc_self ht)
      have ht1 : t - 0 ≤ 1 := by linarith [ht.2]
      calc ‖F₁ t - F₁ 0‖ ≤ B * (t - 0) := this
        _ ≤ B * 1 := mul_le_mul_of_nonneg_left ht1 hB0
        _ = B := mul_one B) 1 ⟨zero_le_one, le_rfl⟩
  rw [Real.norm_eq_abs] at hF₀b
  convert hF₀b using 2
  · simp only [hF₀]; ring
  · ring

/-- **First-order Taylor estimate on `[0, 1]`.** If `g₀' = g₁`, `g₁' = g₂` within `[0, 1]` and
`|g₂| ≤ B`, then `|g₀ 1 - g₀ 0 - g₁ 0| ≤ B`. -/
theorem abs_taylor_one_le {g₀ g₁ g₂ : ℝ → ℝ} {B : ℝ}
    (h₀ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g₀ (g₁ t) (Icc 0 1) t)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g₁ (g₂ t) (Icc 0 1) t)
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, |g₂ t| ≤ B) :
    |g₀ 1 - g₀ 0 - g₁ 0| ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hg₁b := norm_image_sub_le_of_norm_deriv_le_segment' h₁
    (fun t ht => by rw [Real.norm_eq_abs]; exact hB t (Ico_subset_Icc_self ht))
  set F₀ : ℝ → ℝ := fun t => g₀ t - g₁ 0 * t with hF₀
  have hF₀d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F₀ (g₁ t - g₁ 0) (Icc 0 1) t := by
    intro t ht
    have := (h₀ t ht).sub ((hasDerivAt_id t).const_mul (g₁ 0)).hasDerivWithinAt
    convert this using 1
    · funext s; simp only [hF₀, Pi.sub_apply, id]
    · ring
  have hF₀b := norm_image_sub_le_of_norm_deriv_le_segment' hF₀d
    (fun t ht => by
      have := hg₁b t (Ico_subset_Icc_self ht)
      have ht1 : t - 0 ≤ 1 := by linarith [ht.2]
      calc ‖g₁ t - g₁ 0‖ ≤ B * (t - 0) := this
        _ ≤ B * 1 := mul_le_mul_of_nonneg_left ht1 hB0
        _ = B := mul_one B) 1 ⟨zero_le_one, le_rfl⟩
  rw [Real.norm_eq_abs, sub_zero, mul_one] at hF₀b
  convert hF₀b using 2
  simp only [hF₀]; ring

/-! ### Multilinear bounds -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- Instance search does not find the operator norm on trilinear forms `E →L E →L E →L ℝ` without
these shortcuts (synthesis depth). -/
noncomputable local instance instNormedAddCommGroupBilin : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  inferInstance
noncomputable local instance instNormedSpaceBilin : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  inferInstance

/-- `‖L x y w‖ ≤ ‖L‖ ‖x‖ ‖y‖ ‖w‖` for a trilinear form. -/
theorem norm_apply₃_le (L : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (x y w : E) :
    ‖L x y w‖ ≤ ‖L‖ * ‖x‖ * ‖y‖ * ‖w‖ := by
  refine ((L x y).le_opNorm w).trans ?_
  gcongr
  exact (L x).le_opNorm y |>.trans (by gcongr; exact L.le_opNorm x)

/-- Derivative of `t ↦ c t x` from that of `t ↦ c t`. -/
theorem HasDerivWithinAt.clm_apply_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ → E →L[ℝ] F} {c' : E →L[ℝ] F} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt c c' s t) (x : E) :
    HasDerivWithinAt (fun t => c t x) (c' x) s t := by
  simpa using h.clm_apply (hasDerivWithinAt_const t s x)

/-! ### Taylor estimates within a compact convex set -/

/-- **Uniform Taylor estimates within a compact convex set.** For `f ∈ C³` within `K` (compact,
convex, `UniqueDiffOn`), with `D¹f = fderivWithin ℝ f K` etc.: bounds `‖Dᵏ f‖ ≤ C` on `K`, the
second-order bound on `K`, and the third-order expansion with remainder `ε ‖y - z‖³` for
`‖y - z‖ ≤ δ(ε)`, uniformly in `z ∈ K`. -/
theorem exists_taylor_three {K : Set E} (hKc : Convex ℝ K) (hKk : IsCompact K)
    (hU : UniqueDiffOn ℝ K) {f : E → ℝ} (hf : ContDiffOn ℝ 3 f K) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ y ∈ K, ‖fderivWithin ℝ f K y‖ ≤ C ∧
        ‖fderivWithin ℝ (fderivWithin ℝ f K) K y‖ ≤ C ∧
        ∀ a b c : E, |fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ f K) K) K y a b c| ≤
          C * ‖a‖ * ‖b‖ * ‖c‖) ∧
      (∀ z ∈ K, ∀ y ∈ K, |f y - f z - fderivWithin ℝ f K z (y - z)| ≤ C * ‖y - z‖ ^ 2) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ z ∈ K, ∀ y ∈ K, ‖y - z‖ ≤ δ →
        |f y - f z - fderivWithin ℝ f K z (y - z) -
            fderivWithin ℝ (fderivWithin ℝ f K) K z (y - z) (y - z) / 2 -
            fderivWithin ℝ (fderivWithin ℝ (fderivWithin ℝ f K) K) K z (y - z) (y - z) (y - z) / 6|
          ≤ ε * ‖y - z‖ ^ 3 := by
  set D₁ := fderivWithin ℝ f K with hD₁
  set D₂ := fderivWithin ℝ D₁ K with hD₂
  set D₃ := fderivWithin ℝ D₂ K with hD₃
  have hC₁ : ContDiffOn ℝ 2 D₁ K := hf.fderivWithin hU (by norm_num)
  have hC₂ : ContDiffOn ℝ 1 D₂ K := hC₁.fderivWithin hU (by norm_num)
  have hC₃ : ContinuousOn D₃ K := (hC₂.fderivWithin hU (by norm_num) :
    ContDiffOn ℝ 0 D₃ K).continuousOn
  have hd₀ : ∀ y ∈ K, HasFDerivWithinAt f (D₁ y) K y := fun y hy =>
    (hf.differentiableOn (by norm_num) y hy).hasFDerivWithinAt
  have hd₁ : ∀ y ∈ K, HasFDerivWithinAt D₁ (D₂ y) K y := fun y hy =>
    (hC₁.differentiableOn (by norm_num) y hy).hasFDerivWithinAt
  have hd₂ : ∀ y ∈ K, HasFDerivWithinAt D₂ (D₃ y) K y := fun y hy =>
    (hC₂.differentiableOn (by norm_num) y hy).hasFDerivWithinAt
  obtain ⟨B₁, hB₁⟩ := hKk.exists_bound_of_continuousOn hC₁.continuousOn
  obtain ⟨B₂, hB₂⟩ := hKk.exists_bound_of_continuousOn hC₂.continuousOn
  obtain ⟨B₃, hB₃⟩ := hKk.exists_bound_of_continuousOn hC₃
  set C := max (max B₁ B₂) (max B₃ 0) with hC
  have hC0 : 0 ≤ C := le_max_of_le_right (le_max_right _ _)
  have hb₁ : ∀ y ∈ K, ‖D₁ y‖ ≤ C := fun y hy =>
    (hB₁ y hy).trans (le_max_of_le_left (le_max_left _ _))
  have hb₂ : ∀ y ∈ K, ‖D₂ y‖ ≤ C := fun y hy =>
    (hB₂ y hy).trans (le_max_of_le_left (le_max_right _ _))
  have hb₃ : ∀ y ∈ K, ‖D₃ y‖ ≤ C := fun y hy =>
    (hB₃ y hy).trans (le_max_of_le_right (le_max_left _ _))
  -- the derivatives along a segment
  have hline : ∀ z ∈ K, ∀ y ∈ K,
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => f (z + t • (y - z)))
        (D₁ (z + t • (y - z)) (y - z)) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => D₁ (z + t • (y - z)) (y - z))
        (D₂ (z + t • (y - z)) (y - z) (y - z)) (Icc 0 1) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => D₂ (z + t • (y - z)) (y - z) (y - z))
        (D₃ (z + t • (y - z)) (y - z) (y - z) (y - z)) (Icc 0 1) t) := by
    intro z hz y hy
    set γ : ℝ → E := fun t => z + t • (y - z) with hγ
    have hmaps : MapsTo γ (Icc 0 1) K := fun t ht => hKc.add_smul_sub_mem hz hy ht
    have hγd : ∀ t, HasDerivWithinAt γ (y - z) (Icc 0 1) t := fun t => by
      have := ((hasDerivAt_id t).smul_const (y - z)).const_add z
      simpa [hγ] using this.hasDerivWithinAt
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · exact (hd₀ _ (hmaps ht)).comp_hasDerivWithinAt t (hγd t) hmaps
    · exact HasDerivWithinAt.clm_apply_const
        ((hd₁ _ (hmaps ht)).comp_hasDerivWithinAt t (hγd t) hmaps) (y - z)
    · exact HasDerivWithinAt.clm_apply_const (HasDerivWithinAt.clm_apply_const
        ((hd₂ _ (hmaps ht)).comp_hasDerivWithinAt t (hγd t) hmaps) (y - z)) (y - z)
  have hseg : ∀ z ∈ K, ∀ y ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, z + t • (y - z) ∈ K :=
    fun z hz y hy t ht => hKc.add_smul_sub_mem hz hy ht
  refine ⟨C, hC0, fun y hy => ⟨hb₁ y hy, hb₂ y hy, fun a b c => ?_⟩, fun z hz y hy => ?_, ?_⟩
  · rw [← Real.norm_eq_abs]
    refine (norm_apply₃_le _ _ _ _).trans ?_
    gcongr
    exact hb₃ y hy
  · obtain ⟨h₀, h₁, -⟩ := hline z hz y hy
    have key := abs_taylor_one_le h₀ h₁ (B := C * ‖y - z‖ ^ 2) fun t ht => by
      rw [← Real.norm_eq_abs]
      refine ((D₂ _).le_opNorm₂ _ _).trans ?_
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (hb₂ _ (hseg z hz y hy t ht)) (sq_nonneg _)
    simpa using key
  · intro ε hε
    obtain ⟨δ, hδ, hδK⟩ := Metric.uniformContinuousOn_iff_le.1
      (hKk.uniformContinuousOn_of_continuous hC₃) ε hε
    refine ⟨δ, hδ, fun z hz y hy hyz => ?_⟩
    obtain ⟨h₀, h₁, h₂⟩ := hline z hz y hy
    have key := abs_taylor_three_le h₀ h₁ h₂ (B := ε * ‖y - z‖ ^ 3) fun t ht => by
      have hγK := hseg z hz y hy t ht
      have hdist : dist (z + t • (y - z)) z ≤ δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        calc t * ‖y - z‖ ≤ 1 * ‖y - z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          _ ≤ δ := by rw [one_mul]; exact hyz
      have h3 := hδK _ hγK _ hz hdist
      rw [dist_eq_norm] at h3
      rw [← Real.norm_eq_abs]
      simp only [zero_smul, add_zero]
      have e : D₃ (z + t • (y - z)) (y - z) (y - z) (y - z) - D₃ z (y - z) (y - z) (y - z) =
          (D₃ (z + t • (y - z)) - D₃ z) (y - z) (y - z) (y - z) := by simp
      rw [e]
      refine (norm_apply₃_le _ _ _ _).trans ?_
      rw [show ‖y - z‖ ^ 3 = ‖y - z‖ * ‖y - z‖ * ‖y - z‖ by ring, ← mul_assoc, ← mul_assoc]
      gcongr
    simpa using key

end MongeAmpere.BoundarySeparation

end
