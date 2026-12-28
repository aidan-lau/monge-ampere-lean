/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Hölder continuity of the right-hand side `F_e` in Step 4 of Theorem 4

Step 4 of the proof of Theorem 4 (`w2p:thm4:step4`) uses that
`F_e(y) = f(X(y), ν(P(y))) (1 + |P(y)|²)^{(n+1)/2}`, with `X(y) = y + ψ_e(y) e` Lipschitz,
`P = ∇v_e` `β`-Hölder and `ν(p) = (p + e) / (1 + |p|²)^{1/2}`, is `αβ`-Hölder when `f` is
`α`-Hölder. This file proves that composition estimate on a set of diameter at most `1`
(`exists_holder_mul_rpow`).
-/

public section

namespace MongeAmpere

open Set Metric
open scoped InnerProductSpace

/-- For `0 ≤ d ≤ 1` and `0 < a ≤ b`, `d ^ b ≤ d ^ a`. -/
theorem rpow_le_rpow_of_le_one {d a b : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (ha : 0 < a)
    (hab : a ≤ b) : d ^ b ≤ d ^ a := by
  rcases hd0.eq_or_lt with rfl | hd
  · rw [Real.zero_rpow (ha.trans_le hab).ne', Real.zero_rpow ha.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hd hd1 hab

/-- For `0 ≤ d ≤ 1` and `0 < a ≤ 1`, `d ≤ d ^ a`. -/
theorem le_rpow_of_le_one {d a : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (ha : 0 < a) (ha1 : a ≤ 1) :
    d ≤ d ^ a := by
  simpa using rpow_le_rpow_of_le_one hd0 hd1 ha ha1

variable {m n : ℕ}

/-- The composition estimate of Step 4 of Theorem 4 (`w2p:thm4:step4`): on a set `K` of diameter
at most `1`, if `X` is bounded by `R` and `L`-Lipschitz, `P` is bounded by `B` and `β`-Hölder,
and `f` is bounded by `M` and `α`-Hölder on `B̄_R × Sⁿ⁻¹`, then
`y ↦ f(X y, ν(P y)) (1 + |P y|²)^c` with `ν(p) = (1 + |p|²)^{-1/2} (J p + e)` is
`αβ`-Hölder on `K`. -/
theorem exists_holder_mul_rpow {J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    {e : EuclideanSpace ℝ (Fin n)} {K : Set (EuclideanSpace ℝ (Fin m))}
    (hK1 : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1)
    {X : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} {R L : ℝ} (hL : 0 ≤ L)
    (hXR : ∀ x ∈ K, ‖X x‖ ≤ R) (hXL : ∀ x ∈ K, ∀ y ∈ K, dist (X x) (X y) ≤ L * dist x y)
    {P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {B H β : ℝ} (hH : 0 ≤ H)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hPB : ∀ x ∈ K, ‖P x‖ ≤ B)
    (hPH : ∀ x ∈ K, ∀ y ∈ K, ‖P x - P y‖ ≤ H * dist x y ^ β)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {A M α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ 1)
    (hfA : ∀ X Y ν μ : EuclideanSpace ℝ (Fin n), ‖X‖ ≤ R → ‖Y‖ ≤ R → ‖ν‖ = 1 → ‖μ‖ = 1 →
      |f X ν - f Y μ| ≤ A * dist (X, ν) (Y, μ) ^ α)
    (hfM : ∀ X ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → |f X ν| ≤ M)
    (hν : ∀ p, ‖(Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • (J p + e)‖ = 1) {c : ℝ} (hc : 0 ≤ c) :
    ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K,
      |f (X x) ((Real.sqrt (1 + ‖P x‖ ^ 2))⁻¹ • (J (P x) + e)) * (1 + ‖P x‖ ^ 2) ^ c -
        f (X y) ((Real.sqrt (1 + ‖P y‖ ^ 2))⁻¹ • (J (P y) + e)) * (1 + ‖P y‖ ^ 2) ^ c| ≤
        C * dist x y ^ (α * β) := by
  set N : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun p => (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • (J p + e) with hNdef
  set W : EuclideanSpace ℝ (Fin m) → ℝ := fun p => (1 + ‖p‖ ^ 2) ^ c with hWdef
  have hq : ContDiff ℝ 1 fun p : EuclideanSpace ℝ (Fin m) => 1 + ‖p‖ ^ 2 :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hq0 : ∀ p : EuclideanSpace ℝ (Fin m), 1 + ‖p‖ ^ 2 ≠ 0 := fun p => by positivity
  have hNc : ContDiff ℝ 1 N := by
    have hs : ContDiff ℝ 1 fun p : EuclideanSpace ℝ (Fin m) => Real.sqrt (1 + ‖p‖ ^ 2) :=
      hq.sqrt hq0
    have hi : ContDiff ℝ 1 fun p : EuclideanSpace ℝ (Fin m) => (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ :=
      hs.inv fun p => (Real.sqrt_pos.2 (by positivity)).ne'
    exact hi.smul (J.toContinuousLinearMap.contDiff.add contDiff_const)
  have hWc : ContDiff ℝ 1 W := hq.rpow_const_of_ne hq0
  obtain ⟨LN, hLN⟩ := hNc.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 B)
    (isCompact_closedBall 0 B)
  obtain ⟨LW, hLW⟩ := hWc.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 B)
    (isCompact_closedBall 0 B)
  set A' := max A 0
  set D := L + LN * H
  have hD : 0 ≤ D := by positivity
  refine ⟨M * (LW * H) + (1 + B ^ 2) ^ c * (A' * D ^ α), fun x hx y hy => ?_⟩
  set d := dist x y
  have hd0 : 0 ≤ d := dist_nonneg
  have hd1 : d ≤ 1 := hK1 x hx y hy
  have hPx : P x ∈ closedBall 0 B := mem_closedBall_zero_iff.2 (hPB x hx)
  have hPy : P y ∈ closedBall 0 B := mem_closedBall_zero_iff.2 (hPB y hy)
  have hdβ : d ≤ d ^ β := le_rpow_of_le_one hd0 hd1 hβ hβ1
  have hdαβ : d ^ β ≤ d ^ (α * β) :=
    rpow_le_rpow_of_le_one hd0 hd1 (mul_pos hα hβ) (by nlinarith)
  -- the first factor
  have hpair : dist (X x, N (P x)) (X y, N (P y)) ≤ D * d ^ β := by
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · calc dist (X x) (X y) ≤ L * d := hXL x hx y hy
        _ ≤ L * d ^ β := mul_le_mul_of_nonneg_left hdβ hL
        _ ≤ D * d ^ β := by
          have : 0 ≤ LN * H * d ^ β := by positivity
          nlinarith
    · calc dist (N (P x)) (N (P y)) ≤ LN * dist (P x) (P y) := hLN.dist_le_mul _ hPx _ hPy
        _ ≤ LN * (H * d ^ β) := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (hPH x hx y hy) LN.2
        _ ≤ D * d ^ β := by
          have : 0 ≤ L * d ^ β := by positivity
          nlinarith
  have ha : |f (X x) (N (P x)) - f (X y) (N (P y))| ≤ A' * D ^ α * d ^ (α * β) := by
    calc |f (X x) (N (P x)) - f (X y) (N (P y))|
        ≤ A * dist (X x, N (P x)) (X y, N (P y)) ^ α :=
          hfA _ _ _ _ (hXR x hx) (hXR y hy) (hν _) (hν _)
      _ ≤ A' * dist (X x, N (P x)) (X y, N (P y)) ^ α :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ A' * (D * d ^ β) ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hpair hα.le)
            (le_max_right _ _)
      _ = A' * D ^ α * d ^ (α * β) := by
          rw [Real.mul_rpow hD (by positivity), ← Real.rpow_mul hd0, mul_comm β α]
          ring
  -- the second factor
  have hb : |W (P x) - W (P y)| ≤ LW * H * d ^ β := by
    calc |W (P x) - W (P y)| = dist (W (P x)) (W (P y)) := (Real.dist_eq _ _).symm
      _ ≤ LW * dist (P x) (P y) := hLW.dist_le_mul _ hPx _ hPy
      _ ≤ LW * (H * d ^ β) := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (hPH x hx y hy) LW.2
      _ = LW * H * d ^ β := by ring
  have hWy : |W (P y)| ≤ (1 + B ^ 2) ^ c := by
    rw [abs_of_nonneg (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ hc
    have := pow_le_pow_left₀ (norm_nonneg _) (hPB y hy) 2
    linarith
  have hMx : |f (X x) (N (P x))| ≤ M := hfM _ _ (hν _)
  have hM : 0 ≤ M := (abs_nonneg _).trans hMx
  have hA' : 0 ≤ A' := le_max_right _ _
  change |f (X x) (N (P x)) * W (P x) - f (X y) (N (P y)) * W (P y)| ≤ _
  have hsplit : f (X x) (N (P x)) * W (P x) - f (X y) (N (P y)) * W (P y) =
      f (X x) (N (P x)) * (W (P x) - W (P y)) +
        W (P y) * (f (X x) (N (P x)) - f (X y) (N (P y))) := by ring
  rw [hsplit]
  calc _ ≤ |f (X x) (N (P x)) * (W (P x) - W (P y))| +
        |W (P y) * (f (X x) (N (P x)) - f (X y) (N (P y)))| := abs_add_le _ _
    _ = |f (X x) (N (P x))| * |W (P x) - W (P y)| +
        |W (P y)| * |f (X x) (N (P x)) - f (X y) (N (P y))| := by rw [abs_mul, abs_mul]
    _ ≤ M * (LW * H * d ^ β) + (1 + B ^ 2) ^ c * (A' * D ^ α * d ^ (α * β)) := by
        gcongr
    _ ≤ M * (LW * H * d ^ (α * β)) + (1 + B ^ 2) ^ c * (A' * D ^ α * d ^ (α * β)) := by
        gcongr
    _ = (M * (LW * H) + (1 + B ^ 2) ^ c * (A' * D ^ α)) * d ^ (α * β) := by ring

end MongeAmpere

end
