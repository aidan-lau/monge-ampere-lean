/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Hölder bounds on sets

Part of step L2 of the linear Schauder theory used in the continuity method for (F7).
`CAlphaBound s f α K` says `‖f‖_{C^α(s)} ≤ K` in the max-form used by the public
`MongeAmpere.HasC2AlphaBound`: `|f| ≤ K` on `s` and `|f x - f y| ≤ K |x - y|^α` for `x, y ∈ s`.

## Main results

* `CAlphaBound`, `CAlphaBound.nonneg`, `.mono`, `.mono_set`, `CAlphaBound.const`.
* `CAlphaBound.add`, `.neg`, `.sub`, `.const_mul`, `.mul` (product: constant `2 K₁ K₂`).
* `CAlphaBound.comp_lipschitz`: precomposition with a Lipschitz map.
* `CAlphaBound.of_lipschitz`: a bounded Lipschitz function on a set of diameter `≤ D` is
  `C^α` for `0 < α ≤ 1`.
-/

@[expose] public section

namespace MongeAmpere

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- `‖f‖_{C^α(s)} ≤ K` (max of the sup norm and the `α`-Hölder seminorm). -/
def CAlphaBound (s : Set X) (f : X → ℝ) (α K : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, |f x| ≤ K ∧ |f x - f y| ≤ K * dist x y ^ α

namespace CAlphaBound

variable {s t : Set X} {f g : X → ℝ} {α K K₁ K₂ : ℝ}

/-- The sup bound. -/
theorem abs_le (h : CAlphaBound s f α K) {x : X} (hx : x ∈ s) : |f x| ≤ K :=
  (h x hx x hx).1

/-- The Hölder bound. -/
theorem abs_sub_le (h : CAlphaBound s f α K) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ K * dist x y ^ α :=
  (h x hx y hy).2

/-- The constant is nonnegative on a nonempty set. -/
theorem nonneg (h : CAlphaBound s f α K) {x : X} (hx : x ∈ s) : 0 ≤ K :=
  (abs_nonneg _).trans (h.abs_le hx)

/-- Monotonicity in the constant. -/
theorem mono (h : CAlphaBound s f α K) (hK : K ≤ K₁) : CAlphaBound s f α K₁ := fun _ hx _ hy =>
  ⟨(h.abs_le hx).trans hK,
    (h.abs_sub_le hx hy).trans (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg dist_nonneg _))⟩

/-- Monotonicity in the set. -/
theorem mono_set (h : CAlphaBound s f α K) (hts : t ⊆ s) : CAlphaBound t f α K :=
  fun x hx y hy => h x (hts hx) y (hts hy)

/-- Constants. -/
theorem const {c : ℝ} (hc : |c| ≤ K) : CAlphaBound s (fun _ => c) α K := fun _ _ _ _ =>
  ⟨hc, by
    rw [sub_self, abs_zero]
    exact mul_nonneg ((abs_nonneg c).trans hc) (Real.rpow_nonneg dist_nonneg _)⟩

/-- Sums. -/
theorem add (hf : CAlphaBound s f α K₁) (hg : CAlphaBound s g α K₂) :
    CAlphaBound s (fun x => f x + g x) α (K₁ + K₂) := fun x hx y hy =>
  ⟨(abs_add_le _ _).trans (add_le_add (hf.abs_le hx) (hg.abs_le hx)), by
    have e : f x + g x - (f y + g y) = (f x - f y) + (g x - g y) := by ring
    rw [e, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hf.abs_sub_le hx hy) (hg.abs_sub_le hx hy))⟩

/-- Negation. -/
theorem neg (hf : CAlphaBound s f α K) : CAlphaBound s (fun x => -f x) α K := fun x hx y hy =>
  ⟨by rw [abs_neg]; exact hf.abs_le hx, by
    rw [show -f x - -f y = -(f x - f y) by ring, abs_neg]; exact hf.abs_sub_le hx hy⟩

/-- Differences. -/
theorem sub (hf : CAlphaBound s f α K₁) (hg : CAlphaBound s g α K₂) :
    CAlphaBound s (fun x => f x - g x) α (K₁ + K₂) := by
  have := hf.add hg.neg
  simpa [sub_eq_add_neg] using this

/-- Scalar multiples. -/
theorem const_mul (hf : CAlphaBound s f α K) (c : ℝ) :
    CAlphaBound s (fun x => c * f x) α (|c| * K) := fun x hx y hy =>
  ⟨by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf.abs_le hx) (abs_nonneg c), by
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.abs_sub_le hx hy) (abs_nonneg c)⟩

/-- Products: `‖fg‖_α ≤ 2 ‖f‖_α ‖g‖_α`. -/
theorem mul (hf : CAlphaBound s f α K₁) (hg : CAlphaBound s g α K₂) :
    CAlphaBound s (fun x => f x * g x) α (2 * (K₁ * K₂)) := fun x hx y hy => by
  have hK₁ := hf.nonneg hx
  have hK₂ := hg.nonneg hx
  have hd : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg _
  refine ⟨?_, ?_⟩
  · rw [abs_mul]
    have := mul_le_mul (hf.abs_le hx) (hg.abs_le hx) (abs_nonneg _) hK₁
    nlinarith [mul_nonneg hK₁ hK₂]
  · have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (hf.abs_le hx) (hg.abs_sub_le hx hy) (abs_nonneg _) hK₁
    have h2 := mul_le_mul (hg.abs_le hy) (hf.abs_sub_le hx hy) (abs_nonneg _) hK₂
    nlinarith

/-- Precomposition with an `L`-Lipschitz map `φ : t → s`. -/
theorem comp_lipschitz {t : Set Y} {φ : Y → X} {L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L)
    (hf : CAlphaBound s f α K) (hφt : ∀ y ∈ t, φ y ∈ s)
    (hφ : ∀ y ∈ t, ∀ z ∈ t, dist (φ y) (φ z) ≤ L * dist y z) :
    CAlphaBound t (fun y => f (φ y)) α (K * max 1 (L ^ α)) := fun y hy z hz => by
  have hK := hf.nonneg (hφt y hy)
  refine ⟨(hf.abs_le (hφt y hy)).trans (le_mul_of_one_le_right hK (le_max_left _ _)), ?_⟩
  refine (hf.abs_sub_le (hφt y hy) (hφt z hz)).trans ?_
  have h1 : dist (φ y) (φ z) ^ α ≤ (L * dist y z) ^ α :=
    Real.rpow_le_rpow dist_nonneg (hφ y hy z hz) hα
  rw [Real.mul_rpow hL dist_nonneg] at h1
  calc K * dist (φ y) (φ z) ^ α ≤ K * (L ^ α * dist y z ^ α) :=
        mul_le_mul_of_nonneg_left h1 hK
    _ ≤ K * (max 1 (L ^ α) * dist y z ^ α) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg dist_nonneg _)) hK
    _ = K * max 1 (L ^ α) * dist y z ^ α := by ring

/-- A bounded Lipschitz function on a set of diameter `≤ D` is `α`-Hölder, `0 < α ≤ 1`. -/
theorem of_lipschitz {M L D : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hL : 0 ≤ L)
    (hM : ∀ x ∈ s, |f x| ≤ M) (hLip : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ L * dist x y)
    (hD : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) :
    CAlphaBound s f α (max M (L * D ^ (1 - α))) := fun x hx y hy => by
  refine ⟨(hM x hx).trans (le_max_left _ _), (hLip x hx y hy).trans ?_⟩
  have hd := dist_nonneg (x := x) (y := y)
  rcases hd.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, Real.zero_rpow hα₀.ne', mul_zero]
  have e : dist x y = dist x y ^ (1 - α) * dist x y ^ α := by
    rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
  have h1 : dist x y ^ (1 - α) ≤ D ^ (1 - α) :=
    Real.rpow_le_rpow hd (hD x hx y hy) (by linarith)
  have hDα : 0 ≤ D ^ (1 - α) := le_trans (Real.rpow_nonneg hd _) h1
  calc L * dist x y = L * dist x y ^ (1 - α) * dist x y ^ α := by rw [mul_assoc, ← e]
    _ ≤ max M (L * D ^ (1 - α)) * dist x y ^ α :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1 hL).trans (le_max_right _ _))
          (Real.rpow_nonneg hd _)

end CAlphaBound

end MongeAmpere

end
