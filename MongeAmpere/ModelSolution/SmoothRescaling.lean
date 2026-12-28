/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Smooth functions are `C^{2,β}` on compact subballs; affine rescaling of derivatives

Infrastructure for Lemma M, Step 5 (`w2p:lemM:step5`), used to discharge the premise
`∀ r < 3/4, ∃ C', HasC2AlphaBound (ball 0 r) g β C'` of (F9) and to rescale its conclusion.

## Main results

* `fderiv_comp_affine_model`, `fderiv_fderiv_comp_affine_model`: for `F(y) = f(c + s y)`,
  `DF(y) = s Df(c + s y)` and `D²F(y) = s² D²f(c + s y)`.
* `exists_hasC2AlphaBound_of_contDiffOn`: a `C³` function on an open set containing the closed
  ball `B̄_R(c)` is `C^{2,β}` on `B_R(c)` (`0 ≤ β ≤ 1`) with some constant.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology

section Affine

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- First derivative of an affine rescaling: `D[f(c + s ·)](y) = s Df(c + s y)`. -/
theorem fderiv_comp_affine_model {f : E → F} {c y : E} {s : ℝ}
    (hf : DifferentiableAt ℝ f (c + s • y)) :
    fderiv ℝ (fun z => f (c + s • z)) y = s • fderiv ℝ f (c + s • y) := by
  have haff : HasFDerivAt (fun z : E => c + s • z) (s • ContinuousLinearMap.id ℝ E) y :=
    ((hasFDerivAt_id y).const_smul s).const_add c
  have h := hf.hasFDerivAt.comp y haff
  rw [show (fun z => f (c + s • z)) = f ∘ (fun z => c + s • z) from rfl, h.fderiv]
  ext1 v
  simp

/-- Second derivative of an affine rescaling: if `f` is `C²` on an open set `U` containing
`c + s y`, then `D²[f(c + s ·)](y) = s² D²f(c + s y)`. -/
theorem fderiv_fderiv_comp_affine_model {f : E → F} {U : Set E} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) {c y : E} {s : ℝ} (hy : c + s • y ∈ U) :
    fderiv ℝ (fderiv ℝ fun z => f (c + s • z)) y =
      (s * s) • fderiv ℝ (fderiv ℝ f) (c + s • y) := by
  have hpre : IsOpen {z : E | c + s • z ∈ U} :=
    hU.preimage (continuous_const.add (continuous_const.smul continuous_id))
  have hev : (fderiv ℝ fun z => f (c + s • z)) =ᶠ[𝓝 y]
      fun z => s • fderiv ℝ f (c + s • z) := by
    filter_upwards [hpre.mem_nhds hy] with z hz
    exact fderiv_comp_affine_model ((hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
  rw [hev.fderiv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (c + s • y) :=
    ((hf.fderiv_of_isOpen hU (m := 1) (by norm_num)).contDiffAt
      (hU.mem_nhds hy)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (fun z => fderiv ℝ f (c + s • z)) y :=
    hd.comp y ((differentiableAt_id.const_smul s).const_add c)
  rw [fderiv_fun_const_smul hd', fderiv_comp_affine_model hd, smul_smul]

end Affine

variable {n : ℕ}

/-- `d ≤ D^{1-β} d^β` for `0 ≤ d ≤ D` and `β ≤ 1`. -/
private theorem le_rpow_mul_rpow {d D β : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D) (hβ1 : β ≤ 1) :
    d ≤ D ^ (1 - β) * d ^ β := by
  rcases hd.eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (Real.rpow_nonneg (hd.trans hdD) _) (Real.rpow_nonneg le_rfl _)
  · have h1 : d = d ^ (1 - β) * d ^ β := by
      rw [← Real.rpow_add h0, sub_add_cancel, Real.rpow_one]
    calc d = d ^ (1 - β) * d ^ β := h1
      _ ≤ D ^ (1 - β) * d ^ β :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd hdD (by linarith))
          (Real.rpow_nonneg hd _)

/-- **Smooth implies `C^{2,β}` on compact subballs.** If `f` is `C³` on an open set `U`
containing the closed ball `B̄_R(c)` and `0 ≤ β ≤ 1`, then `f ∈ C^{2,β}(B_R(c))` with some
constant: `D²f` is Lipschitz on the convex compact set `B̄_R(c)`, hence `β`-Hölder there. -/
theorem exists_hasC2AlphaBound_of_contDiffOn {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U)
    {c : EuclideanSpace ℝ (Fin n)} {R β : ℝ} (hKU : closedBall c R ⊆ U) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) : ∃ C : ℝ, MongeAmpere.HasC2AlphaBound (ball c R) f β C := by
  have _ := hβ0
  have hK : IsCompact (closedBall c R) := isCompact_closedBall c R
  have hf1 : ContDiffOn ℝ 2 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  have hf2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ f)) U := hf1.fderiv_of_isOpen hU (by norm_num)
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKU)
  obtain ⟨C1, hC1⟩ := hK.exists_bound_of_continuousOn (hf1.continuousOn.mono hKU)
  obtain ⟨K3, hK3⟩ := (hf2.mono hKU).exists_lipschitzOnWith one_ne_zero (convex_closedBall c R) hK
  set C3' : ℝ := (K3 : ℝ)
  set D : ℝ := C3' * (2 * |R|) ^ (1 - β)
  set C2 : ℝ := ‖fderiv ℝ (fderiv ℝ f) c‖ + C3' * |R|
  refine ⟨max C0 (max C1 (max C2 D)), isOpen_ball,
    (hf.mono (ball_subset_closedBall.trans hKU)).of_le (by norm_num), fun x hx y hy => ?_⟩
  have hxK : x ∈ closedBall c R := ball_subset_closedBall hx
  have hyK : y ∈ closedBall c R := ball_subset_closedBall hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Real.norm_eq_abs _ ▸ hC0 x hxK).trans (le_max_left _ _)
  · exact (hC1 x hxK).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hcK : c ∈ closedBall c R := mem_closedBall_self (le_of_lt (pos_of_mem_ball hx))
    have hC2 : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C2 := by
      have h1 := hK3.dist_le_mul x hxK c hcK
      rw [dist_eq_norm] at h1
      have h2 : dist x c ≤ |R| := (le_of_lt hx).trans (le_abs_self R)
      have h3 := norm_le_insert' (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ f) c)
      have h4 : C3' * dist x c ≤ C3' * |R| := mul_le_mul_of_nonneg_left h2 K3.2
      simp only [C2]
      linarith
    exact hC2.trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have hlip : ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ C3' * dist x y := by
      have := hK3.dist_le_mul x hxK y hyK
      rwa [dist_eq_norm] at this
    have hd0 : 0 ≤ dist x y := dist_nonneg
    have hdR : dist x y ≤ 2 * |R| := by
      have h1 := dist_triangle_right x y c
      have h2 : dist x c < R := hx
      have h3 : dist y c < R := hy
      have : R ≤ |R| := le_abs_self R
      linarith
    have hmain : ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤
        D * dist x y ^ β := by
      calc ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ C3' * dist x y := hlip
        _ ≤ C3' * ((2 * |R|) ^ (1 - β) * dist x y ^ β) :=
          mul_le_mul_of_nonneg_left (le_rpow_mul_rpow hd0 hdR hβ1) K3.2
        _ = D * dist x y ^ β := by ring
    refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd0 _))
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

end MongeAmpere

end
