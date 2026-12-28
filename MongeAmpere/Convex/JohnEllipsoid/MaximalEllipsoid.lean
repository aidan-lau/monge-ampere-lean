/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Existence of a maximal-determinant inscribed ellipsoid

Part of the proof of John's theorem. For a compact set `C ⊆ ℝ^d`, the pairs `(c, M)`
(`c ∈ ℝ^d`, `M` a `d × d` matrix, not necessarily symmetric) with `c + M(B̄₁) ⊆ C` form a compact
set (`isCompact_johnFeasible`), so `det M` attains its maximum on it
(`exists_isMaxOn_det_johnFeasible`). If `C` contains a closed ball of radius `r > 0`, the maximum
is at least `r^d > 0` (`smul_one_mem_johnFeasible`, `det_smul_one`).
-/

@[expose] public section

open Set Metric
open scoped InnerProductSpace

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- The pairs `(c, M)` with `c + M(B̄₁) ⊆ C`. -/
def johnFeasible (C : Set E) : Set (E × Mat) :=
  {p | ∀ z ∈ closedBall (0 : E) 1, p.1 + Matrix.toEuclideanCLM (𝕜 := ℝ) p.2 z ∈ C}

/-- The map `(c, M) ↦ c + M z` is continuous. -/
theorem continuous_affine_apply (z : E) :
    Continuous fun p : E × Mat => p.1 + Matrix.toEuclideanCLM (𝕜 := ℝ) p.2 z := by
  fun_prop

/-- `johnFeasible C` is closed for `C` closed. -/
theorem isClosed_johnFeasible {C : Set E} (hC : IsClosed C) : IsClosed (johnFeasible C) := by
  have : johnFeasible C = ⋂ z ∈ closedBall (0 : E) 1,
      (fun p : E × Mat => p.1 + Matrix.toEuclideanCLM (𝕜 := ℝ) p.2 z) ⁻¹' C := by
    ext p
    simp [johnFeasible]
  rw [this]
  exact isClosed_biInter fun z _ => hC.preimage (continuous_affine_apply z)

/-- The entries of a matrix are bounded by the norms of its columns. -/
theorem abs_apply_le_norm_toEuclideanCLM (M : Mat) (i j : Fin d) :
    |M i j| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single j 1)‖ := by
  have h := PiLp.norm_apply_le (Matrix.toEuclideanCLM (𝕜 := ℝ) M (EuclideanSpace.single j 1)) i
  rw [← Real.norm_eq_abs]
  convert h using 2
  simp

/-- `johnFeasible C` is compact for `C` compact. -/
theorem isCompact_johnFeasible {C : Set E} (hC : IsCompact C) : IsCompact (johnFeasible C) := by
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : E)
  set box : Set Mat := Set.pi univ fun _ => Set.pi univ fun _ => Icc (-(2 * R)) (2 * R)
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine (isCompact_closedBall (0 : E) R |>.prod hbox).of_isClosed_subset
    (isClosed_johnFeasible hC.isClosed) fun p hp => ?_
  have h0 := hR (hp 0 (mem_closedBall_self zero_le_one))
  simp only [map_zero, add_zero] at h0
  refine ⟨h0, fun i _ j _ => ?_⟩
  have hj := hR (hp (EuclideanSpace.single j 1) (by simp))
  rw [mem_closedBall_zero_iff] at h0 hj
  have hcol : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) p.2 (EuclideanSpace.single j 1)‖ ≤ 2 * R := by
    have := norm_sub_le (p.1 + Matrix.toEuclideanCLM (𝕜 := ℝ) p.2 (EuclideanSpace.single j 1))
      p.1
    rw [add_sub_cancel_left] at this
    linarith
  have := (abs_apply_le_norm_toEuclideanCLM p.2 i j).trans hcol
  exact abs_le.1 this

/-- `det M` attains its maximum on `johnFeasible C` for `C` compact, if it is nonempty. -/
theorem exists_isMaxOn_det_johnFeasible {C : Set E} (hC : IsCompact C)
    (hne : (johnFeasible C).Nonempty) :
    ∃ p ∈ johnFeasible C, IsMaxOn (fun p : E × Mat => p.2.det) (johnFeasible C) p :=
  (isCompact_johnFeasible hC).exists_isMaxOn hne
    (Continuous.matrix_det continuous_snd).continuousOn

/-- `(r • 1) z = r • z`. -/
theorem toEuclideanCLM_smul_one_apply (r : ℝ) (z : E) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (r • (1 : Mat)) z = r • z := by
  rw [map_smul, map_one]
  rfl

/-- `det (r • 1) = r^d`. -/
theorem det_smul_one (r : ℝ) : (r • (1 : Mat)).det = r ^ d := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]

/-- If `B̄_r(x₀) ⊆ C`, `0 ≤ r`, then `(x₀, r • 1)` is feasible. -/
theorem smul_one_mem_johnFeasible {C : Set E} {x₀ : E} {r : ℝ} (hr : 0 ≤ r)
    (hball : closedBall x₀ r ⊆ C) : (x₀, r • (1 : Mat)) ∈ johnFeasible C := by
  intro z hz
  apply hball
  simp only [toEuclideanCLM_smul_one_apply, mem_closedBall, dist_eq_norm, add_sub_cancel_left,
    norm_smul, Real.norm_of_nonneg hr]
  rw [mem_closedBall_zero_iff] at hz
  nlinarith [norm_nonneg z]

end MongeAmpere

end
