/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.ExtendFrom
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# `C^m` extension across the unit sphere by Hestenes reflection

Ball version of the extension step of the regularity theory for (F7): extend on the closed unit
ball, then transport by the global diffeomorphism of
`Dirichlet/Smooth/Domain/BallDiffeomorphism.lean` (`Dirichlet/Smooth/Domain/SmoothExtension.lean`).

Radial reflection `ρ_l y = y/‖y‖ + l (y/‖y‖ - y)` (`extRho`); `ρ_{-1} = id`, `ρ_l = id` on the
sphere, `‖ρ_l y‖ = |1 - l (‖y‖ - 1)|`, so `ρ_l` maps `{1 ≤ ‖y‖ < 2}` into the closed ball for
`0 < l ≤ 1`. The Hestenes extension `hestenesExt lam μ c V` is `c • V` on the closed ball and
`∑ μ_j • V (ρ_{λ_j} y)` outside.

`C^m` by induction on `m`, generalising the target space: `ρ_l = extA + l • extB` is affine in
`l` with `extA - extB = id`, so the derivative of a Hestenes extension of `V` is
`H_{μ,c}(DV) ∘ DextA + H_{λμ,-c}(DV) ∘ DextB` (`hasFDerivAt_hestenesExt`), again Hestenes
extensions of `DV = fderivWithin V (closedBall 0 1)` whose moment conditions
`∑ μ_j (-λ_j)^k = c` hold one order lower. The `C¹` gluing at the sphere is
`HasFDerivWithinAt.union` of the two closed pieces; no Taylor-series matching is needed.
Coefficients from the Vandermonde determinant (`exists_hestenes_coeff`).

## Main results

* `exists_contDiffOn_extension_closedBall_ext`: `ContDiffOn ℝ m u (closedBall 0 1)` ⇒
  `∃ W, ContDiffOn ℝ m W (ball 0 2) ∧ EqOn W u (closedBall 0 1)`.
* `contDiffOn_closure_of_tendsto_iteratedFDeriv_ext` (bridge): on an open convex `s`, `C^m` on
  `s`, continuity on `closure s` and limits within `s` of `iteratedFDeriv ℝ k f` (`1 ≤ k ≤ m`)
  at every point of `closure s` give `ContDiffOn ℝ m f (closure s)`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology

section Ball

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial projection `y / ‖y‖`. -/
noncomputable def extA (y : E) : E := ‖y‖⁻¹ • y

/-- `y / ‖y‖ - y`, so that `extA y - extB y = y`. -/
noncomputable def extB (y : E) : E := ‖y‖⁻¹ • y - y

/-- Radial reflection map `ρ_l y = extA y + l • extB y`; `ρ_{-1} = id`, `ρ_l = id` on the sphere,
`‖ρ_l y‖ = |1 - l (‖y‖ - 1)|`. -/
noncomputable def extRho (l : ℝ) (y : E) : E := extA y + l • extB y

/-- The annulus `1/2 < ‖y‖ < 2`. -/
def extAnn : Set E := {y | 1 / 2 < ‖y‖ ∧ ‖y‖ < 2}

omit [InnerProductSpace ℝ E] in
theorem isOpen_extAnn : IsOpen (extAnn : Set E) :=
  show IsOpen ({y : E | 1 / 2 < ‖y‖} ∩ {y | ‖y‖ < 2}) from
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem extA_sub_extB (y : E) : extA y - extB y = y := by
  simp [extA, extB]

theorem extRho_eq_smul (l : ℝ) (y : E) : extRho l y = ((1 + l) * ‖y‖⁻¹ - l) • y := by
  simp only [extRho, extA, extB]
  module

theorem extRho_of_norm_eq_one {l : ℝ} {y : E} (hy : ‖y‖ = 1) : extRho l y = y := by
  rw [extRho_eq_smul, hy]; simp

theorem norm_extRho_le_one {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) {y : E} (hy1 : 1 ≤ ‖y‖)
    (hy2 : ‖y‖ < 2) : ‖extRho l y‖ ≤ 1 := by
  have hpos : 0 < ‖y‖ := by linarith
  rw [extRho_eq_smul, norm_smul, Real.norm_eq_abs]
  have : ((1 + l) * ‖y‖⁻¹ - l) * ‖y‖ = 1 + l - l * ‖y‖ := by field_simp
  rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos, this, abs_le]
  constructor <;> nlinarith

theorem contDiffAt_extA {y : E} (hy : y ≠ 0) {k : WithTop ℕ∞} : ContDiffAt ℝ k (extA (E := E)) y :=
  ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id

theorem contDiffAt_extB {y : E} (hy : y ≠ 0) {k : WithTop ℕ∞} : ContDiffAt ℝ k (extB (E := E)) y :=
  (contDiffAt_extA hy).sub contDiffAt_id

theorem contDiffAt_extRho (l : ℝ) {y : E} (hy : y ≠ 0) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (extRho (E := E) l) y :=
  (contDiffAt_extA hy).add ((contDiffAt_extB hy).const_smul l)

omit [InnerProductSpace ℝ E] in
theorem ne_zero_of_mem_extAnn {y : E} (hy : y ∈ extAnn) : y ≠ 0 := by
  intro h; have := hy.1; simp [h] at this; linarith

theorem contDiffOn_extA {k : WithTop ℕ∞} : ContDiffOn ℝ k (extA (E := E)) extAnn :=
  fun _ hy => (contDiffAt_extA (ne_zero_of_mem_extAnn hy)).contDiffWithinAt

theorem contDiffOn_extB {k : WithTop ℕ∞} : ContDiffOn ℝ k (extB (E := E)) extAnn :=
  fun _ hy => (contDiffAt_extB (ne_zero_of_mem_extAnn hy)).contDiffWithinAt

theorem fderiv_extA_sub_fderiv_extB {y : E} (hy : y ≠ 0) :
    fderiv ℝ extA y - fderiv ℝ extB y = ContinuousLinearMap.id ℝ E := by
  have h1 := ((contDiffAt_extA (k := 1) hy).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := ((contDiffAt_extB (k := 1) hy).differentiableAt one_ne_zero).hasFDerivAt
  have h3 := h1.sub h2
  have h4 : (extA - extB : E → E) = id := funext extA_sub_extB
  rw [h4] at h3
  exact h3.unique (hasFDerivAt_id y)

theorem hasFDerivAt_extRho (l : ℝ) {y : E} (hy : y ≠ 0) :
    HasFDerivAt (extRho l) (fderiv ℝ extA y + l • fderiv ℝ extB y) y := by
  have h1 := ((contDiffAt_extA (k := 1) hy).differentiableAt one_ne_zero).hasFDerivAt
  have h2 := ((contDiffAt_extB (k := 1) hy).differentiableAt one_ne_zero).hasFDerivAt
  exact h1.add (h2.const_smul l)

/-- Existence of Hestenes coefficients: `∑ μ_j (-λ_j)^k = 1` for `k ≤ m`. -/
theorem exists_hestenes_coeff (m : ℕ) :
    ∃ μ : Fin (m + 1) → ℝ, ∀ k ≤ m, ∑ j, μ j * (-(1 / ((j : ℝ) + 1))) ^ k = 1 := by
  set x : Fin (m + 1) → ℝ := fun j => -(1 / ((j : ℝ) + 1))
  have hx : Function.Injective x := by
    intro i j h
    simp only [x, neg_inj, one_div] at h
    have := inv_injective h
    simp only [add_left_inj, Nat.cast_inj] at this
    exact Fin.ext this
  have hu : IsUnit (Matrix.vandermonde x) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact (Matrix.det_vandermonde_ne_zero_iff.2 hx).isUnit
  obtain ⟨μ, hμ⟩ := Matrix.vecMul_surjective_iff_isUnit.2 hu (fun _ => 1)
  refine ⟨μ, fun k hk => ?_⟩
  have := congrFun hμ ⟨k, Nat.lt_succ_of_le hk⟩
  simpa [Matrix.vecMul, dotProduct, Matrix.vandermonde, x] using this


section Hestenes

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ}

/-- Hestenes radial reflection: `c • V` on the closed unit ball, `∑ μ_j • V (ρ_{λ_j} y)` outside. -/
noncomputable def hestenesExt (lam μ : Fin N → ℝ) (c : ℝ) (V : E → F) (y : E) : F :=
  if ‖y‖ ≤ 1 then c • V y else ∑ j, μ j • V (extRho (lam j) y)

theorem hestenesExt_of_le (lam μ : Fin N → ℝ) (c : ℝ) (V : E → F) {y : E} (hy : ‖y‖ ≤ 1) :
    hestenesExt lam μ c V y = c • V y := by
  simp only [hestenesExt, hy, ↓reduceIte]

theorem hestenesExt_of_one_le {lam μ : Fin N → ℝ} {c : ℝ} (V : E → F) (h0 : ∑ j, μ j = c)
    {y : E} (hy : 1 ≤ ‖y‖) : hestenesExt lam μ c V y = ∑ j, μ j • V (extRho (lam j) y) := by
  unfold hestenesExt
  split_ifs with h
  · have h1 : ‖y‖ = 1 := le_antisymm h hy
    simp only [extRho_of_norm_eq_one h1, ← Finset.sum_smul, h0]
  · rfl

omit [InnerProductSpace ℝ E] in
theorem isClosed_one_le_norm_ext : IsClosed {y : E | 1 ≤ ‖y‖} :=
  isClosed_le continuous_const continuous_norm

omit [InnerProductSpace ℝ E] in
theorem closedBall_union_one_le_norm_ext : closedBall (0 : E) 1 ∪ {y | 1 ≤ ‖y‖} = univ := by
  ext y; simp only [mem_union, mem_closedBall, dist_zero_right, mem_ofPred_eq, mem_univ, iff_true]
  exact le_total _ _

omit [InnerProductSpace ℝ E] in
theorem continuousAt_of_glue_ext {G : Type*} [TopologicalSpace G] {f : E → G} {y : E}
    (hs : ContinuousWithinAt f (closedBall 0 1) y) (ht : ContinuousWithinAt f {y | 1 ≤ ‖y‖} y) :
    ContinuousAt f y := by
  have := hs.union ht
  rwa [closedBall_union_one_le_norm_ext, continuousWithinAt_univ] at this

theorem hasFDerivAt_of_glue_ext {f : E → F} {f' : E →L[ℝ] F} {y : E}
    (hs : HasFDerivWithinAt f f' (closedBall 0 1) y) (ht : HasFDerivWithinAt f f' {y | 1 ≤ ‖y‖} y) :
    HasFDerivAt f f' y := by
  have := hs.union ht
  rwa [closedBall_union_one_le_norm_ext, hasFDerivWithinAt_univ] at this

theorem mapsTo_extRho {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    MapsTo (extRho l) ({y : E | 1 ≤ ‖y‖} ∩ extAnn) (closedBall 0 1) := fun _ hy => by
  rw [mem_closedBall, dist_zero_right]
  exact norm_extRho_le_one hl0 hl1 hy.1 hy.2.2

theorem continuousOn_hestenesExt {lam μ : Fin N → ℝ} {c : ℝ} {V : E → F}
    (hl0 : ∀ j, 0 < lam j) (hl1 : ∀ j, lam j ≤ 1) (hV : ContinuousOn V (closedBall 0 1))
    (h0 : ∑ j, μ j = c) : ContinuousOn (hestenesExt lam μ c V) extAnn := by
  intro y hy
  refine (continuousAt_of_glue_ext ?_ ?_).continuousWithinAt
  · by_cases hy1 : ‖y‖ ≤ 1
    · have hys : y ∈ closedBall (0 : E) 1 := by simpa using hy1
      exact ((hV y hys).const_smul c).congr
        (fun z hz => hestenesExt_of_le lam μ c V (by simpa using hz))
        (hestenesExt_of_le _ _ _ _ hy1)
    · exact continuousWithinAt_of_notMem_closure (by rw [closure_closedBall]; simpa using hy1)
  · by_cases hy1 : 1 ≤ ‖y‖
    · have hyt : y ∈ {y : E | 1 ≤ ‖y‖} ∩ extAnn := ⟨hy1, hy⟩
      have hsum : ContinuousWithinAt (fun z => ∑ j, μ j • V (extRho (lam j) z))
          ({y : E | 1 ≤ ‖y‖} ∩ extAnn) y := by
        refine tendsto_finsetSum _ fun j _ => ?_
        exact (ContinuousWithinAt.comp (f := extRho (lam j)) (g := V)
          (hV _ (mapsTo_extRho (hl0 j) (hl1 j) hyt))
          (contDiffAt_extRho (k := 0) (lam j)
            (ne_zero_of_mem_extAnn hy)).continuousAt.continuousWithinAt
          (mapsTo_extRho (hl0 j) (hl1 j))).const_smul (μ j)
      have h2 := hsum.congr (fun z hz => hestenesExt_of_one_le V h0 hz.1)
        (hestenesExt_of_one_le V h0 hy1)
      exact (continuousWithinAt_inter (isOpen_extAnn.mem_nhds hy)).1 h2
    · exact continuousWithinAt_of_notMem_closure
        (by rw [isClosed_one_le_norm_ext.closure_eq]; simpa using hy1)

theorem comp_sum_algebra_ext {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a b : Fin N → ℝ) (L : Fin N → E →L[ℝ] G) (A B : E →L[ℝ] E) :
    (∑ j, a j • L j).comp A + (∑ j, (a j * b j) • L j).comp B =
      ∑ j, a j • (L j).comp (A + b j • B) := by
  ext v
  simp [Finset.sum_add_distrib, smul_add, smul_smul]

/-- The derivative candidate of `hestenesExt`. -/
noncomputable def hestenesDer (lam μ : Fin N → ℝ) (c : ℝ) (V : E → F) (y : E) : E →L[ℝ] F :=
  (hestenesExt lam μ c (fderivWithin ℝ V (closedBall 0 1)) y).comp (fderiv ℝ extA y) +
    (hestenesExt lam (fun j => μ j * lam j) (-c) (fderivWithin ℝ V (closedBall 0 1)) y).comp
      (fderiv ℝ extB y)

theorem hasFDerivAt_hestenesExt {lam μ : Fin N → ℝ} {c : ℝ} {V : E → F}
    (hl0 : ∀ j, 0 < lam j) (hl1 : ∀ j, lam j ≤ 1) (hV : DifferentiableOn ℝ V (closedBall 0 1))
    (h0 : ∑ j, μ j = c) (h1 : ∑ j, μ j * lam j = -c) {y : E} (hy : y ∈ extAnn) :
    HasFDerivAt (hestenesExt lam μ c V) (hestenesDer lam μ c V y) y := by
  set DV := fderivWithin ℝ V (closedBall (0 : E) 1)
  have hy0 := ne_zero_of_mem_extAnn hy
  refine hasFDerivAt_of_glue_ext ?_ ?_
  · by_cases hy1 : ‖y‖ ≤ 1
    · have hys : y ∈ closedBall (0 : E) 1 := by simpa using hy1
      have hd : hestenesDer lam μ c V y = c • DV y := by
        simp only [hestenesDer, hestenesExt_of_le _ _ _ _ hy1]
        have hAB := fderiv_extA_sub_fderiv_extB hy0
        ext v
        have hv : fderiv ℝ extA y v - fderiv ℝ extB y v = v := by
          simpa using congrArg (fun T => T v) hAB
        conv_rhs => rw [← hv]
        simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, map_sub]
        simp [DV, sub_eq_add_neg]
      rw [hd]
      exact ((hV y hys).hasFDerivWithinAt.const_smul c).congr
        (fun z hz => hestenesExt_of_le lam μ c V (by simpa using hz))
        (hestenesExt_of_le _ _ _ _ hy1)
    · exact HasFDerivWithinAt.of_notMem_closure (by rw [closure_closedBall]; simpa using hy1)
  · by_cases hy1 : 1 ≤ ‖y‖
    · have hyt : y ∈ {y : E | 1 ≤ ‖y‖} ∩ extAnn := ⟨hy1, hy⟩
      have hsum : HasFDerivWithinAt (fun z => ∑ j, μ j • V (extRho (lam j) z))
          (∑ j, μ j • (DV (extRho (lam j) y)).comp (fderiv ℝ extA y + lam j • fderiv ℝ extB y))
          ({y : E | 1 ≤ ‖y‖} ∩ extAnn) y := by
        refine HasFDerivWithinAt.fun_sum fun j _ => HasFDerivWithinAt.const_smul ?_ (μ j)
        have hm := mapsTo_extRho (E := E) (hl0 j) (hl1 j)
        exact HasFDerivWithinAt.comp (g := V) (f := extRho (lam j)) y
          (hV _ (hm hyt)).hasFDerivWithinAt
          (hasFDerivAt_extRho (lam j) hy0).hasFDerivWithinAt hm
      have hd : hestenesDer lam μ c V y =
          ∑ j, μ j • (DV (extRho (lam j) y)).comp (fderiv ℝ extA y + lam j • fderiv ℝ extB y) := by
        rw [← comp_sum_algebra_ext]
        by_cases h1y : ‖y‖ ≤ 1
        · have hn : ‖y‖ = 1 := le_antisymm h1y hy1
          simp only [hestenesDer, hestenesExt_of_le _ _ _ _ h1y, extRho_of_norm_eq_one hn,
            ← Finset.sum_smul, h0, h1]
          rfl
        · simp only [hestenesDer, hestenesExt, h1y, ↓reduceIte]
          rfl
      have h2 := hsum.congr (fun z hz => hestenesExt_of_one_le V h0 hz.1)
        (hestenesExt_of_one_le V h0 hy1)
      rw [hd]
      exact (hasFDerivWithinAt_inter (isOpen_extAnn.mem_nhds hy)).1 h2
    · exact HasFDerivWithinAt.of_notMem_closure
        (by rw [isClosed_one_le_norm_ext.closure_eq]; simpa using hy1)

theorem uniqueDiffOn_closedBall_one_ext : UniqueDiffOn ℝ (closedBall (0 : E) 1) :=
  uniqueDiffOn_convex (convex_closedBall _ _) ⟨0, by
    rw [interior_closedBall _ one_ne_zero]; exact mem_ball_self one_pos⟩

/-- Main induction: the Hestenes extension of a `C^m` function on the closed ball (Mathlib's
`ContDiffOn` on `closedBall 0 1`) is `C^m` on the annulus, provided the moment conditions
`∑ μ_j (-λ_j)^k = c` hold for `k ≤ m`. -/
theorem contDiffOn_hestenesExt {lam : Fin N → ℝ} (hl0 : ∀ j, 0 < lam j)
    (hl1 : ∀ j, lam j ≤ 1) (m : ℕ) :
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (V : E → F) (μ : Fin N → ℝ) (c : ℝ),
      ContDiffOn ℝ m V (closedBall 0 1) → (∀ k ≤ m, ∑ j, μ j * (-lam j) ^ k = c) →
      ContDiffOn ℝ m (hestenesExt lam μ c V) extAnn := by
  induction m with
  | zero =>
    intro F _ _ V μ c hV hmom
    have h0 : ∑ j, μ j = c := by simpa using hmom 0 le_rfl
    rw [Nat.cast_zero, contDiffOn_zero] at hV ⊢
    exact continuousOn_hestenesExt hl0 hl1 hV h0
  | succ m ih =>
    intro F _ _ V μ c hV hmom
    have h0 : ∑ j, μ j = c := by simpa using hmom 0 (Nat.zero_le _)
    have h1 : ∑ j, μ j * lam j = -c := by
      have := hmom 1 (by omega)
      simp only [pow_one, mul_neg, Finset.sum_neg_distrib] at this
      linarith
    have hVd : DifferentiableOn ℝ V (closedBall 0 1) := hV.differentiableOn (by simp)
    have hDV : ContDiffOn ℝ m (fderivWithin ℝ V (closedBall 0 1)) (closedBall 0 1) :=
      hV.fderivWithin uniqueDiffOn_closedBall_one_ext (by push_cast; exact le_rfl)
    have hI1 := ih (fderivWithin ℝ V (closedBall 0 1)) μ c hDV fun k hk => hmom k (by omega)
    have hI2 := ih (fderivWithin ℝ V (closedBall 0 1)) (fun j => μ j * lam j) (-c) hDV
      fun k hk => by
        have := hmom (k + 1) (by omega)
        rw [← this, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    have hderiv := fun y (hy : y ∈ extAnn) => hasFDerivAt_hestenesExt (V := V) hl0 hl1 hVd h0 h1 hy
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_extAnn]
    refine ⟨fun y hy => (hderiv y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hA : ContDiffOn ℝ m (fderiv ℝ (extA (E := E))) extAnn :=
      (contDiffOn_extA (k := m + 1)).fderiv_of_isOpen isOpen_extAnn le_rfl
    have hB : ContDiffOn ℝ m (fderiv ℝ (extB (E := E))) extAnn :=
      (contDiffOn_extB (k := m + 1)).fderiv_of_isOpen isOpen_extAnn le_rfl
    exact ((hI1.clm_comp hA).add (hI2.clm_comp hB)).congr fun y hy => (hderiv y hy).fderiv

end Hestenes

/-- **`C^m` extension, ball version.** A function that is `C^m` on the closed unit ball (in
Mathlib's sense, `ContDiffOn ℝ m u (closedBall 0 1)`) agrees on the closed ball with a function that
is `C^m` on the open ball of radius `2`. -/
theorem exists_contDiffOn_extension_closedBall_ext {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (m : ℕ) {u : E → F} (hu : ContDiffOn ℝ m u (closedBall 0 1)) :
    ∃ W : E → F, ContDiffOn ℝ m W (ball 0 2) ∧ EqOn W u (closedBall 0 1) := by
  obtain ⟨μ, hμ⟩ := exists_hestenes_coeff m
  set lam : Fin (m + 1) → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hl0 : ∀ j, 0 < lam j := fun j => by positivity
  have hl1 : ∀ j, lam j ≤ 1 := fun j => by
    simp only [lam]
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ j)]
  have hW := contDiffOn_hestenesExt hl0 hl1 m u μ 1 hu hμ
  have heq : EqOn (hestenesExt lam μ 1 u) u (closedBall 0 1) := fun y hy => by
    rw [hestenesExt_of_le _ _ _ _ (by simpa using hy), one_smul]
  refine ⟨hestenesExt lam μ 1 u, fun y hy => ?_, heq⟩
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hy1 : ‖y‖ < 1
  · have hb : ball (0 : E) 1 ∈ 𝓝 y := isOpen_ball.mem_nhds (by simpa using hy1)
    have hu' := (hu.mono ball_subset_closedBall).contDiffAt hb
    exact hu'.congr_of_eventuallyEq (Filter.eventually_of_mem hb fun z hz =>
      heq (ball_subset_closedBall hz))
  · have hyA : y ∈ extAnn := ⟨by linarith [not_lt.1 hy1], by simpa using hy⟩
    exact hW.contDiffAt (isOpen_extAnn.mem_nhds hyA)

end Ball

section Bridge

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem uniqueDiffOn_closure_of_convex_ext {s : Set E} (hs : IsOpen s) (hconv : Convex ℝ s) :
    UniqueDiffOn ℝ (closure s) := by
  rcases s.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · subst h; simp [UniqueDiffOn]
  · exact uniqueDiffOn_convex hconv.closure
      ⟨x, interior_mono subset_closure (hs.interior_eq.symm ▸ hx)⟩

/-- Bridge: a function that is `C^m` on an open convex set `s`, continuous on `closure s`, and
whose iterated derivatives of orders `1, …, m` have limits within `s` at every point of
`closure s`, is `C^m` on `closure s` in Mathlib's sense. -/
theorem contDiffOn_closure_of_tendsto_iteratedFDeriv_ext {s : Set E} (hs : IsOpen s)
    (hconv : Convex ℝ s) (m : ℕ) :
    ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F),
      ContinuousOn f (closure s) → ContDiffOn ℝ m f s →
      (∀ k ≤ m, 0 < k → ∀ x ∈ closure s, ∃ L, Tendsto (iteratedFDeriv ℝ k f) (𝓝[s] x) (𝓝 L)) →
      ContDiffOn ℝ m f (closure s) := by
  induction m with
  | zero =>
    intro F _ _ f hfc _ _
    rw [Nat.cast_zero, contDiffOn_zero]
    exact hfc
  | succ m ih =>
    intro F _ _ f hfc hf hlim
    have hd : DifferentiableOn ℝ f s := hf.differentiableOn (by simp)
    have hlimD : ∀ k ≤ m, ∀ x ∈ closure s, ∃ L,
        Tendsto (iteratedFDeriv ℝ k (fderiv ℝ f)) (𝓝[s] x) (𝓝 L) := by
      intro k hk x hx
      obtain ⟨L, hL⟩ := hlim (k + 1) (by omega) (by omega) x hx
      set e := continuousMultilinearCurryRightEquiv' ℝ k E F
      refine ⟨e L, ?_⟩
      have h2 := (e.continuous.tendsto L).comp hL
      convert h2 using 1
      funext y
      simp [iteratedFDeriv_succ_eq_comp_right, e]
    have h1 : ∀ x ∈ closure s, ∃ L, Tendsto (fderiv ℝ f) (𝓝[s] x) (𝓝 L) := by
      intro x hx
      obtain ⟨L, hL⟩ := hlimD 0 (Nat.zero_le _) x hx
      set e := continuousMultilinearCurryFin0 ℝ E (E →L[ℝ] F)
      refine ⟨e L, ?_⟩
      have h2 := (e.continuous.tendsto L).comp hL
      convert h2 using 1
      funext y
      simp [e]
    set G := extendFrom s (fderiv ℝ f)
    have hfd : ContDiffOn ℝ m (fderiv ℝ f) s := hf.fderiv_of_isOpen hs (by push_cast; exact le_rfl)
    have hGs : EqOn G (fderiv ℝ f) s := fun x hx =>
      extendFrom_eq (subset_closure hx) (hfd.continuousOn x hx)
    have hGc : ContinuousOn G (closure s) := continuousOn_extendFrom subset_rfl h1
    have hGm : ContDiffOn ℝ m G s := hfd.congr hGs
    have hGlim : ∀ k ≤ m, 0 < k → ∀ x ∈ closure s, ∃ L,
        Tendsto (iteratedFDeriv ℝ k G) (𝓝[s] x) (𝓝 L) := by
      intro k hk _ x hx
      obtain ⟨L, hL⟩ := hlimD k hk x hx
      refine ⟨L, hL.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hev : G =ᶠ[𝓝 y] fderiv ℝ f := Filter.eventually_of_mem (hs.mem_nhds hy) hGs
      exact (hev.iteratedFDeriv ℝ k).eq_of_nhds.symm
    have hGcd := ih G hGc hGm hGlim
    rw [Nat.cast_add, Nat.cast_one,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
        (uniqueDiffOn_closure_of_convex_ext hs hconv)]
    exact ⟨by simp, G, hGcd, fun x hx => hasFDerivWithinAt_closure_of_tendsto_fderiv hd hconv hs
      (fun y hy => (hfc y hy).mono subset_closure) (tendsto_extendFrom (h1 x hx))⟩

end Bridge

end MongeAmpere
