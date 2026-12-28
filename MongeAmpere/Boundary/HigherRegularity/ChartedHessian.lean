/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Defs.IsUniformlyConvexDomain
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Monge–Ampère under a boundary chart

The gradient-dependent correction of the transformed Hessian comes from the second
derivative of the coordinate change. The transformed determinant is affine in its
normal diagonal entry when the other entries are fixed.
-/

public section

open Set Filter Matrix
open scoped Topology NNReal

namespace MongeAmpere

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The nonlinear Hessian chain rule used in the boundary chart. -/
theorem fderiv_fderiv_chart_comp {u : F → ℝ} {φ : E → F} {x : E}
    (hu : ContDiffAt ℝ 2 u (φ x)) (hφ : ContDiffAt ℝ 2 φ x) (a b : E) :
    fderiv ℝ (fderiv ℝ (u ∘ φ)) x a b =
      fderiv ℝ (fderiv ℝ u) (φ x) (fderiv ℝ φ x a) (fderiv ℝ φ x b) +
        fderiv ℝ u (φ x) (fderiv ℝ (fderiv ℝ φ) x a b) := by
  have hφ₁ : DifferentiableAt ℝ φ x := hφ.differentiableAt two_ne_zero
  have hφ₂ : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hu₂ : DifferentiableAt ℝ (fderiv ℝ u) (φ x) :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hchain : fderiv ℝ (u ∘ φ) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ u (φ y)).comp (fderiv ℝ φ y) := by
    have heU := hu.eventually (by simp)
    filter_upwards [hφ₁.continuousAt.tendsto.eventually heU, hφ.eventually (by simp)]
      with y hyu hyφ
    exact fderiv_comp y (hyu.differentiableAt two_ne_zero) (hyφ.differentiableAt two_ne_zero)
  have hcomp := ((hu₂.hasFDerivAt.comp x hφ₁.hasFDerivAt).clm_comp hφ₂.hasFDerivAt).fderiv
  simp only [Function.comp_apply] at hcomp
  rw [hchain.fderiv_eq, hcomp]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  exact add_comm _ _

/-- In the curvature correction the original gradient can be expressed in terms of
the gradient of the transformed function and the inverse chart Jacobian. -/
theorem fderiv_eq_chart_grad_inverse {u : F → ℝ} {φ : E → F} {x : E}
    (hu : DifferentiableAt ℝ u (φ x)) (hφ : DifferentiableAt ℝ φ x)
    (T : E ≃L[ℝ] F) (hT : fderiv ℝ φ x = T.toContinuousLinearMap) (a : F) :
    fderiv ℝ u (φ x) a = fderiv ℝ (u ∘ φ) x (T.symm a) := by
  rw [fderiv_comp x hu hφ, hT]
  simp

variable {d : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem euclidean_sum_basis (v : V) :
    (∑ i, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- Straighten a regular level set by using the negative defining function as the normal
coordinate. The target contains a neighbourhood of zero and the inverse is `C⁴` there. -/
theorem exists_c4_level_set_chart_with_formula {ρ : V → ℝ} (hρ : ContDiff ℝ 4 ρ) {x₀ : V}
    (hρ₀ : ρ x₀ = 0) (hnonzero : fderiv ℝ ρ x₀ ≠ 0) :
    ∃ (n : Fin d) (χ : OpenPartialHomeomorph V V),
      x₀ ∈ χ.source ∧ χ x₀ = 0 ∧ (0 : V) ∈ χ.target ∧ ContDiff ℝ 4 χ ∧
      ContDiffAt ℝ 4 χ.symm 0 ∧
      (∀ y, χ y = y - x₀ + (-ρ y - (y n - x₀ n)) • EuclideanSpace.single n 1) ∧
      ∀ y ∈ χ.target, ρ (χ.symm y) = -y n := by
  classical
  have hn : ∃ n : Fin d, fderiv ℝ ρ x₀ (EuclideanSpace.single n 1) ≠ 0 := by
    by_contra! h
    apply hnonzero
    ext v
    change fderiv ℝ ρ x₀ v = 0
    rw [← euclidean_sum_basis v, map_sum]
    simp [h]
  obtain ⟨n, hn⟩ := hn
  let e : V := EuclideanSpace.single n 1
  let p : V →L[ℝ] ℝ := EuclideanSpace.proj n
  let s (x : V) := -ρ x - (p x - p x₀)
  let ψ (x : V) := x - x₀ + s x • e
  let L : V →L[ℝ] V := ContinuousLinearMap.id ℝ V + (-(fderiv ℝ ρ x₀) - p).smulRight e
  have hnormal (x : V) : ψ x n = -ρ x := by
    simp [ψ, s, p, e, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun z hz => by
    have hzcoord (i : Fin d) : z i + (-fderiv ℝ ρ x₀ z - z n) * e i = 0 := by
      simpa [L, p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        congrArg (fun w : V => w i) hz
    have hzrep : z = z n • e := by
      ext i
      by_cases hi : i = n
      · subst i
        simp [e, PiLp.smul_apply, smul_eq_mul]
      · simpa [e, PiLp.smul_apply, smul_eq_mul, Pi.single_apply, hi, Ne.symm hi] using hzcoord i
    have hzero : fderiv ℝ ρ x₀ z = 0 := by
      have h := hzcoord n
      simp [e] at h
      linarith only [h]
    rw [hzrep, map_smul, smul_eq_mul] at hzero
    simpa [e, (mul_eq_zero.mp hzero).resolve_right hn] using hzrep
  let T : V ≃L[ℝ] V := (LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv
  have hψ : ContDiff ℝ 4 ψ :=
    (contDiff_id.sub contDiff_const).add ((hρ.neg.sub (p.contDiff.sub contDiff_const)).smul
      contDiff_const)
  have hψ' : HasFDerivAt ψ (T : V →L[ℝ] V) x₀ := by
    change HasFDerivAt ψ L x₀
    have hs := (((hρ.contDiffAt (x := x₀)).differentiableAt (by norm_num)).hasFDerivAt.neg.sub
      ((p.hasFDerivAt (x := x₀)).sub_const (p x₀))).smul_const e
    exact ((hasFDerivAt_id x₀).sub_const x₀).add hs
  have hψ₀ : ψ x₀ = 0 := by simp [ψ, s, hρ₀]
  let χ := hψ.contDiffAt.toOpenPartialHomeomorph ψ hψ' (by norm_num)
  have htarget : (0 : V) ∈ χ.target := by
    simpa only [hψ₀] using hψ.contDiffAt.image_mem_toOpenPartialHomeomorph_target hψ' (by norm_num)
  refine ⟨n, χ, hψ.contDiffAt.mem_toOpenPartialHomeomorph_source hψ' (by norm_num),
    hψ₀, htarget, hψ, ?_, fun _ => rfl, ?_⟩
  · have hinverse := hψ.contDiffAt.to_localInverse hψ' (by norm_num)
    change ContDiffAt ℝ 4 χ.symm (ψ x₀) at hinverse
    simpa only [hψ₀] using hinverse
  · intro y hy
    have h := hnormal (χ.symm y)
    change χ (χ.symm y) n = -ρ (χ.symm y) at h
    rw [χ.right_inv hy] at h
    linarith only [h]

/-- Straighten a regular level set with the negative defining function as normal coordinate. -/
theorem exists_c4_level_set_chart {ρ : V → ℝ} (hρ : ContDiff ℝ 4 ρ) {x₀ : V}
    (hρ₀ : ρ x₀ = 0) (hnonzero : fderiv ℝ ρ x₀ ≠ 0) :
    ∃ (n : Fin d) (χ : OpenPartialHomeomorph V V),
      x₀ ∈ χ.source ∧ χ x₀ = 0 ∧ (0 : V) ∈ χ.target ∧ ContDiff ℝ 4 χ ∧
      ContDiffAt ℝ 4 χ.symm 0 ∧ ∀ y ∈ χ.target, ρ (χ.symm y) = -y n := by
  obtain ⟨n, χ, hs, hc, ht, hd, hi, -, hnormal⟩ :=
    exists_c4_level_set_chart_with_formula hρ hρ₀ hnonzero
  exact ⟨n, χ, hs, hc, ht, hd, hi, hnormal⟩

/-- In the chart of a uniformly convex `C⁴` domain, the part of the domain in the chart
corresponds to the positive normal half-space. -/
theorem IsUniformlyConvexDomain.exists_c4_boundary_chart_with_formula {α : ℝ≥0} {Ω : Set V}
    (hΩ : IsUniformlyConvexDomain 4 α Ω) {x₀ : V} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (n : Fin d) (χ : OpenPartialHomeomorph V V) (ρ : V → ℝ),
      x₀ ∈ χ.source ∧ χ x₀ = 0 ∧ (0 : V) ∈ χ.target ∧ ContDiff ℝ 4 χ ∧
      ContDiffAt ℝ 4 χ.symm 0 ∧ ContDiff ℝ 4 ρ ∧
      (∀ r : ℝ, ∃ C : ℝ≥0, HolderOnWith C α (iteratedFDeriv ℝ 4 ρ) (Metric.closedBall 0 r)) ∧
      (∀ y, χ y = y - x₀ + (-ρ y - (y n - x₀ n)) • EuclideanSpace.single n 1) ∧
      ∀ y ∈ χ.target,
        (χ.symm y ∈ Ω ↔ 0 < y n) ∧ (χ.symm y ∈ frontier Ω ↔ y n = 0) := by
  obtain ⟨ρ, hρ, hρH, hΩρ, hgrad, -⟩ := hΩ.exists_definingFunction
  have hle (x : V) (hx : x ∈ closure Ω) : ρ x ≤ 0 := ContinuousWithinAt.closure_le hx
    hρ.continuous.continuousAt.continuousWithinAt continuousWithinAt_const fun x hx => by
      rw [hΩρ] at hx
      exact (show ρ x < 0 from hx).le
  have hzero (x : V) (hx : x ∈ frontier Ω) : ρ x = 0 :=
    (hle x hx.1).antisymm (le_of_not_gt fun hneg => hx.2 <| by
      rw [hΩ.isOpen.interior_eq, hΩρ]
      exact hneg)
  have hxzero := hzero x₀ hx₀
  obtain ⟨n, χ, hs, hc, ht, hd, hi, hformula, hnormal⟩ :=
    exists_c4_level_set_chart_with_formula hρ hxzero (hgrad _ hxzero)
  have hpos (y : V) (hy : y ∈ χ.target) : χ.symm y ∈ Ω ↔ 0 < y n := by
    rw [hΩρ]
    change ρ (χ.symm y) < 0 ↔ 0 < y n
    rw [hnormal y hy, neg_lt_zero]
  refine ⟨n, χ, ρ, hs, hc, ht, hd, hi, hρ, hρH, hformula, fun y hy => ⟨hpos y hy, ?_⟩⟩
  constructor
  · intro hyfront
    simpa only [hzero _ hyfront, neg_eq_zero] using (hnormal y hy).symm
  · intro hyzero
    let z (t : ℝ) := y + t • EuclideanSpace.single n (1 : ℝ)
    have hz : Tendsto z (𝓝[>] 0) (𝓝 y) := by
      have hc : Continuous z := by dsimp [z]; fun_prop
      simpa only [z, zero_smul, add_zero] using hc.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
    have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), χ.symm (z t) ∈ Ω := by
      filter_upwards [hz.eventually (χ.open_target.mem_nhds hy), self_mem_nhdsWithin] with t hzt ht
      refine (hpos _ hzt).2 ?_
      simpa [z, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hyzero] using (show 0 < t from ht)
    refine ⟨mem_closure_of_tendsto ((χ.continuousAt_symm hy).tendsto.comp hz) hmem, ?_⟩
    rw [hΩ.isOpen.interior_eq, hpos y hy, hyzero]
    exact lt_irrefl _

/-- The boundary chart maps the domain to the positive half-space and the boundary to
the flat face. -/
theorem IsUniformlyConvexDomain.exists_c4_boundary_chart {α : ℝ≥0} {Ω : Set V}
    (hΩ : IsUniformlyConvexDomain 4 α Ω) {x₀ : V} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (n : Fin d) (χ : OpenPartialHomeomorph V V),
      x₀ ∈ χ.source ∧ χ x₀ = 0 ∧ (0 : V) ∈ χ.target ∧ ContDiff ℝ 4 χ ∧
      ContDiffAt ℝ 4 χ.symm 0 ∧ ∀ y ∈ χ.target,
        (χ.symm y ∈ Ω ↔ 0 < y n) ∧ (χ.symm y ∈ frontier Ω ↔ y n = 0) := by
  obtain ⟨n, χ, -, hs, hc, ht, hd, hi, _, _, _, hside⟩ :=
    hΩ.exists_c4_boundary_chart_with_formula hx₀
  exact ⟨n, χ, hs, hc, ht, hd, hi, hside⟩

theorem hessian_apply_basis_sum (u : V → ℝ) (x a b : V) :
    fderiv ℝ (fderiv ℝ u) x a b =
      ∑ i, ∑ j, a i * hessianMatrix u x i j * b j := by
  conv_lhs => rw [← euclidean_sum_basis a, ← euclidean_sum_basis b]
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, hessianMatrix, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Subtracting the chart curvature from the transformed Hessian gives the congruence
of the original Hessian by the chart Jacobian. -/
theorem hessian_sub_chart_curvature {u : V → ℝ} {φ : V → V} {x : V}
    (hu : ContDiffAt ℝ 2 u (φ x)) (hφ : ContDiffAt ℝ 2 φ x) :
    let J : Matrix (Fin d) (Fin d) ℝ := fun a i => fderiv ℝ φ x (EuclideanSpace.single i 1) a
    let B : Matrix (Fin d) (Fin d) ℝ := fun i j => fderiv ℝ u (φ x)
      (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    hessianMatrix (u ∘ φ) x - B = Jᵀ * hessianMatrix u (φ x) * J := by
  intro J B
  ext i j
  rw [Matrix.sub_apply, hessianMatrix, fderiv_fderiv_chart_comp hu hφ]
  change _ + B i j - B i j = _
  rw [add_sub_cancel_right, hessian_apply_basis_sum, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Finset.sum_mul, J]
  exact Finset.sum_comm

/-- If `u` has Hessian determinant one, the Hessian of `u ∘ φ`, minus the chart
curvature correction, has determinant `det(Dφ)²`. -/
theorem det_hessian_sub_chart_curvature {u : V → ℝ} {φ : V → V} {x : V}
    (hu : ContDiffAt ℝ 2 u (φ x)) (hφ : ContDiffAt ℝ 2 φ x)
    (hdet : (hessianMatrix u (φ x)).det = 1) :
    let J : Matrix (Fin d) (Fin d) ℝ := fun a i => fderiv ℝ φ x (EuclideanSpace.single i 1) a
    let B : Matrix (Fin d) (Fin d) ℝ := fun i j => fderiv ℝ u (φ x)
      (fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (hessianMatrix (u ∘ φ) x - B).det = J.det ^ 2 := by
  intro J B
  have heq := hessian_sub_chart_curvature hu hφ
  dsimp only at heq
  change hessianMatrix (u ∘ φ) x - B = Jᵀ * hessianMatrix u (φ x) * J at heq
  rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet, mul_one, pow_two]

/-- Updating only the normal diagonal entry in the transformed Hessian changes its
determinant by that increment times the normal cofactor. -/
theorem det_update_normal_diagonal {n : Fin d} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    (A.updateRow n (Function.update (A n) n t)).det =
      A.det + (t - A n n) * A.adjugate n n := by
  classical
  have hrow : Function.update (A n) n t = A n + (t - A n n) • Pi.single n 1 := by
    funext j
    by_cases hj : j = n
    · subst j
      simp
    · simp [hj]
  rw [hrow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
    ← Matrix.adjugate_apply]

/-- Recover the normal diagonal entry of the transformed Hessian from the determinant
when the normal cofactor is nonzero. -/
theorem normal_diagonal_eq_of_det_update {n : Fin d} (A : Matrix (Fin d) (Fin d) ℝ)
    {t b : ℝ} (hcof : A.adjugate n n ≠ 0)
    (hdet : (A.updateRow n (Function.update (A n) n t)).det = b) :
    t = A n n + (b - A.det) / A.adjugate n n := by
  rw [det_update_normal_diagonal] at hdet
  have h : t - A n n = (b - A.det) / A.adjugate n n :=
    (eq_div_iff hcof).2 (by linarith only [hdet])
  linarith only [h]

end MongeAmpere

end
