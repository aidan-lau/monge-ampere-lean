/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MongeAmpere.Pogorelov.FourthDerivativeCalculus
import MongeAmpere.Pogorelov.Eigenbasis
import MongeAmpere.Basic.EllipticInverse
import MongeAmpere.ModelSolution.LinearizedEquation
import MongeAmpere.Dirichlet.Smooth.Estimate.HessianBoundOfBoundary
import MongeAmpere.Dirichlet.Smooth.Domain.ConvexDefiningFunction
import MongeAmpere.Viscosity.ClassicalSolution
import MongeAmpere.Viscosity.VariableDensity
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The linearized operator on first-order expressions

For `w ∈ C³`, `D²w(x) > 0` with orthonormal eigenbasis `bᵢ` and eigenvalues `λᵢ`, and the
linearized Monge–Ampère operator `L ψ = tr ((D²w)⁻¹ D²ψ) = ∑ λᵢ⁻¹ D²ψ[bᵢ, bᵢ]`:

* `fderiv_fderiv_field_diag`:
  `D²(Dw(·)(a ·))[v, v] = Dw(D²a[v, v]) + 2 D²w[v, Da v] + D³w[v, v, a]`;
* `sum_inv_mul_hessian_field_eq`:
  `L (Dw(·)(a ·)) = D(log det D²w)(a) + 2 tr Da + ∑ λᵢ⁻¹ Dw(D²a[bᵢ, bᵢ])`
  (differentiate the equation once along the field `a`);
* `nonneg_of_frontier_nonneg`: minimum principle for functions with a negative weighted sum of
  second derivatives in `U`.
-/

public section

namespace MongeAmpere

open Set Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Second derivative along the diagonal of `y ↦ Dw(y)(a y)`. -/
theorem fderiv_fderiv_field_diag {w : E → ℝ} {a : E → E} {x : E} (hw : ContDiffAt ℝ 3 w x)
    (ha : ContDiffAt ℝ 2 a x) (v : E) :
    fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ w z (a z))) x v v =
      fderiv ℝ w x (fderiv ℝ (fderiv ℝ a) x v v) +
        2 * fderiv ℝ (fderiv ℝ w) x v (fderiv ℝ a x v) +
        fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x v v (a x) := by
  have hw1 : ContDiffAt ℝ 2 (fderiv ℝ w) x := hw.fderiv_right (m := 2) (by norm_num)
  have hφ : ContDiffAt ℝ 2 (fun z => fderiv ℝ w z (a z)) x := hw1.clm_apply ha
  have hdφ : DifferentiableAt ℝ (fderiv ℝ (fun z => fderiv ℝ w z (a z))) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hev : (fun y => fderiv ℝ (fun z => fderiv ℝ w z (a z)) y v) =ᶠ[𝓝 x]
      fun y => fderiv ℝ w y (fderiv ℝ a y v) + fderiv ℝ (fderiv ℝ w) y v (a y) := by
    filter_upwards [hw1.eventually (by simp), ha.eventually (by simp)] with y hy1 hy2
    have h1 : DifferentiableAt ℝ (fderiv ℝ w) y := hy1.differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ a y := hy2.differentiableAt (by simp)
    rw [(h1.hasFDerivAt.clm_apply h2.hasFDerivAt).fderiv]
    simp
  have hd1 : DifferentiableAt ℝ (fderiv ℝ w) x := hw1.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ w)) x :=
    (hw1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hda : DifferentiableAt ℝ a x := ha.differentiableAt (by simp)
  have hdda : DifferentiableAt ℝ (fderiv ℝ a) x :=
    (ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hT1 := hd1.hasFDerivAt.clm_apply (hdda.hasFDerivAt.clm_apply (hasFDerivAt_const v x))
  have hT2 := (hd2.hasFDerivAt.clm_apply (hasFDerivAt_const v x)).clm_apply hda.hasFDerivAt
  have hT : HasFDerivAt (fun y => fderiv ℝ w y (fderiv ℝ a y v) +
      fderiv ℝ (fderiv ℝ w) y v (a y)) _ x := hT1.add hT2
  rw [← fderiv_apply_const hdφ v v, hev.fderiv_eq, hT.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add]
  ring

/-- **The linearized operator on `Dw(·)(a ·)`.** For `w ∈ C³`, `a ∈ C²` near `x`,
`det D²w(x) > 0` and an orthonormal eigenbasis `bᵢ` of `D²w(x)` with eigenvalues `λᵢ ≠ 0`:
`∑ λᵢ⁻¹ D²(Dw(·)(a ·))[bᵢ, bᵢ] = D(log det D²w)(a) + 2 ∑ ⟪Da bᵢ, bᵢ⟫ + ∑ λᵢ⁻¹ Dw(D²a[bᵢ, bᵢ])`. -/
theorem sum_inv_mul_hessian_field_eq {V : Set E} (hV : IsOpen V) {w : E → ℝ} {a : E → E}
    (hw : ContDiffOn ℝ 3 w V) (ha : ContDiffOn ℝ 2 a V) {x : E} (hx : x ∈ V)
    (hdet : 0 < (hessian w x).det) {b : OrthonormalBasis (Fin n) ℝ E} {lam : Fin n → ℝ}
    (hb : ∀ i, hessian w x (b i) = lam i • b i) (hlam : ∀ i, lam i ≠ 0) :
    ∑ i, (lam i)⁻¹ * ⟪hessian (fun z => fderiv ℝ w z (a z)) x (b i), b i⟫_ℝ =
      fderiv ℝ (fun y => Real.log (hessian w y).det) x (a x) +
        2 * ∑ i, ⟪fderiv ℝ a x (b i), b i⟫_ℝ +
        ∑ i, (lam i)⁻¹ * fderiv ℝ w x (fderiv ℝ (fderiv ℝ a) x (b i) (b i)) := by
  have hwx : ContDiffAt ℝ 3 w x := hw.contDiffAt (hV.mem_nhds hx)
  have hax : ContDiffAt ℝ 2 a x := ha.contDiffAt (hV.mem_nhds hx)
  have hHs := hessian_inner_symm (hwx.of_le (by norm_num))
  obtain ⟨B, hBA, hAB⟩ := exists_mul_eq_one_of_det_ne_zero hdet.ne'
  let u : (E →L[ℝ] E)ˣ := ⟨hessian w x, B, hAB, hBA⟩
  have hinv : Ring.inverse (hessian w x) = B := by
    change Ring.inverse (u : E →L[ℝ] E) = _
    rw [Ring.inverse_unit]
    rfl
  have hg2 : ContDiffAt ℝ 2 (gradient w) x :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x
      (hwx.fderiv_right (m := 2) (by norm_num))
  have hHd : DifferentiableAt ℝ (hessian w) x :=
    (hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hlog := fderiv_log_det_apply hHd hdet (a x)
  rw [hinv, trace_inv_mul_eq hHs hb hlam hBA hAB] at hlog
  have hterm : ∀ i, (lam i)⁻¹ * ⟪hessian (fun z => fderiv ℝ w z (a z)) x (b i), b i⟫_ℝ =
      (lam i)⁻¹ * fderiv ℝ w x (fderiv ℝ (fderiv ℝ a) x (b i) (b i)) +
        2 * ⟪fderiv ℝ a x (b i), b i⟫_ℝ +
        (lam i)⁻¹ * ⟪fderiv ℝ (hessian w) x (a x) (b i), b i⟫_ℝ := by
    intro i
    rw [hessian_inner, fderiv_fderiv_field_diag hwx hax, inner_fderiv_hessian_apply hwx,
      fderiv3_rotate hV hw hx (b i) (b i) (a x), ← hessian_inner, hb i, real_inner_smul_left,
      real_inner_comm]
    field_simp [hlam i]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← hlog]
  ring

/-- Upper bound for `∑ λᵢ⁻¹ D²(Dw(·)(a ·))[bᵢ, bᵢ]` (`λᵢ > 0`). -/
theorem sum_inv_mul_hessian_field_le {V : Set E} (hV : IsOpen V) {w : E → ℝ} {a : E → E}
    (hw : ContDiffOn ℝ 3 w V) (ha : ContDiffOn ℝ 2 a V) {x : E} (hx : x ∈ V)
    (hdet : 0 < (hessian w x).det) {b : OrthonormalBasis (Fin n) ℝ E} {lam : Fin n → ℝ}
    (hb : ∀ i, hessian w x (b i) = lam i • b i) (hlam : ∀ i, 0 < lam i) :
    ∑ i, (lam i)⁻¹ * ⟪hessian (fun z => fderiv ℝ w z (a z)) x (b i), b i⟫_ℝ ≤
      ‖fderiv ℝ (fun y => Real.log (hessian w y).det) x‖ * ‖a x‖ + 2 * n * ‖fderiv ℝ a x‖ +
        ‖fderiv ℝ w x‖ * ‖fderiv ℝ (fderiv ℝ a) x‖ * ∑ i, (lam i)⁻¹ := by
  rw [sum_inv_mul_hessian_field_eq hV hw ha hx hdet hb fun i => (hlam i).ne']
  have h1 := (fderiv ℝ (fun y => Real.log (hessian w y).det) x).le_opNorm (a x)
  have h1' := le_abs_self (fderiv ℝ (fun y => Real.log (hessian w y).det) x (a x))
  rw [← Real.norm_eq_abs] at h1'
  have h2 : ∑ i, ⟪fderiv ℝ a x (b i), b i⟫_ℝ ≤ n * ‖fderiv ℝ a x‖ := by
    have : ∀ i, ⟪fderiv ℝ a x (b i), b i⟫_ℝ ≤ ‖fderiv ℝ a x‖ := by
      intro i
      calc ⟪fderiv ℝ a x (b i), b i⟫_ℝ ≤ ‖fderiv ℝ a x (b i)‖ * ‖b i‖ := real_inner_le_norm _ _
        _ ≤ ‖fderiv ℝ a x‖ * ‖b i‖ * ‖b i‖ := by gcongr; exact (fderiv ℝ a x).le_opNorm _
        _ = ‖fderiv ℝ a x‖ := by rw [b.norm_eq_one]; ring
    calc ∑ i, ⟪fderiv ℝ a x (b i), b i⟫_ℝ ≤ ∑ _i : Fin n, ‖fderiv ℝ a x‖ :=
          Finset.sum_le_sum fun i _ => this i
      _ = n * ‖fderiv ℝ a x‖ := by simp
  have h3 : ∑ i, (lam i)⁻¹ * fderiv ℝ w x (fderiv ℝ (fderiv ℝ a) x (b i) (b i)) ≤
      ∑ i, (lam i)⁻¹ * (‖fderiv ℝ w x‖ * ‖fderiv ℝ (fderiv ℝ a) x‖) := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (hlam i).le)
    calc fderiv ℝ w x (fderiv ℝ (fderiv ℝ a) x (b i) (b i))
        ≤ ‖fderiv ℝ w x (fderiv ℝ (fderiv ℝ a) x (b i) (b i))‖ := Real.le_norm_self _
      _ ≤ ‖fderiv ℝ w x‖ * ‖fderiv ℝ (fderiv ℝ a) x (b i) (b i)‖ := (fderiv ℝ w x).le_opNorm _
      _ ≤ ‖fderiv ℝ w x‖ * (‖fderiv ℝ (fderiv ℝ a) x‖ * ‖b i‖ * ‖b i‖) := by
          gcongr
          exact ((fderiv ℝ (fderiv ℝ a) x).le_opNorm₂ _ _)
      _ = ‖fderiv ℝ w x‖ * ‖fderiv ℝ (fderiv ℝ a) x‖ := by rw [b.norm_eq_one]; ring
  rw [← Finset.sum_mul] at h3
  rw [mul_comm (∑ i, (lam i)⁻¹)] at h3
  linarith

/-- **Minimum principle.** Let `U` be bounded and open, `ψ` continuous on `closure U` and `C²` in
`U`, and suppose that at each point of `U` some nonnegative combination of second directional
derivatives of `ψ` is negative. Then `ψ ≥ 0` on `∂U` implies `ψ ≥ 0` on `closure U`. -/
theorem nonneg_of_frontier_nonneg {U : Set E} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {ψ : E → ℝ} (hψc : ContinuousOn ψ (closure U)) (hψ2 : ∀ x ∈ U, ContDiffAt ℝ 2 ψ x)
    (hL : ∀ x ∈ U, ∃ (b : Fin n → E) (κ : Fin n → ℝ), (∀ i, 0 ≤ κ i) ∧
      ∑ i, κ i * ⟪hessian ψ x (b i), b i⟫_ℝ < 0)
    (hbd : ∀ x ∈ frontier U, 0 ≤ ψ x) : ∀ x ∈ closure U, 0 ≤ ψ x := by
  intro x hx
  obtain ⟨x₀, hx₀, hmin⟩ := hUb.isCompact_closure.exists_isMinOn ⟨x, hx⟩ hψc
  have hx₀f : x₀ ∈ frontier U := by
    by_contra hnf
    have hx₀U : x₀ ∈ U := by
      rw [closure_eq_self_union_frontier] at hx₀
      exact hx₀.resolve_right hnf
    have hloc : IsLocalMin ψ x₀ :=
      hmin.isLocalMin (mem_of_superset (hUo.mem_nhds hx₀U) subset_closure)
    obtain ⟨b, κ, hκ, hneg⟩ := hL x₀ hx₀U
    have : 0 ≤ ∑ i, κ i * ⟪hessian ψ x₀ (b i), b i⟫_ℝ :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (hκ i) (inner_hessian_nonneg_of_isLocalMin (hψ2 x₀ hx₀U) hloc (b i))
    linarith
  exact (hbd x₀ hx₀f).trans (isMinOn_iff.mp hmin x hx)

end MongeAmpere

end
