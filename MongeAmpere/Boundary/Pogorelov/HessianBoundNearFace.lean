/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.HessianBoundOnFace
import MongeAmpere.Pogorelov.InteriorMaximum
import MongeAmpere.Dirichlet.Smooth.Domain.ConvexDefiningFunction
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.PathC2Bound
import MongeAmpere.Elliptic.EvansKrylov.MeasureEstimate
import MongeAmpere.InteriorC2Alpha.HessianOfPointwiseExpansion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# [S] Prop. 6.1, Step 3: the Pogorelov estimate in the half domain

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §6, proof of Prop. 6.1, Step 3 (p. 25–26):
"We apply the classical Pogorelov estimate in the set `F := {u < k²/4}`. Precisely if the
maximal value of `log(k²/4 - u) + log u_{ii} + ½ u_i²` occurs in the interior of `F` then this
value is bounded by a constant depending only on `n` and `max_F |∇u|` (see [C2]). From step 2,
the expression is bounded above on `∂F` and the estimate follows."

## Deviation: the set `F`

Step 2 bounds `D²u` on the face only on `B_{k/4}`, and Step 1 bounds `∇u` only on `Ω̄ ∩ B̄_{k/2}`.
Instead of Savin's sublevel set `{u < k²/4}` (whose localization needs the full Step 1 and Savin's
`u ≥ 1` off the face) we use the section of `u` cut by a plane through the Step 1 barrier at
`x₀ = 0`:

  `v = u + A K ⟪e, ·⟫ - h`,  `F = {v < 0}`,  `h = ε (k/8)²`,

where `ε, A, K` are the Step 1 barrier constants (`barrierEps`, `barrierA`, `barrierK`). The
Step 1 barrier gives `u ≥ ε |y|² - A K ⟪e, y⟫` on `Ω̄` (`faceTangent_sub_le` at `x₀ = 0`), so
`v ≥ ε |y|² - h` and `F̄ ⊆ B̄_{k/8}` (`norm_le_of_pogShift_nonpos`): on `F̄` the gradient bound
of Step 1 holds and `∂F ∩ ∂Ω` lies on the face part `B_{k/4}` where Step 2 bounds `D²u`. No
hypothesis beyond `HalfDomainSetting` is needed.

The maximum-point computation is MA's `pogorelov_interior` (the core of its proof of (F8a)),
applied to `v` with the cut-off `-v - h/4` (the function `W = (-v - h/4) ‖D²v‖ e^{|∇v|²/2}`, the
exponential of Savin's expression with the operator norm in place of `u_{ii}`).

## Main results

* `HalfDomainSetting.norm_hessian_le_of_pogShift_le`: `‖D²u‖ ≤ C₃` where `v ≤ -h/2`;
* `HalfDomainSetting.norm_hessian_le` (**Step 3**): `‖D²u(x)‖ ≤ C₃(n, k)` for `x ∈ Ω̄`,
  `|x| ≤ r₃(n, k) = h / (2 M)` (`pogRadius`), with `M = C_L + A K` (`pogGrad`);
* `HalfDomainSetting.inner_hessian_ge`: `D²u ≥ λ(n, k) Id` there (uniform ellipticity,
  `λ = 1/(2ⁿ C₃^{n-1})`), from `det D²u = 1`.

All for `0 ≤ δ ≤ min(1/2, δ₁(n, k))` (`deltaSmall`).
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The level `h = ε (k/8)²` of the Pogorelov section. -/
@[expose] noncomputable def pogLevel (k : ℝ) : ℝ := barrierEps k * (k / 8) ^ 2

/-- The slope `A K` of the Step 1 barrier at `0`. -/
@[expose] noncomputable def pogSlope (n : ℕ) (k : ℝ) : ℝ := barrierA n k * barrierK k

/-- The gradient bound `M = C_L + A K` for `v = u + A K ⟪e, ·⟫ - h` on `Ω̄ ∩ B̄_{k/2}`. -/
@[expose] noncomputable def pogGrad (n : ℕ) (k : ℝ) : ℝ := lipConst n k + pogSlope n k

/-- The bound on `W = (-v - h/4) ‖D²v‖ e^{|∇v|²/2}` at its maximum point. -/
@[expose] noncomputable def pogConst (n : ℕ) (k : ℝ) : ℝ :=
  max (n + 2 * pogGrad n k ^ 2 + pogGrad n k) (pogLevel k * hessConst n k) *
    Real.exp (pogGrad n k ^ 2 / 2)

/-- The radius `r₃ = h / (2M)` of Step 3. -/
@[expose] noncomputable def pogRadius (n : ℕ) (k : ℝ) : ℝ := pogLevel k / (2 * pogGrad n k)

/-- The Hessian bound `C₃ = 4 W_max / h` of Step 3. -/
@[expose] noncomputable def hessBound (n : ℕ) (k : ℝ) : ℝ := 4 * pogConst n k / pogLevel k

/-- The ellipticity constant `λ = 1/(2ⁿ C₃^{n-1})` of Step 3. -/
@[expose] noncomputable def ellipConst (n : ℕ) (k : ℝ) : ℝ :=
  1 / (2 ^ n * hessBound n k ^ (n - 1))

/-- The Pogorelov function `v = u + A K ⟪e, ·⟫ - h`. -/
@[expose] noncomputable def pogShift (n : ℕ) (k : ℝ) (e : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  u y + (⟪pogSlope n k • e, y⟫_ℝ + -pogLevel k)

theorem pogShift_def (k : ℝ) (e : E) (u : E → ℝ) (y : E) :
    pogShift n k e u y = u y + (⟪pogSlope n k • e, y⟫_ℝ + -pogLevel k) := rfl

/-! ### The constants -/

theorem pogLevel_pos {k : ℝ} (hk : 0 < k) : 0 < pogLevel k := by
  have := barrierEps_pos hk; unfold pogLevel; positivity

theorem pogSlope_pos (n : ℕ) {k : ℝ} (hk : 0 < k) : 0 < pogSlope n k := by
  have := one_le_barrierA n hk
  have : 0 < barrierK k := by unfold barrierK; positivity
  unfold pogSlope; positivity

theorem lipConst_pos (n : ℕ) {k : ℝ} (hk : 0 < k) : 0 < lipConst n k := by
  have := one_le_barrierA n hk
  have : 0 < barrierK k := by unfold barrierK; positivity
  have : 0 ≤ lowerBound n k := by unfold lowerBound; positivity
  unfold lipConst; positivity

theorem pogGrad_pos (n : ℕ) {k : ℝ} (hk : 0 < k) : 0 < pogGrad n k := by
  have := lipConst_pos n hk; have := pogSlope_pos n hk; unfold pogGrad; positivity

theorem hessConst_pos (n : ℕ) (k : ℝ) : 0 < hessConst n k := by
  unfold hessConst; have := le_max_left 2 (normalConst n k); linarith

theorem pogConst_nonneg (n : ℕ) {k : ℝ} (hk : 0 < k) : 0 ≤ pogConst n k := by
  have := pogGrad_pos n hk
  have h1 : 0 ≤ (n : ℝ) + 2 * pogGrad n k ^ 2 + pogGrad n k := by positivity
  have h2 := le_max_left ((n : ℝ) + 2 * pogGrad n k ^ 2 + pogGrad n k)
    (pogLevel k * hessConst n k)
  unfold pogConst
  exact mul_nonneg (h1.trans h2) (Real.exp_pos _).le

theorem pogRadius_pos (n : ℕ) {k : ℝ} (hk : 0 < k) : 0 < pogRadius n k := by
  have := pogLevel_pos hk; have := pogGrad_pos n hk; unfold pogRadius; positivity

/-- `r₃ ≤ k/2` (in fact `M r₃ = h/2` is tiny). -/
theorem pogRadius_le {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) : pogRadius n k ≤ k / 2 := by
  have hA := one_le_barrierA n hk
  have hM := pogGrad_pos n hk
  have hL := lipConst_pos n hk
  -- `k M ≥ k A K ≥ 4`
  have hKk : k * barrierK k = 4 := by unfold barrierK; field_simp
  have hkM : 4 ≤ k * pogGrad n k := by
    have : k * pogSlope n k = barrierA n k * (k * barrierK k) := by unfold pogSlope; ring
    have h2 : 4 ≤ k * pogSlope n k := by rw [this, hKk]; nlinarith
    have : k * pogGrad n k = k * lipConst n k + k * pogSlope n k := by unfold pogGrad; ring
    nlinarith
  have hh : pogLevel k ≤ 1 := by
    have := barrierEps_le hk hk1
    have h8 : (k / 8) ^ 2 ≤ 1 := by
      have : k / 8 ≤ 1 := by linarith
      nlinarith
    have := barrierEps_pos hk
    unfold pogLevel; nlinarith
  unfold pogRadius
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem hessConst_le_hessBound (n : ℕ) {k : ℝ} (hk : 0 < k) : hessConst n k ≤ hessBound n k := by
  have hh := pogLevel_pos hk
  have hH := hessConst_pos n k
  have h1 : pogLevel k * hessConst n k ≤ pogConst n k := by
    unfold pogConst
    have h2 := le_max_right ((n : ℝ) + 2 * pogGrad n k ^ 2 + pogGrad n k)
      (pogLevel k * hessConst n k)
    have h3 : 1 ≤ Real.exp (pogGrad n k ^ 2 / 2) := Real.one_le_exp (by positivity)
    have h4 : 0 ≤ pogLevel k * hessConst n k := by positivity
    nlinarith
  unfold hessBound
  rw [le_div_iff₀ hh]
  nlinarith

theorem hessBound_pos (n : ℕ) {k : ℝ} (hk : 0 < k) : 0 < hessBound n k :=
  (hessConst_pos n k).trans_le (hessConst_le_hessBound n hk)

theorem ellipConst_pos (n : ℕ) {k : ℝ} (hk : 0 < k) : 0 < ellipConst n k := by
  have := hessBound_pos n hk; unfold ellipConst; positivity

/-! ### Calculus of `v` -/

theorem gradient_affine_inner (p : E) (a : ℝ) (x : E) :
    gradient (fun y : E => ⟪p, y⟫_ℝ + a) x = p := by
  have h1 := ((innerSL ℝ p).hasFDerivAt (x := x)).add_const a
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient_eq_fderiv_apply]
  exact congrArg (fun L => L w) h1.fderiv

theorem contDiff_affine_inner (p : E) (a : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun y : E => ⟪p, y⟫_ℝ + a) :=
  (contDiff_const.inner ℝ contDiff_id).add contDiff_const

theorem hessian_pogShift {k : ℝ} {e : E} {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) :
    hessian (pogShift n k e u) x = hessian u x := by
  have h := hessian_add_of_contDiffAt hu
    (contDiff_affine_inner (pogSlope n k • e) (-pogLevel k)).contDiffAt (x := x)
  have h0 := hessian_affine (pogSlope n k • e) (-pogLevel k) x
  have hf : pogShift n k e u = fun z => u z + (⟪pogSlope n k • e, z⟫_ℝ + -pogLevel k) := rfl
  rw [hf, h]
  rw [show (hessian (fun z : E => ⟪pogSlope n k • e, z⟫_ℝ + -pogLevel k) x) = 0 from h0, add_zero]

theorem gradient_pogShift {k : ℝ} {e : E} {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) :
    gradient (pogShift n k e u) x = gradient u x + pogSlope n k • e := by
  have hf : pogShift n k e u = fun z => u z + (⟪pogSlope n k • e, z⟫_ℝ + -pogLevel k) := rfl
  rw [hf, MongeAmpere.gradient_add_of_differentiableAt hu
    ((contDiff_affine_inner (pogSlope n k • e) (-pogLevel k) (m := 1)).differentiable
      (by norm_num) x), gradient_affine_inner]

theorem contDiffAt_pogShift {k : ℝ} {e : E} {u : E → ℝ} {x : E} {m : WithTop ℕ∞}
    (hu : ContDiffAt ℝ m u x) : ContDiffAt ℝ m (pogShift n k e u) x :=
  hu.add (contDiff_affine_inner (pogSlope n k • e) (-pogLevel k)).contDiffAt

/-- A symmetric `0 ≤ H ≤ c Id` has `‖H‖ ≤ c`. -/
theorem opNorm_le_of_inner_bounds {H : E →L[ℝ] E} (hH : ∀ v w, ⟪H v, w⟫_ℝ = ⟪v, H w⟫_ℝ)
    {c : ℝ} (hc : 0 ≤ c) (h0 : ∀ v, 0 ≤ ⟪H v, v⟫_ℝ) (h1 : ∀ v, ⟪H v, v⟫_ℝ ≤ c * ‖v‖ ^ 2) :
    ‖H‖ ≤ c :=
  opNorm_le_of_abs_inner_self_le hH hc fun v => by
    rw [abs_of_nonneg (h0 v)]; exact h1 v

/-- `⟪H v, v⟫ ≤ ‖H‖ |v|²`. -/
theorem inner_le_opNorm_mul (H : E →L[ℝ] E) (v : E) : ⟪H v, v⟫_ℝ ≤ ‖H‖ * ‖v‖ ^ 2 := by
  calc ⟪H v, v⟫_ℝ ≤ ‖H v‖ * ‖v‖ := real_inner_le_norm _ _
    _ ≤ ‖H‖ * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (H.le_opNorm v) (norm_nonneg _)
    _ = ‖H‖ * ‖v‖ ^ 2 := by ring

namespace HalfDomainSetting

variable {δ k : ℝ} {e : EuclideanSpace ℝ (Fin n)} {Ω V : Set (EuclideanSpace ℝ (Fin n))}
  {u : EuclideanSpace ℝ (Fin n) → ℝ}

theorem neZero (h : HalfDomainSetting δ k e Ω V u) : NeZero n := by
  refine ⟨fun hn => ?_⟩
  subst hn
  have := h.norm_e
  rw [EuclideanSpace.norm_eq] at this
  simp at this

/-- **`v ≥ ε |y|² - h` on `Ω̄`** (the Step 1 barrier at the face point `0`). -/
theorem pogShift_ge (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hy : y ∈ closure Ω) : barrierEps k * ‖y‖ ^ 2 - pogLevel k ≤ pogShift n k e u y := by
  have h0 : rhoDelta δ e (0 : E) = 0 := by simp [rhoDelta_def]
  have key := faceTangent_sub_le (n := n) h hδ2 h0 (by rw [norm_zero]; exact h.k_pos.le) hy
  have hT : faceTangent e 0 y = 0 := by simp [faceTangent_def, faceQuad_def]
  have hν : faceNormal δ e (0 : E) = e := by simp [faceNormal_def]
  rw [hT, hν, sub_zero] at key
  have hi : ⟪pogSlope n k • e, y⟫_ℝ = barrierA n k * barrierK k * ⟪y, e⟫_ℝ := by
    rw [real_inner_smul_left, real_inner_comm, pogSlope]
  rw [pogShift_def, hi]
  linarith

/-- **The section `{v ≤ 0}` lies in `B̄_{k/8}`.** -/
theorem norm_le_of_pogShift_nonpos (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    {y : E} (hy : y ∈ closure Ω) (hv : pogShift n k e u y ≤ 0) : ‖y‖ ≤ k / 8 := by
  have hk := h.k_pos
  have hε := barrierEps_pos hk
  have h1 := h.pogShift_ge hδ2 hy
  have h2 : barrierEps k * ‖y‖ ^ 2 ≤ barrierEps k * (k / 8) ^ 2 := by
    unfold pogLevel at h1; linarith
  have h3 : ‖y‖ ^ 2 ≤ (k / 8) ^ 2 := le_of_mul_le_mul_left h2 hε
  by_contra hc
  push Not at hc
  have : (k / 8) ^ 2 < ‖y‖ ^ 2 := by
    have h8 : 0 ≤ k / 8 := by positivity
    nlinarith
  linarith

/-- `|∇v| ≤ M` on `Ω̄ ∩ B̄_{k/2}`. -/
theorem norm_gradient_pogShift_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    {y : E} (hy : y ∈ closure Ω) (hyk : ‖y‖ ≤ k / 2) :
    ‖gradient (pogShift n k e u) y‖ ≤ pogGrad n k := by
  have hd : DifferentiableAt ℝ u y := (h.contDiffAt hy).differentiableAt (by norm_num)
  rw [gradient_pogShift hd]
  have hS := pogSlope_pos n h.k_pos
  calc ‖gradient u y + pogSlope n k • e‖ ≤ ‖gradient u y‖ + ‖pogSlope n k • e‖ := norm_add_le _ _
    _ ≤ lipConst n k + pogSlope n k := by
        gcongr
        · exact h.norm_gradient_le hδ2 hy hyk
        · rw [norm_smul, h.norm_e, mul_one, Real.norm_eq_abs, abs_of_pos hS]
    _ = pogGrad n k := rfl

/-- `‖D²u‖ ≤ C_{D²}` at face points of `B̄_{k/4}` (Step 2, as an operator norm bound). -/
theorem norm_hessian_le_hessConst (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {x₀ : E} (hx₀ : x₀ ∈ frontier Ω) (hx₀k : ‖x₀‖ ≤ k / 4) :
    ‖hessian u x₀‖ ≤ hessConst n k := by
  have hk := h.k_pos
  have hρ : rhoDelta δ e x₀ = 0 := h.rhoDelta_eq_zero_of_frontier hx₀ (by linarith)
  have hc : x₀ ∈ closure Ω := frontier_subset_closure hx₀
  exact opNorm_le_of_inner_bounds
    (hessian_inner_symm ((h.contDiffAt hc).of_le (by norm_num))) (hessConst_pos n k).le
    (h.inner_hessian_nonneg_of_mem_closure hc) (h.inner_hessian_le hδ2 hδs hρ hx₀k)

/-- **The Pogorelov maximum principle** ([S] Step 3): `‖D²u(x)‖ ≤ C₃` at `x ∈ Ω` with
`v(x) ≤ -h/2`. The function `W = (-v - h/4) ‖D²v‖ e^{|∇v|²/2}` attains its maximum over the
compact set `Ω̄ ∩ {v ≤ -h/4} ⊆ B̄_{k/8}` at `x₀`; at an interior point
`mul_norm_hessian_le_of_isLocalMax`
bounds it, at a face point Step 2 does, and at `v(x₀) = -h/4` it vanishes. -/
theorem norm_hessian_le_of_pogShift_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {x : E} (hx : x ∈ Ω)
    (hvx : pogShift n k e u x ≤ -(pogLevel k / 2)) : ‖hessian u x‖ ≤ hessBound n k := by
  have := h.neZero
  have hk := h.k_pos
  have hh := pogLevel_pos hk
  have hM := pogGrad_pos n hk
  set v := pogShift n k e u with hv
  set d := pogLevel k / 4 with hd
  have hvA : ∀ y ∈ closure Ω, ContDiffAt ℝ 4 v y := fun y hy => contDiffAt_pogShift
    (h.contDiffAt hy)
  have hHv : ∀ y ∈ closure Ω, hessian v y = hessian u y := fun y hy =>
    hessian_pogShift ((h.contDiffAt hy).of_le (by norm_num))
  have hvc : ContinuousOn v (closure Ω) := fun y hy => (hvA y hy).continuousAt.continuousWithinAt
  set K := closure Ω ∩ v ⁻¹' Iic (-d) with hK
  have hKcpt : IsCompact K :=
    h.isBounded.isCompact_closure.of_isClosed_subset
      (hvc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic) inter_subset_left
  have hxK : x ∈ K := ⟨subset_closure hx, by
    simp only [mem_preimage, mem_Iic]; linarith⟩
  set W : E → ℝ := fun y => (-v y - d) * ‖hessian v y‖ * Real.exp (‖gradient v y‖ ^ 2 / 2)
    with hW
  have hWc : ContinuousOn W K := by
    intro y hy
    have h2 : ContDiffAt ℝ 2 v y := (hvA y hy.1).of_le (by norm_num)
    have hHc : ContinuousAt (fun z => hessian v z) y :=
      (ContDiffAt.fderiv_right (MongeAmpere.contDiffAt_gradient h2) (m := 0)
        (by simp)).continuousAt
    have hGc : ContinuousAt (gradient v) y :=
      ContDiffAt.continuousAt (MongeAmpere.contDiffAt_gradient h2)
    exact (((h2.continuousAt.neg.sub continuousAt_const).mul hHc.norm).mul
      ((hGc.norm.pow 2).div_const 2).rexp).continuousWithinAt
  obtain ⟨x₀, hx₀K, hx₀max⟩ := hKcpt.exists_isMaxOn ⟨x, hxK⟩ hWc
  have hx₀c : x₀ ∈ closure Ω := hx₀K.1
  have hvx₀ : v x₀ ≤ -d := hx₀K.2
  have hx₀k : ‖x₀‖ ≤ k / 8 := h.norm_le_of_pogShift_nonpos hδ2 hx₀c (by linarith)
  have hgrad : ‖gradient v x₀‖ ≤ pogGrad n k :=
    h.norm_gradient_pogShift_le hδ2 hx₀c (by linarith)
  have hexp : Real.exp (‖gradient v x₀‖ ^ 2 / 2) ≤ Real.exp (pogGrad n k ^ 2 / 2) := by
    gcongr
  have hα : 0 ≤ -v x₀ - d := by linarith
  have hαh : -v x₀ - d ≤ pogLevel k := by
    have := h.pogShift_ge hδ2 hx₀c
    have : 0 ≤ barrierEps k * ‖x₀‖ ^ 2 := by have := barrierEps_pos hk; positivity
    linarith
  set P : ℝ := (n : ℝ) + 2 * pogGrad n k ^ 2 + pogGrad n k with hP
  have hP0 : 0 ≤ P := by positivity
  have hmaxP := le_max_left P (pogLevel k * hessConst n k)
  have hmaxH := le_max_right P (pogLevel k * hessConst n k)
  have hW0 : W x₀ ≤ pogConst n k := by
    have hpc : pogConst n k = max P (pogLevel k * hessConst n k) *
        Real.exp (pogGrad n k ^ 2 / 2) := rfl
    by_cases hx₀Ω : x₀ ∈ Ω
    · rcases hα.lt_or_eq with hpos | hzero
      · have hU : ContDiffOn ℝ 4 v Ω := fun y hy =>
          (hvA y (subset_closure hy)).contDiffWithinAt
        have hdet : ∀ y ∈ Ω, (hessian v y).det = 1 := fun y hy => by
          rw [hHv y (subset_closure hy)]; exact h.det_eq y hy
        have hpsd : ∀ y ∈ Ω, ∀ w, 0 ≤ ⟪hessian v y w, w⟫_ℝ := fun y hy w => by
          rw [hHv y (subset_closure hy)]
          exact h.inner_hessian_nonneg_of_mem_closure (subset_closure hy) w
        have hmem : Ω ∩ v ⁻¹' Iio (-d) ∈ 𝓝 x₀ := by
          have hopen : IsOpen (Ω ∩ v ⁻¹' Iio (-d)) :=
            hU.continuousOn.isOpen_inter_preimage h.isOpen isOpen_Iio
          exact hopen.mem_nhds ⟨hx₀Ω, by simp only [mem_preimage, mem_Iio]; linarith⟩
        have hmax : ∀ᶠ y in 𝓝 x₀, (-v y - d) * ‖hessian v y‖ *
            Real.exp (‖gradient v y‖ ^ 2 / 2) ≤
            (-v x₀ - d) * ‖hessian v x₀‖ * Real.exp (‖gradient v x₀‖ ^ 2 / 2) := by
          filter_upwards [hmem] with y hy
          exact hx₀max ⟨subset_closure hy.1, le_of_lt hy.2⟩
        have key := mul_norm_hessian_le_of_isLocalMax h.isOpen hU hdet hpsd hx₀Ω hM.le hgrad hpos hmax
        calc W x₀ = (-v x₀ - d) * ‖hessian v x₀‖ * Real.exp (‖gradient v x₀‖ ^ 2 / 2) := rfl
          _ ≤ P * Real.exp (pogGrad n k ^ 2 / 2) :=
            mul_le_mul key hexp (Real.exp_pos _).le hP0
          _ ≤ pogConst n k := by
            rw [hpc]; exact mul_le_mul_of_nonneg_right hmaxP (Real.exp_pos _).le
      · have : W x₀ = 0 := by
          change (-v x₀ - d) * _ * _ = 0; rw [← hzero]; ring
        rw [this]; exact pogConst_nonneg n hk
    · have hfr : x₀ ∈ frontier Ω := by
        rw [h.isOpen.frontier_eq]; exact ⟨hx₀c, hx₀Ω⟩
      have hH : ‖hessian v x₀‖ ≤ hessConst n k := by
        rw [hHv x₀ hx₀c]
        exact h.norm_hessian_le_hessConst hδ2 hδs hfr (by linarith)
      have h1 : (-v x₀ - d) * ‖hessian v x₀‖ ≤ pogLevel k * hessConst n k :=
        mul_le_mul hαh hH (norm_nonneg _) hh.le
      calc W x₀ = (-v x₀ - d) * ‖hessian v x₀‖ * Real.exp (‖gradient v x₀‖ ^ 2 / 2) := rfl
        _ ≤ (pogLevel k * hessConst n k) * Real.exp (pogGrad n k ^ 2 / 2) :=
          mul_le_mul h1 hexp (Real.exp_pos _).le (by have := hessConst_pos n k; positivity)
        _ ≤ pogConst n k := by
          rw [hpc]; exact mul_le_mul_of_nonneg_right hmaxH (Real.exp_pos _).le
  have hWx : pogLevel k / 4 * ‖hessian u x‖ ≤ W x := by
    have hx1 : pogLevel k / 4 ≤ -v x - d := by linarith
    have he : 1 ≤ Real.exp (‖gradient v x‖ ^ 2 / 2) := Real.one_le_exp (by positivity)
    rw [← hHv x (subset_closure hx)]
    have h0 : 0 ≤ pogLevel k / 4 * ‖hessian v x‖ := by positivity
    calc pogLevel k / 4 * ‖hessian v x‖ ≤ (-v x - d) * ‖hessian v x‖ :=
          mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)
      _ ≤ (-v x - d) * ‖hessian v x‖ * Real.exp (‖gradient v x‖ ^ 2 / 2) :=
          le_mul_of_one_le_right (by nlinarith [norm_nonneg (hessian v x)]) he
  have hxx₀ : W x ≤ W x₀ := hx₀max hxK
  unfold hessBound
  rw [le_div_iff₀ hh]
  nlinarith

/-- `u(0) = 0`. -/
theorem u_zero (h : HalfDomainSetting δ k e Ω V u) : u 0 = 0 := by
  have h0 : rhoDelta δ e (0 : E) = 0 := by simp [rhoDelta_def]
  have hfr := h.mem_frontier_of_rhoDelta_eq_zero (by rw [norm_zero]; exact h.k_pos) h0
  rw [h.face_of_lt hfr (by rw [norm_zero]; exact h.k_pos)]
  simp [faceQuad_def]

/-- `|u(y)| ≤ C_L |y|` on `Ω̄ ∩ B̄_{k/2}` (Step 1 and `u(0) = 0`). -/
theorem abs_le_lipConst_mul (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hy : y ∈ closure Ω) (hyk : ‖y‖ ≤ k / 2) : |u y| ≤ lipConst n k * ‖y‖ := by
  have hk := h.k_pos
  set s := closure Ω ∩ closedBall (0 : E) (k / 2) with hs
  have hsc : Convex ℝ s := h.convex.closure.inter (convex_closedBall 0 _)
  have h0c : (0 : E) ∈ closure Ω := by
    have h0 : rhoDelta δ e (0 : E) = 0 := by simp [rhoDelta_def]
    exact frontier_subset_closure
      (h.mem_frontier_of_rhoDelta_eq_zero (by rw [norm_zero]; exact hk) h0)
  have h0s : (0 : E) ∈ s := ⟨h0c, by rw [mem_closedBall, dist_self]; positivity⟩
  have hys : y ∈ s := ⟨hy, by rwa [mem_closedBall, dist_zero_right]⟩
  have hdiff : ∀ w ∈ s, DifferentiableAt ℝ u w := fun w hw =>
    (h.contDiffAt hw.1).differentiableAt (by norm_num)
  have hbd : ∀ w ∈ s, ‖fderiv ℝ u w‖ ≤ lipConst n k := fun w hw => by
    have := h.norm_gradient_le hδ2 hw.1 (by
      have := hw.2; rwa [mem_closedBall, dist_zero_right] at this)
    have he : ‖gradient u w‖ = ‖fderiv ℝ u w‖ :=
      (InnerProductSpace.toDual ℝ E).symm.norm_map _
    rwa [← he]
  have := hsc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hdiff hbd h0s hys
  rwa [h.u_zero, sub_zero, sub_zero, Real.norm_eq_abs] at this

/-- **Near the origin `v ≤ -h/2`**: for `y ∈ Ω̄`, `|y| ≤ r₃`. -/
theorem pogShift_le_of_norm_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) {y : E}
    (hy : y ∈ closure Ω) (hyr : ‖y‖ ≤ pogRadius n k) :
    pogShift n k e u y ≤ -(pogLevel k / 2) := by
  have hk := h.k_pos
  have hM := pogGrad_pos n hk
  have hS := pogSlope_pos n hk
  have hyk : ‖y‖ ≤ k / 2 := hyr.trans (pogRadius_le hk h.k_le_one)
  have h1 := (abs_le.1 (h.abs_le_lipConst_mul hδ2 hy hyk)).2
  have h2 : ⟪pogSlope n k • e, y⟫_ℝ ≤ pogSlope n k * ‖y‖ := by
    calc ⟪pogSlope n k • e, y⟫_ℝ ≤ ‖pogSlope n k • e‖ * ‖y‖ := real_inner_le_norm _ _
      _ = pogSlope n k * ‖y‖ := by
        rw [norm_smul, h.norm_e, mul_one, Real.norm_eq_abs, abs_of_pos hS]
  have h3 : pogGrad n k * ‖y‖ ≤ pogLevel k / 2 := by
    have : pogGrad n k * pogRadius n k = pogLevel k / 2 := by
      unfold pogRadius; field_simp
    calc pogGrad n k * ‖y‖ ≤ pogGrad n k * pogRadius n k :=
          mul_le_mul_of_nonneg_left hyr hM.le
      _ = _ := this
  rw [pogShift_def]
  have : pogGrad n k = lipConst n k + pogSlope n k := rfl
  nlinarith

/-- **[S] Prop. 6.1, Step 3**: `‖D²u(x)‖ ≤ C₃(n, k)` for `x ∈ Ω̄` with `|x| ≤ r₃(n, k)`,
for `0 ≤ δ ≤ min(1/2, δ₁(n, k))`. -/
theorem norm_hessian_le (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {x : E} (hx : x ∈ closure Ω) (hxr : ‖x‖ ≤ pogRadius n k) :
    ‖hessian u x‖ ≤ hessBound n k := by
  have hk := h.k_pos
  have hv := h.pogShift_le_of_norm_le hδ2 hx hxr
  by_cases hxΩ : x ∈ Ω
  · exact h.norm_hessian_le_of_pogShift_le hδ2 hδs hxΩ hv
  · have hfr : x ∈ frontier Ω := by rw [h.isOpen.frontier_eq]; exact ⟨hx, hxΩ⟩
    have hx8 : ‖x‖ ≤ k / 8 :=
      h.norm_le_of_pogShift_nonpos hδ2 hx (by have := pogLevel_pos hk; linarith)
    exact (h.norm_hessian_le_hessConst hδ2 hδs hfr (by linarith)).trans
      (hessConst_le_hessBound n hk)

/-- Step 3, upper bound as a quadratic form: `D²u(x)[w, w] ≤ C₃ |w|²`. -/
theorem inner_hessian_le_hessBound (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {x : E} (hx : x ∈ closure Ω) (hxr : ‖x‖ ≤ pogRadius n k)
    (w : E) : ⟪hessian u x w, w⟫_ℝ ≤ hessBound n k * ‖w‖ ^ 2 :=
  (inner_le_opNorm_mul _ w).trans
    (mul_le_mul_of_nonneg_right (h.norm_hessian_le hδ2 hδs hx hxr) (by positivity))

/-- **Uniform ellipticity** ([S] Step 4, first sentence): `D²u(x) ≥ λ(n, k) Id` for `x ∈ Ω̄`
with `|x| ≤ r₃`, from Step 3 and `det D²u = 1`. -/
theorem inner_hessian_ge (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2)
    (hδs : δ ≤ deltaSmall n k) {x : E} (hx : x ∈ closure Ω) (hxr : ‖x‖ ≤ pogRadius n k)
    (w : E) : ellipConst n k * ‖w‖ ^ 2 ≤ ⟪hessian u x w, w⟫_ℝ := by
  have := h.neZero
  have hk := h.k_pos
  have hc : ContDiffAt ℝ 2 u x := (h.contDiffAt hx).of_le (by norm_num)
  have key := inner_ge_of_det_ge (hessian_inner_symm hc)
    (h.inner_hessian_nonneg_of_mem_closure hx) (hessBound_pos n hk)
    (h.inner_hessian_le_hessBound hδ2 hδs hx hxr)
    (h.det_hessian_eq_one_of_mem_closure hx).ge w
  rwa [ellipConst]

end HalfDomainSetting

end MongeAmpere.HalfDomainPogorelov

end
