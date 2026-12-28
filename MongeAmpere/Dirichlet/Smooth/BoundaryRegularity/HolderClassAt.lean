/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.InteriorRegularity.MongeAmpereBootstrap
public import MongeAmpere.Elliptic.LinearDirichlet.HalfBallVariableCoefficients
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Hölder classes up to a flat boundary at a point

Bookkeeping for the boundary regularity bootstrap of the proof of (F7).

## Outline of the boundary regularity theory (files `BdryReg*.lean`)

Everything is local at one point `x₀` of a flat boundary `{⟪x, e⟫ = 0}`, on half balls
`B_ρ(x₀)⁺ = ball x₀ ρ ∩ upperH e`.
* `HolAt e α k f x₀` (this file): `f ∈ C^{k,α}(B_ρ(x₀)⁺)` for all small `ρ`, recursively through
  directional derivatives (`k = 0`: a `CAlphaBound` on `B_ρ(x₀)⁺`; `k + 1`: `f` differentiable
  on `B_ρ(x₀)⁺` near `x₀` and `x ↦ Df(x) v ∈ C^{k,α}` for every `v`). Closed under
  `+, -, *, ∑, ∏, det, adjugate, ⁻¹` (bounded below), `C^{k+1}` near `x₀` gives `HolAt k`,
  `HolAt 2` ⇔ local `HasC2AlphaBound` on half balls (`HolAt.eventually_hasC2AlphaBound`,
  `holAt_two_of_hasC2AlphaBound`), `HolAt k` gives `C^k` on small half balls.
* `Dirichlet/Smooth/BoundaryRegularity/TangentialDifferenceQuotient.lean`,
  `Dirichlet/Smooth/BoundaryRegularity/LinearTangentialDerivative.lean` (S1): tangential difference
  quotients `dq u τ s` (`⟪τ, e⟫ = 0`) of a solution of `linOp a b u = h` with `u → 0` at the flat
  boundary satisfy R2's hypotheses uniformly in `s`; R2 rescaled
  (`exists_hasC2AlphaBound_halfBall_var_ball`) + compactness (`exists_limit_of_hasC2AlphaBound`)
  give `∂_τ u ∈ C^{2,α}(B_r(x₀)⁺)` and `∂_τ u → 0` at the flat boundary (`|dq| ≤ C ⟪y, e⟫`).
* `Dirichlet/Smooth/BoundaryRegularity/LinearDifferenceQuotient.lean`,
  `Dirichlet/Smooth/BoundaryRegularity/LinearBootstrap.lean` (S2, S3), with `e = stdE 0`:
  normal–normal derivative from the equation,
  `∂₀₀ u = (h - ∑_{(i,j) ≠ (0,0)} aᵢⱼ ∂ᵢⱼ u - ∑ bᵢ ∂ᵢ u) / a₀₀`, and the linear boundary bootstrap
  `a, b, h ∈ HolAt k`, `u ∈ HolAt 2`, `u → 0` ⇒ `u ∈ HolAt (k + 2)`.
* `Dirichlet/Smooth/BoundaryRegularity/FirstTangentialDerivative.lean` (S4,
  `tangential_deriv_holAt_two_of_det_eq`),
  `Dirichlet/Smooth/BoundaryRegularity/DifferentiatedLogDet.lean`,
  `Dirichlet/Smooth/BoundaryRegularity/MongeAmpereBootstrap.lean` (S5, `holAt_of_ma_bdry`): in a
  chart `X` (`w = v ∘ X`, `u = w - g ∘ X`), `Q = qOpBreg u G P = D²u - ∑ₖ ∂ₖu Gₖ + P` with smooth
  operator fields `Gₖ, P` (`⟪Gₖ ξ, η⟫ = ⟪DX⁻¹ D²X(ξ, η), eₖ⟫`, `P = D²φ - ∑ₖ ∂ₖφ Gₖ`),
  `det Q = F := det (DX)² f ∘ X`, `log F = L`. First step with `regCoeff (Q(y), Q(y + sτ))`; higher
  tangential derivatives from the differentiated equation (`sum_inverse_mul_fderiv_breg`) and S3;
  normal–normal entry from `det M = det M' + M_pp adj(M)_pp`. Result: `u ∈ HolAt m` at the boundary
  point for all `m`.
* `Dirichlet/Smooth/BoundaryRegularity/ChartEquation.lean`,
  `Dirichlet/Smooth/BoundaryRegularity/ChartHolder.lean` (charts `X = Ψ ∘ bdryG e ∘ R` of `∂U` with
  `R (stdE p) = e`, the chart identity `⟪Q ξ, η⟫ = D²v(X)(DX ξ, DX η)`, ellipticity of `Q` from
  convexity, `det D²v = f` and `‖D²v‖ ≤ K`, `HolAt 2` from `HasC2AlphaBound U v`, `u → 0` from
  `v = g` on `∂U`), and `Dirichlet/Smooth/BoundaryRegularity/IteratedDerivativeLimit.lean`,
  `Dirichlet/Smooth/BoundaryRegularity/SmoothExtension.lean` (`HolAt m` for all `m` ⇒ bounded
  derivatives on half balls ⇒ limits of `iteratedFDeriv` ⇒ `ContDiffOn ℝ m v (closure U)` locally,
  `contDiffOn_of_locally_contDiffOn` with interior regularity in `U`, then the extension of
  `Dirichlet/Smooth/Domain/SmoothExtension.lean`), proving
```
theorem exists_contDiffOn_extension_of_solution [NeZero n] {U : Set E}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {S : Set E} (hS : IsOpen S)
    (hUS : closure U ⊆ S) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (hfpos : ∀ x ∈ closure U, 0 < f x) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) {v : E → ℝ}
    {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hvc : ContinuousOn v (closure U))
    (hv : MongeAmpere.HasC2AlphaBound U v α K) (hconv : ConvexOn ℝ (closure U) v)
    (hdet : ∀ x ∈ U, (fderiv ℝ (gradient v) x).det = f x)
    (hbd : ∀ x ∈ frontier U, v x = g x) (m : ℕ) :
    ∃ (O : Set E) (W : E → ℝ), IsOpen O ∧ closure U ⊆ O ∧ ContDiffOn ℝ m W O ∧
      EqOn W v (closure U)
```
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- `f ∈ C^{k,α}` on the small half balls `ball x ρ ∩ upperH e`, recursively through
directional derivatives. -/
def HolAt (e : E n) (α : ℝ) : ℕ → ((E n) → ℝ) → (E n) → Prop
  | 0, f, x => ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ K, CAlphaBound (ball x ρ ∩ upperH e) f α K
  | k + 1, f, x => (∀ᶠ y in 𝓝[upperH e] x, DifferentiableAt ℝ f y) ∧
      ∀ v : E n, HolAt e α k (fun y => fderiv ℝ f y v) x

theorem holAt_zero_iff {e : E n} {α : ℝ} {f : (E n) → ℝ} {x : E n} :
    HolAt e α 0 f x ↔ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ K, CAlphaBound (ball x ρ ∩ upperH e) f α K :=
  Iff.rfl

theorem holAt_succ_iff {e : E n} {α : ℝ} {k : ℕ} {f : (E n) → ℝ} {x : E n} :
    HolAt e α (k + 1) f x ↔ (∀ᶠ y in 𝓝[upperH e] x, DifferentiableAt ℝ f y) ∧
      ∀ v : E n, HolAt e α k (fun y => fderiv ℝ f y v) x :=
  Iff.rfl

/-! ### Filters -/

theorem eventually_ball_inter_breg {x : E n} {s : Set (E n)} {P : (E n) → Prop}
    (h : ∀ᶠ y in 𝓝[s] x, P y) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ y ∈ ball x ρ ∩ s, P y := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ y hy
  exact hsub ⟨ball_subset_ball hρ.2.le hy.1, hy.2⟩

theorem eventually_nhds_of_nhdsWithin_breg {x : E n} {s : Set (E n)} (hs : IsOpen s)
    {P : (E n) → Prop} (h : ∀ᶠ y in 𝓝[s] x, P y) : ∀ᶠ y in 𝓝[s] x, ∀ᶠ z in 𝓝 y, P z := by
  have h2 := eventually_eventually_nhdsWithin.2 h
  filter_upwards [h2, self_mem_nhdsWithin] with y hy hys
  rwa [hs.nhdsWithin_eq hys] at hy

theorem nhdsWithin_of_ball_inter_breg {x : E n} {s : Set (E n)} {P : (E n) → Prop} {ρ : ℝ}
    (hρ : 0 < ρ) (h : ∀ y ∈ ball x ρ ∩ s, P y) : ∀ᶠ y in 𝓝[s] x, P y :=
  Filter.mem_of_superset (inter_mem_nhdsWithin s (ball_mem_nhds x hρ)) fun y hy => h y ⟨hy.2, hy.1⟩

theorem convex_upperH_breg (e : E n) : Convex ℝ (upperH e) := by
  have hlin : IsLinearMap ℝ (fun z : E n => inner ℝ z e) :=
    ⟨fun a b => inner_add_left a b e, fun c a => real_inner_smul_left a e c⟩
  exact convex_halfSpace_gt hlin 0

theorem isOpen_ball_inter_upperH_breg (x e : E n) (ρ : ℝ) : IsOpen (ball x ρ ∩ upperH e) :=
  isOpen_ball.inter (isOpen_upperH e)

theorem dist_le_of_mem_ball_breg {x y z : E n} {ρ : ℝ} (hy : y ∈ ball x ρ) (hz : z ∈ ball x ρ) :
    dist y z ≤ 2 * ρ := by
  have := dist_triangle y x z
  rw [mem_ball] at hy hz
  rw [dist_comm] at hz
  linarith

/-! ### Hölder bounds -/

/-- A Hölder bound on a bounded convex set from a derivative bound. -/
theorem exists_cAlphaBound_of_fderiv_le_breg {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {f : (E n) → ℝ} {S : Set (E n)} (hS : Convex ℝ S) {D L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ D) (hd : ∀ y ∈ S, DifferentiableAt ℝ f y)
    (hb : ∀ y ∈ S, ‖fderiv ℝ f y‖ ≤ L) : ∃ K, CAlphaBound S f α K := by
  rcases S.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
  · exact ⟨0, fun y hy => by rw [h0] at hy; exact absurd hy (notMem_empty y)⟩
  have hLip : ∀ y ∈ S, ∀ z ∈ S, |f y - f z| ≤ L * dist y z := fun y hy z hz => by
    have := hS.norm_image_sub_le_of_norm_fderiv_le hd hb hz hy
    rwa [Real.norm_eq_abs, ← dist_eq_norm] at this
  refine ⟨_, CAlphaBound.of_lipschitz (M := |f p| + L * D) hα₀ hα₁ hL (fun y hy => ?_) hLip hD⟩
  have h1 := hLip y hy p hp
  have h2 := hD y hy p hp
  have : |f y| ≤ |f p| + |f y - f p| := by
    have := abs_add_le (f p) (f y - f p); simpa using this
  nlinarith

theorem CAlphaBound.continuousOn_breg {α : ℝ} (hα₀ : 0 < α) {S : Set (E n)} {f : (E n) → ℝ}
    {K : ℝ} (hf : CAlphaBound S f α K) : ContinuousOn f S := by
  intro y hy
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun z => dist z y ^ α :=
    (continuous_id.dist continuous_const).rpow_const fun _ => Or.inr hα₀.le
  have ht : Tendsto (fun z => K * dist z y ^ α) (𝓝[S] y) (𝓝 (K * dist y y ^ α)) :=
    ((hc.continuousAt.tendsto).const_mul K).mono_left nhdsWithin_le_nhds
  rw [dist_self, Real.zero_rpow hα₀.ne', mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun z => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Real.norm_eq_abs]
  exact (hf z hz y hy).2

theorem CAlphaBound.inv_breg {α : ℝ} {S : Set (E n)} {f : (E n) → ℝ} {K c : ℝ} (hc : 0 < c)
    (hf : CAlphaBound S f α K) (hlow : ∀ y ∈ S, c ≤ f y) :
    CAlphaBound S (fun y => (f y)⁻¹) α (max c⁻¹ (K / c ^ 2)) := fun y hy z hz => by
  have hy0 : 0 < f y := hc.trans_le (hlow y hy)
  have hz0 : 0 < f z := hc.trans_le (hlow z hz)
  constructor
  · rw [abs_of_pos (inv_pos.2 hy0)]
    exact (inv_anti₀ hc (hlow y hy)).trans (le_max_left _ _)
  · have hK : 0 ≤ K := hf.nonneg hy
    have e1 : (f y)⁻¹ - (f z)⁻¹ = (f z - f y) / (f y * f z) := by field_simp
    rw [e1, abs_div, abs_of_pos (mul_pos hy0 hz0), div_le_iff₀ (mul_pos hy0 hz0)]
    have h1 : |f z - f y| ≤ K * dist y z ^ α := by
      rw [abs_sub_comm]; exact (hf y hy z hz).2
    have hcc : c ^ 2 ≤ f y * f z := by
      rw [sq]; exact mul_le_mul (hlow y hy) (hlow z hz) hc.le hy0.le
    have hd : 0 ≤ dist y z ^ α := Real.rpow_nonneg dist_nonneg _
    have h2 : K * dist y z ^ α = K / c ^ 2 * dist y z ^ α * c ^ 2 := by field_simp
    calc |f z - f y| ≤ K / c ^ 2 * dist y z ^ α * c ^ 2 := h2 ▸ h1
      _ ≤ max c⁻¹ (K / c ^ 2) * dist y z ^ α * (f y * f z) := by
        gcongr
        exact le_max_right _ _

/-! ### Basic closure properties -/

variable {e : E n} {α : ℝ} {x : E n}

theorem HolAt.congr {k : ℕ} {f g : (E n) → ℝ} (hf : HolAt e α k f x)
    (hfg : ∀ᶠ y in 𝓝[upperH e] x, f y = g y) : HolAt e α k g x := by
  induction k generalizing f g with
  | zero =>
    filter_upwards [show HolAt e α 0 f x from hf, eventually_ball_inter_breg hfg] with
      ρ ⟨K, hK⟩ heq
    exact ⟨K, fun y hy z hz => by rw [← heq y hy, ← heq z hz]; exact hK y hy z hz⟩
  | succ k ih =>
    have h2 := eventually_nhds_of_nhdsWithin_breg (isOpen_upperH e) hfg
    refine ⟨?_, fun v => ih (hf.2 v) ?_⟩
    · filter_upwards [hf.1, h2] with y hy hev
      exact hy.congr_of_eventuallyEq (EventuallyEq.symm hev)
    · filter_upwards [h2] with y hev
      exact congrArg (fun L : (E n) →L[ℝ] ℝ => L v) (EventuallyEq.fderiv_eq hev)

theorem HolAt.congr' {k : ℕ} {f g : (E n) → ℝ} (hf : HolAt e α k f x) (hfg : ∀ y, f y = g y) :
    HolAt e α k g x := by
  rwa [show g = f from funext fun y => (hfg y).symm]

theorem HolAt.zero_of_one (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : (E n) → ℝ}
    (hf : HolAt e α 1 f x) : HolAt e α 0 f x := by
  have hall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i : Fin n, ∃ K, CAlphaBound (ball x ρ ∩ upperH e)
      (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) α K :=
    eventually_all.2 fun i => hf.2 _
  filter_upwards [hall, eventually_ball_inter_breg hf.1] with ρ hK hd
  choose K hK using hK
  exact exists_cAlphaBound_of_fderiv_le_breg hα₀ hα₁
    ((convex_ball x ρ).inter (convex_upperH_breg e))
    (Finset.sum_nonneg fun i _ => abs_nonneg (K i))
    (fun y hy z hz => dist_le_of_mem_ball_breg hy.1 hz.1) hd
    fun y hy => norm_clm_le_sum fun i => ((hK i).abs_le hy).trans (le_abs_self _)

theorem HolAt.mono_succ (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ} {f : (E n) → ℝ}
    (hf : HolAt e α (k + 1) f x) : HolAt e α k f x := by
  induction k generalizing f with
  | zero => exact hf.zero_of_one hα₀ hα₁
  | succ k ih => exact ⟨hf.1, fun v => ih (hf.2 v)⟩

theorem HolAt.mono (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k m : ℕ} (hmk : m ≤ k) {f : (E n) → ℝ}
    (hf : HolAt e α k f x) : HolAt e α m f x := by
  induction k, hmk using Nat.le_induction with
  | base => exact hf
  | succ k _ ih => exact ih (hf.mono_succ hα₀ hα₁)

theorem HolAt.const {k : ℕ} (c : ℝ) : HolAt e α k (fun _ => c) x := by
  induction k generalizing c with
  | zero => exact Eventually.of_forall fun ρ => ⟨|c|, CAlphaBound.const le_rfl⟩
  | succ k ih =>
    refine ⟨Eventually.of_forall fun y => differentiableAt_const c, fun v => ?_⟩
    exact (ih 0).congr' fun y => by simp

theorem HolAt.add {k : ℕ} {f g : (E n) → ℝ} (hf : HolAt e α k f x) (hg : HolAt e α k g x) :
    HolAt e α k (fun y => f y + g y) x := by
  induction k generalizing f g with
  | zero =>
    filter_upwards [show HolAt e α 0 f x from hf, show HolAt e α 0 g x from hg] with
      ρ ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    exact ⟨_, h₁.add h₂⟩
  | succ k ih =>
    refine ⟨by filter_upwards [hf.1, hg.1] with y h1 h2; exact h1.add h2, fun v => ?_⟩
    refine (ih (hf.2 v) (hg.2 v)).congr ?_
    filter_upwards [hf.1, hg.1] with y h1 h2
    rw [show (fun x => f x + g x) = f + g from rfl, (h1.hasFDerivAt.add h2.hasFDerivAt).fderiv]
    rfl

theorem HolAt.mul (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ} {f g : (E n) → ℝ}
    (hf : HolAt e α k f x) (hg : HolAt e α k g x) : HolAt e α k (fun y => f y * g y) x := by
  induction k generalizing f g with
  | zero =>
    filter_upwards [show HolAt e α 0 f x from hf, show HolAt e α 0 g x from hg] with
      ρ ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    exact ⟨_, h₁.mul h₂⟩
  | succ k ih =>
    refine ⟨by filter_upwards [hf.1, hg.1] with y h1 h2; exact h1.mul h2, fun v => ?_⟩
    have h := (ih (hf.mono_succ hα₀ hα₁) (hg.2 v)).add (ih (hf.2 v) (hg.mono_succ hα₀ hα₁))
    refine h.congr ?_
    filter_upwards [hf.1, hg.1] with y h1 h2
    rw [show (fun x => f x * g x) = f * g from rfl,
      (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring

theorem HolAt.const_mul (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ} {f : (E n) → ℝ}
    (hf : HolAt e α k f x) (c : ℝ) : HolAt e α k (fun y => c * f y) x :=
  (HolAt.const c).mul hα₀ hα₁ hf

theorem HolAt.neg (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ} {f : (E n) → ℝ}
    (hf : HolAt e α k f x) : HolAt e α k (fun y => -f y) x :=
  (hf.const_mul hα₀ hα₁ (-1)).congr' fun y => by simp

theorem HolAt.sub (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ} {f g : (E n) → ℝ}
    (hf : HolAt e α k f x) (hg : HolAt e α k g x) : HolAt e α k (fun y => f y - g y) x :=
  (hf.add (hg.neg hα₀ hα₁)).congr' fun y => by simp [sub_eq_add_neg]

theorem HolAt.sum {k : ℕ} {ι : Type*} (s : Finset ι) {f : ι → (E n) → ℝ}
    (hf : ∀ i ∈ s, HolAt e α k (f i) x) : HolAt e α k (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HolAt.const (e := e) (α := α) (x := x) (k := k) 0
  | insert i s hi ih =>
    refine ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).congr' fun y => ?_
    simp [Finset.sum_insert hi]

theorem HolAt.prod (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ} {ι : Type*}
    (s : Finset ι) {f : ι → (E n) → ℝ} (hf : ∀ i ∈ s, HolAt e α k (f i) x) :
    HolAt e α k (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HolAt.const (e := e) (α := α) (x := x) (k := k) 1
  | insert i s hi ih =>
    refine ((hf i (Finset.mem_insert_self i s)).mul hα₀ hα₁
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).congr' fun y => ?_
    simp [Finset.prod_insert hi]

theorem HolAt.det (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ}
    {M : (E n) → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, HolAt e α k (fun y => M y i j) x) :
    HolAt e α k (fun y => (M y).det) x := by
  have h : ∀ σ : Equiv.Perm (Fin n), HolAt e α k
      (fun y => ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M y (σ i) i) x := fun σ =>
    (HolAt.prod hα₀ hα₁ _ fun i _ => hM (σ i) i).const_mul hα₀ hα₁ _
  refine (HolAt.sum Finset.univ fun σ _ => h σ).congr' fun y => ?_
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]

theorem HolAt.adjugate (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ}
    {M : (E n) → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, HolAt e α k (fun y => M y i j) x)
    (i j : Fin n) : HolAt e α k (fun y => (M y).adjugate i j) x := by
  classical
  have h := HolAt.det hα₀ hα₁ (M := fun y => (M y).updateRow j (Pi.single i 1))
    fun k' l => by
      by_cases hk : k' = j
      · subst hk
        exact (HolAt.const ((Pi.single i (1 : ℝ) : Fin n → ℝ) l)).congr' fun y => by simp
      · exact (hM k' l).congr' fun y => by simp [Matrix.updateRow_apply, hk]
  exact h.congr' fun y => (Matrix.adjugate_apply _ _ _).symm

/-- Inverse of a function bounded below by a positive constant. -/
theorem HolAt.inv (hα₀ : 0 < α) (hα₁ : α ≤ 1) {c : ℝ} (hc : 0 < c) {k : ℕ} :
    ∀ {f : (E n) → ℝ}, HolAt e α k f x → (∀ᶠ y in 𝓝[upperH e] x, c ≤ f y) →
      HolAt e α k (fun y => (f y)⁻¹) x := by
  induction k with
  | zero =>
    intro f hf hlow
    filter_upwards [show HolAt e α 0 f x from hf, eventually_ball_inter_breg hlow] with
      ρ ⟨K, hK⟩ hl
    exact ⟨_, hK.inv_breg hc hl⟩
  | succ k ih =>
    intro f hf hlow
    have hpos : ∀ᶠ y in 𝓝[upperH e] x, f y ≠ 0 := hlow.mono fun y hy => (hc.trans_le hy).ne'
    have hdi : ∀ᶠ y in 𝓝[upperH e] x, DifferentiableAt ℝ (fun y => (f y)⁻¹) y := by
      filter_upwards [hf.1, hpos] with y h1 h2
      exact ((hasDerivAt_inv h2).comp_hasFDerivAt y h1.hasFDerivAt).differentiableAt
    refine ⟨hdi, fun v => ?_⟩
    have hi := ih (hf.mono_succ hα₀ hα₁) hlow
    have h := ((hi.mul hα₀ hα₁ hi).mul hα₀ hα₁ (hf.2 v)).neg hα₀ hα₁
    refine h.congr ?_
    filter_upwards [hf.1, hpos] with y h1 h2
    have hd := (hasDerivAt_inv h2).comp_hasFDerivAt y h1.hasFDerivAt
    rw [show (fun y => (f y)⁻¹) = (fun t : ℝ => t⁻¹) ∘ f from rfl, hd.fderiv]
    simp only [smul_apply, smul_eq_mul]
    field_simp

/-! ### Comparison with `C^k` -/

theorem HolAt.of_contDiffOn (hα₀ : 0 < α) (hα₁ : α ≤ 1) {O : Set (E n)} (hO : IsOpen O)
    (hx : x ∈ O) {k : ℕ} {f : (E n) → ℝ} (hf : ContDiffOn ℝ (k + 1) f O) : HolAt e α k f x := by
  induction k generalizing f with
  | zero =>
    have hc : ContinuousAt (fderiv ℝ f) x :=
      (hf.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds hx)
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ O ∧ ‖fderiv ℝ f y‖ ≤ ‖fderiv ℝ f x‖ + 1 := by
      refine Filter.Eventually.and (hO.mem_nhds hx) ?_
      have := hc.norm.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ f x‖))
      exact this.mono fun y hy => hy.le
    filter_upwards [eventually_ball_of_eventually hnear] with ρ hρ
    obtain ⟨K, hK⟩ := exists_cAlphaBound_of_fderiv_le hα₀ hα₁ (by positivity)
      (fun y hy => (hf.differentiableOn (by simp) y (hρ y hy).1).differentiableAt
        (hO.mem_nhds (hρ y hy).1)) fun y hy => (hρ y hy).2
    exact ⟨K, hK.mono_set inter_subset_left⟩
  | succ k ih =>
    have hf' : ContDiffOn ℝ ((k + 1 : ℕ) + 1) f O := by exact_mod_cast hf
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hO] at hf'
    refine ⟨mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (hO.mem_nhds hx)
      fun y hy => (hf'.1 y hy).differentiableAt (hO.mem_nhds hy)), fun v => ih ?_⟩
    exact_mod_cast contDiffOn_clm_apply.1 hf'.2.2 v

/-- A directional derivative through the standard basis. -/
theorem fderiv_apply_eq_sum_breg (L : (E n) →L[ℝ] ℝ) (v : E n) :
    L v = ∑ i, v i * L (stdE i) := clm_apply_eq_sum_reg L v

theorem HolAt.of_basis (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ} {f : (E n) → ℝ}
    (hd : ∀ᶠ y in 𝓝[upperH e] x, DifferentiableAt ℝ f y)
    (hi : ∀ i, HolAt e α k (fun y => fderiv ℝ f y (stdE i)) x) : HolAt e α (k + 1) f x :=
  ⟨hd, fun v => (HolAt.sum Finset.univ fun i _ => (hi i).const_mul hα₀ hα₁ (v i)).congr'
    fun _ => (fderiv_apply_eq_sum_breg _ v).symm⟩

theorem HolAt.eventually_contDiffOn (hα₀ : 0 < α) {k : ℕ} {f : (E n) → ℝ}
    (hf : HolAt e α k f x) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ContDiffOn ℝ k f (ball x ρ ∩ upperH e) := by
  induction k generalizing f with
  | zero =>
    filter_upwards [show HolAt e α 0 f x from hf] with ρ ⟨K, hK⟩
    exact contDiffOn_zero.2 (hK.continuousOn_breg hα₀)
  | succ k ih =>
    have hall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i : Fin n,
        ContDiffOn ℝ k (fun y => fderiv ℝ f y (stdE i)) (ball x ρ ∩ upperH e) :=
      eventually_all.2 fun i => ih (hf.2 (stdE i))
    filter_upwards [hall, eventually_ball_inter_breg hf.1] with ρ hi hd
    have : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f (ball x ρ ∩ upperH e) := by
      rw [contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_ball_inter_upperH_breg x e ρ)]
      refine ⟨fun y hy => (hd y hy).differentiableWithinAt, by simp, ?_⟩
      refine contDiffOn_clm_apply.2 fun v => ?_
      have hs : ContDiffOn ℝ k (fun y => ∑ i, v i * fderiv ℝ f y (stdE i))
          (ball x ρ ∩ upperH e) :=
        ContDiffOn.sum fun i _ => contDiffOn_const.mul (hi i)
      exact hs.congr fun y _ => fderiv_apply_eq_sum_breg _ v
    exact_mod_cast this

theorem HolAt.eventually_contDiffAt (hα₀ : 0 < α) {k : ℕ} {f : (E n) → ℝ}
    (hf : HolAt e α k f x) : ∀ᶠ y in 𝓝[upperH e] x, ContDiffAt ℝ k f y := by
  obtain ⟨ρ, hρ, hρ0⟩ := ((hf.eventually_contDiffOn hα₀).and eventually_pos).exists
  exact nhdsWithin_of_ball_inter_breg hρ0 fun y hy =>
    hρ.contDiffAt ((isOpen_ball_inter_upperH_breg x e ρ).mem_nhds hy)

/-! ### Second derivatives -/

theorem fderiv_fderiv_apply_breg {f : (E n) → ℝ} {y : E n} (hc : ContDiffAt ℝ 2 f y)
    (v w : E n) : fderiv ℝ (fun z => fderiv ℝ f z w) y v = fderiv ℝ (fderiv ℝ f) y v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const w y)).fderiv]
  simp

theorem HolAt.fderiv_fderiv (hα₀ : 0 < α) {k : ℕ} {f : (E n) → ℝ}
    (hf : HolAt e α (k + 2) f x) (v w : E n) :
    HolAt e α k (fun y => fderiv ℝ (fderiv ℝ f) y v w) x := by
  refine ((hf.2 w).2 v).congr ?_
  filter_upwards [hf.eventually_contDiffAt hα₀] with y hy
  exact fderiv_fderiv_apply_breg (hy.of_le (by exact_mod_cast (by omega))) v w

/-! ### `C^{2,α}` on half balls -/

theorem HolAt.eventually_hasC2AlphaBound (hα₀ : 0 < α) (hα₁ : α ≤ 1) {u : (E n) → ℝ}
    (hu : HolAt e α 2 u x) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ C,
      MongeAmpere.HasC2AlphaBound (ball x ρ ∩ upperH e) u α C := by
  set b : Fin n → E n := fun i => EuclideanSpace.single i 1
  have h0 : HolAt e α 0 u x := hu.mono hα₀ hα₁ (by norm_num)
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ∃ K, CAlphaBound (ball x ρ ∩ upperH e)
      (fun y => fderiv ℝ u y (b i)) α K :=
    eventually_all.2 fun i => (hu.2 (b i)).zero_of_one hα₀ hα₁
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ij : Fin n × Fin n, ∃ K, CAlphaBound (ball x ρ ∩ upperH e)
      (fun y => fderiv ℝ (fderiv ℝ u) y (b ij.1) (b ij.2)) α K :=
    eventually_all.2 fun ij => hu.fderiv_fderiv (k := 0) hα₀ (b ij.1) (b ij.2)
  filter_upwards [show HolAt e α 0 u x from h0, h1, h2, hu.eventually_contDiffOn hα₀] with
    ρ ⟨K₀, hK₀⟩ hK₁ hK₂ hc2
  choose K₁ hK₁ using hK₁
  choose K₂ hK₂ using hK₂
  refine ⟨max (max K₀ (∑ i, |K₁ i|)) (∑ i, ∑ j, |K₂ (i, j)|),
    isOpen_ball_inter_upperH_breg x e ρ, by exact_mod_cast hc2, fun y hy z hz => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (hK₀.abs_le hy).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (norm_clm_le_sum fun i => ((hK₁ i).abs_le hy).trans (le_abs_self _)).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact (norm_bilin_le_sum fun i j => ((hK₂ (i, j)).abs_le hy).trans (le_abs_self _)).trans
      (le_max_right _ _)
  · have hb := norm_bilin_le_sum (B := fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z)
      (K := fun i j => |K₂ (i, j)| * dist y z ^ α) fun i j => by
        have := (hK₂ (i, j) y hy z hz).2
        simp only [sub_apply]
        exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg dist_nonneg _))
    refine hb.trans ?_
    simp_rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)

theorem holAt_two_of_hasC2AlphaBound {u : (E n) → ℝ} {r C : ℝ} (hr : 0 < r)
    (hC : MongeAmpere.HasC2AlphaBound (ball x r ∩ upperH e) u α C) : HolAt e α 2 u x := by
  have hc2 : ∀ y ∈ ball x r ∩ upperH e, ContDiffAt ℝ 2 u y := fun y hy =>
    hC.2.1.contDiffAt (hC.1.mem_nhds hy)
  refine ⟨nhdsWithin_of_ball_inter_breg hr fun y hy =>
      (hc2 y hy).differentiableAt (by norm_num), fun v => ⟨nhdsWithin_of_ball_inter_breg hr
      fun y hy => ?_, fun w => ?_⟩⟩
  · exact ((hc2 y hy).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      |>.clm_apply (differentiableAt_const v)
  · filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ
    have hsub : ball x ρ ∩ upperH e ⊆ ball x r ∩ upperH e :=
      inter_subset_inter_left _ (ball_subset_ball hρ.2.le)
    refine ⟨C * ‖w‖ * ‖v‖, fun y hy z hz => ?_⟩
    obtain ⟨-, -, h2, h3⟩ := hC.2.2 y (hsub hy) z (hsub hz)
    dsimp only
    rw [fderiv_fderiv_apply_breg (hc2 y (hsub hy)), fderiv_fderiv_apply_breg (hc2 z (hsub hz))]
    constructor
    · refine (le_opNorm₂ _ _ _).trans ?_
      gcongr
    · rw [← sub_apply, ← sub_apply]
      refine (le_opNorm₂ _ _ _).trans ?_
      calc ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖ * ‖w‖ * ‖v‖
          ≤ C * dist y z ^ α * ‖w‖ * ‖v‖ := by gcongr
        _ = C * ‖w‖ * ‖v‖ * dist y z ^ α := by ring

end MongeAmpere

end
