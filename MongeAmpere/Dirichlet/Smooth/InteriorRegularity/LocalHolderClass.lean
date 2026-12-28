/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.HolderBound
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Order.Filter.Finite
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Local Hölder classes `C^{k,α}_loc(U)`

Bookkeeping for the interior regularity bootstrap of the proof of (F7).
`HolLoc U α k f` says `f ∈ C^{k,α}_loc(U)`, defined recursively through directional
derivatives: `C^{0,α}_loc` means a Hölder bound on every small ball around each point of `U`,
and `f ∈ C^{k+1,α}_loc` means `f` is differentiable on `U` and `x ↦ Df(x) v ∈ C^{k,α}_loc` for
every `v`.

## Main results

* `HolLoc.congr`, `HolLoc.mono`, `HolLoc.add`, `.sub`, `.mul`, `.const`, `.sum`, `.prod`.
* `HolLoc.of_contDiffOn`: `C^{k+1}(U) ⊆ C^{k,α}_loc(U)`.
* `HolLoc.contDiffOn`: `C^{k,α}_loc(U) ⊆ C^k(U)`.
* `HolLoc.fderiv_fderiv`: second partial derivatives of a `C^{k+2,α}_loc` function.
* `holLoc_two_of_local`, `HolLoc.eventually_hasC2AlphaBound`: `C^{2,α}_loc` versus local
  `HasC2AlphaBound`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- `f ∈ C^{k,α}_loc(U)`, recursively through directional derivatives. -/
def HolLoc (U : Set (E n)) (α : ℝ) : ℕ → ((E n) → ℝ) → Prop
  | 0, f => ∀ x ∈ U, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ K, CAlphaBound (ball x ρ) f α K
  | k + 1, f => (∀ x ∈ U, DifferentiableAt ℝ f x) ∧
      ∀ v : E n, HolLoc U α k (fun x => fderiv ℝ f x v)

theorem holLoc_zero_iff {U : Set (E n)} {α : ℝ} {f : (E n) → ℝ} :
    HolLoc U α 0 f ↔ ∀ x ∈ U, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ K, CAlphaBound (ball x ρ) f α K :=
  Iff.rfl

theorem holLoc_succ_iff {U : Set (E n)} {α : ℝ} {k : ℕ} {f : (E n) → ℝ} :
    HolLoc U α (k + 1) f ↔ (∀ x ∈ U, DifferentiableAt ℝ f x) ∧
      ∀ v : E n, HolLoc U α k (fun x => fderiv ℝ f x v) :=
  Iff.rfl

/-! ### Small balls -/

/-- A property holding near `x` holds on all small balls around `x`. -/
theorem eventually_ball_of_eventually {x : E n} {P : (E n) → Prop} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ y ∈ ball x ρ, P y := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ y hy
  exact hball y (ball_subset_ball hρ.2.le hy)

theorem eventually_ball_subset_of_isOpen {U : Set (E n)} (hU : IsOpen U) {x : E n} (hx : x ∈ U) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ball x ρ ⊆ U :=
  (eventually_ball_of_eventually (hU.mem_nhds hx)).mono fun _ h y hy => h y hy

theorem eventually_pos : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ := self_mem_nhdsWithin

/-- A linear form through its values on the standard basis. -/
theorem clm_apply_eq_sum_reg (L : (E n) →L[ℝ] ℝ) (z : E n) :
    L z = ∑ i, z i * L (EuclideanSpace.single i 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z]
  simp [map_sum]

theorem norm_clm_le_sum {L : (E n) →L[ℝ] ℝ} {K : Fin n → ℝ}
    (hK : ∀ i, |L (EuclideanSpace.single i 1)| ≤ K i) : ‖L‖ ≤ ∑ i, K i := by
  have hK0 : ∀ i, 0 ≤ K i := fun i => (abs_nonneg _).trans (hK i)
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => hK0 i) fun z => ?_
  rw [clm_apply_eq_sum_reg, Real.norm_eq_abs, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm]
  have hz : |z i| ≤ ‖z‖ := by
    have := PiLp.norm_apply_le z i
    simpa [Real.norm_eq_abs] using this
  exact mul_le_mul (hK i) hz (abs_nonneg _) (hK0 i)

theorem norm_bilin_le_sum {B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ} {K : Fin n → Fin n → ℝ}
    (hK : ∀ i j, |B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ K i j) :
    ‖B‖ ≤ ∑ i, ∑ j, K i j := by
  have hK0 : ∀ i j, 0 ≤ K i j := fun i j => (abs_nonneg _).trans (hK i j)
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hK0 i j) fun z => ?_
  have h1 : ∀ i, ‖B (EuclideanSpace.single i 1)‖ ≤ ∑ j, K i j := fun i => norm_clm_le_sum (hK i)
  have h2 : ‖B z‖ ≤ ∑ i, |z i| * ∑ j, K i j := by
    have hz : B z = ∑ i, z i • B (EuclideanSpace.single i 1) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr z]
      simp [map_sum]
    rw [hz]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h1 i) (abs_nonneg _)
  refine h2.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun j _ => hK0 i j)
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z i

/-- A Hölder bound on a ball from a derivative bound. -/
theorem exists_cAlphaBound_of_fderiv_le {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : (E n) → ℝ}
    {x : E n} {ρ L : ℝ} (hL : 0 ≤ L) (hd : ∀ y ∈ ball x ρ, DifferentiableAt ℝ f y)
    (hb : ∀ y ∈ ball x ρ, ‖fderiv ℝ f y‖ ≤ L) : ∃ K, CAlphaBound (ball x ρ) f α K := by
  have hLip : ∀ y ∈ ball x ρ, ∀ z ∈ ball x ρ, |f y - f z| ≤ L * dist y z := fun y hy z hz => by
    have := (convex_ball x ρ).norm_image_sub_le_of_norm_fderiv_le hd hb hz hy
    rwa [Real.norm_eq_abs, ← dist_eq_norm] at this
  refine ⟨_, CAlphaBound.of_lipschitz (M := |f x| + L * ρ) (D := 2 * ρ) hα₀ hα₁ hL
    (fun y hy => ?_) hLip (fun y hy z hz => ?_)⟩
  · have h1 := hLip y hy x (mem_ball_self (pos_of_mem_ball hy))
    have h2 : dist y x ≤ ρ := (mem_ball.1 hy).le
    have : |f y| ≤ |f x| + |f y - f x| := by
      have := abs_add_le (f x) (f y - f x); simpa using this
    nlinarith
  · have := dist_triangle y x z
    rw [mem_ball] at hy hz
    rw [dist_comm] at hz
    linarith

/-! ### Basic closure properties -/

variable {U : Set (E n)} {α : ℝ}

theorem HolLoc.congr (hU : IsOpen U) {k : ℕ} {f g : (E n) → ℝ} (hf : HolLoc U α k f)
    (hfg : EqOn f g U) : HolLoc U α k g := by
  induction k generalizing f g with
  | zero =>
    intro x hx
    filter_upwards [hf x hx, eventually_ball_subset_of_isOpen hU hx] with ρ ⟨K, hK⟩ hsub
    exact ⟨K, fun y hy z hz => by rw [← hfg (hsub hy), ← hfg (hsub hz)]; exact hK y hy z hz⟩
  | succ k ih =>
    have hev : ∀ x ∈ U, f =ᶠ[𝓝 x] g := fun x hx =>
      Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hfg
    refine ⟨fun x hx => (hf.1 x hx).congr_of_eventuallyEq (hev x hx).symm, fun v => ?_⟩
    exact ih (hf.2 v) fun x hx => by simp only [(hev x hx).fderiv_eq]

theorem HolLoc.congr' {k : ℕ} {f g : (E n) → ℝ} (hf : HolLoc U α k f) (hfg : ∀ x, f x = g x) :
    HolLoc U α k g := by
  rwa [show g = f from funext fun x => (hfg x).symm]

theorem HolLoc.zero_of_one (hU : IsOpen U) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : (E n) → ℝ}
    (hf : HolLoc U α 1 f) : HolLoc U α 0 f := by
  intro x hx
  have hall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i : Fin n, ∃ K, CAlphaBound (ball x ρ)
      (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) α K :=
    eventually_all.2 fun i => hf.2 _ x hx
  filter_upwards [hall, eventually_ball_subset_of_isOpen hU hx, eventually_pos] with ρ hK hsub hρ
  choose K hK using hK
  have hxb : x ∈ ball x ρ := mem_ball_self hρ
  refine exists_cAlphaBound_of_fderiv_le hα₀ hα₁
    (Finset.sum_nonneg fun i _ => (hK i).nonneg hxb) (fun y hy => hf.1 y (hsub hy))
    fun y hy => norm_clm_le_sum fun i => (hK i).abs_le hy

theorem HolLoc.mono_succ (hU : IsOpen U) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ} {f : (E n) → ℝ}
    (hf : HolLoc U α (k + 1) f) : HolLoc U α k f := by
  induction k generalizing f with
  | zero => exact hf.zero_of_one hU hα₀ hα₁
  | succ k ih => exact ⟨hf.1, fun v => ih (hf.2 v)⟩

theorem HolLoc.mono (hU : IsOpen U) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k m : ℕ} (hmk : m ≤ k)
    {f : (E n) → ℝ} (hf : HolLoc U α k f) : HolLoc U α m f := by
  induction k, hmk using Nat.le_induction with
  | base => exact hf
  | succ k _ ih => exact ih (hf.mono_succ hU hα₀ hα₁)

theorem HolLoc.const {k : ℕ} (c : ℝ) : HolLoc U α k (fun _ => c) := by
  induction k generalizing c with
  | zero => exact fun x _ => Eventually.of_forall fun ρ => ⟨|c|, CAlphaBound.const le_rfl⟩
  | succ k ih =>
    refine ⟨fun x _ => differentiableAt_const c, fun v => ?_⟩
    exact (ih 0).congr' fun x => by simp

theorem HolLoc.add (hU : IsOpen U) {k : ℕ} {f g : (E n) → ℝ} (hf : HolLoc U α k f)
    (hg : HolLoc U α k g) : HolLoc U α k (fun x => f x + g x) := by
  induction k generalizing f g with
  | zero =>
    intro x hx
    filter_upwards [hf x hx, hg x hx] with ρ ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    exact ⟨_, h₁.add h₂⟩
  | succ k ih =>
    refine ⟨fun x hx => (hf.1 x hx).add (hg.1 x hx), fun v => ?_⟩
    refine (ih (hf.2 v) (hg.2 v)).congr hU fun x hx => ?_
    rw [show (fun x => f x + g x) = f + g from rfl,
      ((hf.1 x hx).hasFDerivAt.add (hg.1 x hx).hasFDerivAt).fderiv]
    rfl

theorem HolLoc.mul (hU : IsOpen U) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ} {f g : (E n) → ℝ}
    (hf : HolLoc U α k f) (hg : HolLoc U α k g) : HolLoc U α k (fun x => f x * g x) := by
  induction k generalizing f g with
  | zero =>
    intro x hx
    filter_upwards [hf x hx, hg x hx] with ρ ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
    exact ⟨_, h₁.mul h₂⟩
  | succ k ih =>
    refine ⟨fun x hx => (hf.1 x hx).mul (hg.1 x hx), fun v => ?_⟩
    have h := (ih (hf.mono_succ hU hα₀ hα₁) (hg.2 v)).add hU (ih (hf.2 v)
      (hg.mono_succ hU hα₀ hα₁))
    refine h.congr hU fun x hx => ?_
    rw [show (fun x => f x * g x) = f * g from rfl,
      ((hf.1 x hx).hasFDerivAt.mul (hg.1 x hx).hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring

theorem HolLoc.const_mul (hU : IsOpen U) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ} {f : (E n) → ℝ}
    (hf : HolLoc U α k f) (c : ℝ) : HolLoc U α k (fun x => c * f x) :=
  (HolLoc.const c).mul hU hα₀ hα₁ hf

theorem HolLoc.neg (hU : IsOpen U) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ} {f : (E n) → ℝ}
    (hf : HolLoc U α k f) : HolLoc U α k (fun x => -f x) :=
  (hf.const_mul hU hα₀ hα₁ (-1)).congr hU fun x _ => by simp

theorem HolLoc.sub (hU : IsOpen U) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ} {f g : (E n) → ℝ}
    (hf : HolLoc U α k f) (hg : HolLoc U α k g) : HolLoc U α k (fun x => f x - g x) :=
  (hf.add hU (hg.neg hU hα₀ hα₁)).congr hU fun x _ => by simp [sub_eq_add_neg]

theorem HolLoc.sum (hU : IsOpen U) {k : ℕ} {ι : Type*} (s : Finset ι) {f : ι → (E n) → ℝ}
    (hf : ∀ i ∈ s, HolLoc U α k (f i)) : HolLoc U α k (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HolLoc.const (U := U) (α := α) (k := k) 0
  | insert i s hi ih =>
    refine ((hf i (Finset.mem_insert_self i s)).add hU
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).congr hU fun x _ => ?_
    simp [Finset.sum_insert hi]

theorem HolLoc.prod (hU : IsOpen U) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ} {ι : Type*}
    (s : Finset ι) {f : ι → (E n) → ℝ} (hf : ∀ i ∈ s, HolLoc U α k (f i)) :
    HolLoc U α k (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HolLoc.const (U := U) (α := α) (k := k) 1
  | insert i s hi ih =>
    refine ((hf i (Finset.mem_insert_self i s)).mul hU hα₀ hα₁
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))).congr hU fun x _ => ?_
    simp [Finset.prod_insert hi]

/-! ### Comparison with `C^k` -/

theorem HolLoc.of_contDiffOn (hU : IsOpen U) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {k : ℕ}
    {f : (E n) → ℝ} (hf : ContDiffOn ℝ (k + 1) f U) : HolLoc U α k f := by
  induction k generalizing f with
  | zero =>
    intro x hx
    have hc : ContinuousAt (fderiv ℝ f) x :=
      (hf.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds hx)
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ U ∧ ‖fderiv ℝ f y‖ ≤ ‖fderiv ℝ f x‖ + 1 := by
      refine Filter.Eventually.and (hU.mem_nhds hx) ?_
      have := hc.norm.eventually (gt_mem_nhds (lt_add_one ‖fderiv ℝ f x‖))
      exact this.mono fun y hy => hy.le
    filter_upwards [eventually_ball_of_eventually hnear] with ρ hρ
    exact exists_cAlphaBound_of_fderiv_le hα₀ hα₁ (by positivity)
      (fun y hy => (hf.differentiableOn (by simp) y (hρ y hy).1).differentiableAt
        (hU.mem_nhds (hρ y hy).1)) fun y hy => (hρ y hy).2
  | succ k ih =>
    have hf' : ContDiffOn ℝ ((k + 1 : ℕ) + 1) f U := by exact_mod_cast hf
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU] at hf'
    refine ⟨fun x hx => (hf'.1 x hx).differentiableAt (hU.mem_nhds hx), fun v => ih ?_⟩
    exact_mod_cast contDiffOn_clm_apply.1 hf'.2.2 v

theorem HolLoc.of_contDiffOn_infty (hU : IsOpen U) (hα₀ : 0 < α) (hα₁ : α ≤ 1) {f : (E n) → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) : HolLoc U α k f :=
  HolLoc.of_contDiffOn hU hα₀ hα₁ (hf.of_le (by exact_mod_cast le_top))

theorem HolLoc.continuousOn (hα₀ : 0 < α) {f : (E n) → ℝ} (hf : HolLoc U α 0 f) :
    ContinuousOn f U := by
  intro x hx
  obtain ⟨ρ, ⟨K, hK⟩, hρ⟩ := ((hf x hx).and eventually_pos).exists
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun y => dist y x ^ α :=
    (continuous_id.dist continuous_const).rpow_const fun _ => Or.inr hα₀.le
  have ht : Tendsto (fun y => K * dist y x ^ α) (𝓝 x) (𝓝 (K * dist x x ^ α)) :=
    (hc.continuousAt.tendsto).const_mul K
  rw [dist_self, Real.zero_rpow hα₀.ne', mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _) ?_ ht
  filter_upwards [ball_mem_nhds x hρ] with y hy
  rw [Real.norm_eq_abs]
  exact (hK y hy x (mem_ball_self hρ)).2

theorem HolLoc.contDiffOn (hU : IsOpen U) (hα₀ : 0 < α) {k : ℕ} {f : (E n) → ℝ}
    (hf : HolLoc U α k f) : ContDiffOn ℝ k f U := by
  induction k generalizing f with
  | zero => exact contDiffOn_zero.2 (hf.continuousOn hα₀)
  | succ k ih =>
    have : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f U := by
      rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun x hx => (hf.1 x hx).differentiableWithinAt, by simp, ?_⟩
      exact contDiffOn_clm_apply.2 fun v => ih (hf.2 v)
    exact_mod_cast this

/-! ### Second derivatives -/

theorem HolLoc.fderiv_fderiv (hU : IsOpen U) (hα₀ : 0 < α) {k : ℕ} {f : (E n) → ℝ}
    (hf : HolLoc U α (k + 2) f) (v w : E n) :
    HolLoc U α k (fun x => fderiv ℝ (fderiv ℝ f) x v w) := by
  have h2 : ContDiffOn ℝ 2 f U := (hf.contDiffOn hU hα₀).of_le (by exact_mod_cast (by omega))
  refine (hf.2 w).2 v |>.congr hU fun x hx => ?_
  have hc : ContDiffAt ℝ 2 f x := h2.contDiffAt (hU.mem_nhds hx)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  dsimp only
  rw [this.fderiv]
  simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.flip_apply, zero_add]

/-! ### `C^{2,α}_loc` and local `HasC2AlphaBound` -/

theorem le_opNorm₂ (B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) (a b : E n) :
    |B a b| ≤ ‖B‖ * ‖a‖ * ‖b‖ := by
  rw [← Real.norm_eq_abs]; exact B.le_opNorm₂ a b

theorem holLoc_two_of_local {u : (E n) → ℝ}
    (hu : ∀ x ∈ U, ∃ r > 0, ∃ C, MongeAmpere.HasC2AlphaBound (ball x r) u α C) :
    HolLoc U α 2 u := by
  have hc2 : ∀ x ∈ U, ContDiffAt ℝ 2 u x := fun x hx => by
    obtain ⟨r, hr, C, hC⟩ := hu x hx
    exact hC.2.1.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  refine ⟨fun x hx => (hc2 x hx).differentiableAt (by norm_num), fun v => ⟨fun x hx => ?_,
    fun w x hx => ?_⟩⟩
  · exact ((hc2 x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      |>.clm_apply (differentiableAt_const v)
  · obtain ⟨r, hr, C, hC⟩ := hu x hx
    filter_upwards [Ioo_mem_nhdsGT hr] with ρ hρ
    have hD : ∀ y ∈ ball x ρ, fderiv ℝ (fun z => fderiv ℝ u z v) y w =
        fderiv ℝ (fderiv ℝ u) y w v := fun y hy => by
      have hy' : y ∈ ball x r := ball_subset_ball hρ.2.le hy
      have hcy : ContDiffAt ℝ 2 u y := hC.2.1.contDiffAt (isOpen_ball.mem_nhds hy')
      have hd : DifferentiableAt ℝ (fderiv ℝ u) y :=
        (hcy.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const v y)).fderiv]
      simp
    refine ⟨C * ‖w‖ * ‖v‖, fun y hy z hz => ?_⟩
    have hy' : y ∈ ball x r := ball_subset_ball hρ.2.le hy
    have hz' : z ∈ ball x r := ball_subset_ball hρ.2.le hz
    obtain ⟨-, -, h2, -⟩ := hC.2.2 y hy' z hz'
    obtain ⟨-, -, -, h3⟩ := hC.2.2 y hy' z hz'
    dsimp only
    rw [hD y hy, hD z hz]
    constructor
    · refine (le_opNorm₂ _ _ _).trans ?_
      gcongr
    · rw [← sub_apply, ← sub_apply]
      refine (le_opNorm₂ _ _ _).trans ?_
      calc ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖ * ‖w‖ * ‖v‖
          ≤ C * dist y z ^ α * ‖w‖ * ‖v‖ := by gcongr
        _ = C * ‖w‖ * ‖v‖ * dist y z ^ α := by ring

theorem HolLoc.eventually_hasC2AlphaBound (hU : IsOpen U) (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {u : (E n) → ℝ} (hu : HolLoc U α 2 u) {x : E n} (hx : x ∈ U) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ C, MongeAmpere.HasC2AlphaBound (ball x ρ) u α C := by
  set e : Fin n → E n := fun i => EuclideanSpace.single i 1
  have h0 := hu.mono hU hα₀ hα₁ (m := 0) (by norm_num) x hx
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ∃ K, CAlphaBound (ball x ρ)
      (fun y => fderiv ℝ u y (e i)) α K :=
    eventually_all.2 fun i => (hu.2 (e i)).zero_of_one hU hα₀ hα₁ x hx
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ij : Fin n × Fin n, ∃ K, CAlphaBound (ball x ρ)
      (fun y => fderiv ℝ (fderiv ℝ u) y (e ij.1) (e ij.2)) α K :=
    eventually_all.2 fun ij => hu.fderiv_fderiv (k := 0) hU hα₀ (e ij.1) (e ij.2) x hx
  have hc2 : ContDiffOn ℝ 2 u U := hu.contDiffOn hU hα₀
  filter_upwards [h0, h1, h2, eventually_ball_subset_of_isOpen hU hx, eventually_pos] with
    ρ ⟨K₀, hK₀⟩ hK₁ hK₂ hsub hρ
  choose K₁ hK₁ using hK₁
  choose K₂ hK₂ using hK₂
  have hxb : x ∈ ball x ρ := mem_ball_self hρ
  refine ⟨max (max K₀ (∑ i, K₁ i)) (∑ i, ∑ j, K₂ (i, j)), isOpen_ball, hc2.mono hsub,
    fun y hy z hz => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (hK₀.abs_le hy).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (norm_clm_le_sum fun i => (hK₁ i).abs_le hy).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact (norm_bilin_le_sum fun i j => (hK₂ (i, j)).abs_le hy).trans (le_max_right _ _)
  · have hb := norm_bilin_le_sum (B := fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z)
      (K := fun i j => K₂ (i, j) * dist y z ^ α) fun i j => by
        simpa using (hK₂ (i, j) y hy z hz).2
    refine hb.trans ?_
    simp_rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _)

end MongeAmpere

end
