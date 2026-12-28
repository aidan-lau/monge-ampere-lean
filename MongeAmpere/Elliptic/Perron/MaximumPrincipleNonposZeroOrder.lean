/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Elliptic.LinearDirichlet.MaximumPrinciple
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Maximum principle with `c ≤ 0` (`existsUnique_dirichlet_of_elliptic#unique`)

Part of the proof of `existsUnique_dirichlet_of_elliptic`. The operator is
`L u = ∑ᵢⱼ aᵢⱼ ∂ᵢⱼ u + ∑ᵢ bᵢ ∂ᵢ u + c u` (`ellOp`), written exactly as in the public statement of
`existsUnique_dirichlet_of_elliptic`. The results reduce to the `MongeAmpere` library's maximum
principle for the operator without zeroth-order term (`le_of_linOp_ge`, [GT, Thm 3.1, 3.7]) on the
open set `{u > M}`, where `c u ≤ 0` because `c ≤ 0` and `u > M ≥ 0` ([GT, Cor 3.2]).

## Main results

* `ellOp`, `ellOp_eq_linOp`, `ellOp_sub`, `ellOp_neg`.
* `sum_mul_mul_of_dotProduct`: the ellipticity condition `λ ξ·ξ ≤ ξ·aξ` in the library's form.
* `le_of_ellOp_ge`: `L u ≥ -F` in `U ⊆ B̄_R(c₀)`, `u ≤ M` on `∂U`, `M ≥ 0` ⇒
  `u ≤ M + (F/θ) e^{2(|B|/θ+1)R}` on `Ū` ([GT, Thm 3.7]).
* `le_of_ellOp_nonneg`: weak maximum principle `sup_U u ≤ sup_{∂U} u⁺` ([GT, Cor 3.2]).
* `abs_le_of_abs_ellOp_le`: the `C⁰` bound.
* `le_of_ellOp_le`: comparison principle (the premise `PerronComparison`).
* `eqOn_of_ellOp_eq`: uniqueness for the Dirichlet problem ([GT, Thm 3.3]).
* `unique`: the uniqueness half of `existsUnique_dirichlet_of_elliptic`, in the form of the public
  statement.
-/

@[expose] public section

open Set Metric Matrix
open scoped NNReal ContDiff

namespace MongeAmpere.LinearDirichlet

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The operator `L u = ∑ᵢⱼ aᵢⱼ ∂ᵢⱼ u + ∑ᵢ bᵢ ∂ᵢ u + c u` of `existsUnique_linear_dirichlet`. -/
noncomputable def ellOp (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d)
    (c : (E d) → ℝ) (u : (E d) → ℝ) (x : E d) : ℝ :=
  ∑ i, ∑ j, a x i j * hessianMatrix u x i j +
    ∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) + c x * u x

theorem ellOp_eq_linOp (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d)
    (c : (E d) → ℝ) (u : (E d) → ℝ) (x : E d) :
    ellOp a b c u x = MongeAmpere.linOp a b u x + c x * u x := rfl

/-- `L` of a difference. -/
theorem ellOp_sub (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d) (c : (E d) → ℝ)
    {u v : (E d) → ℝ} {x : E d} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ellOp a b c (fun y => u y - v y) x = ellOp a b c u x - ellOp a b c v x := by
  rw [ellOp_eq_linOp, ellOp_eq_linOp, ellOp_eq_linOp,
    MongeAmpere.linOp_sub a b hu hv]
  ring

/-- `L` of a negation. -/
theorem ellOp_neg (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d) (c : (E d) → ℝ)
    {u : (E d) → ℝ} {x : E d} (hu : ContDiffAt ℝ 2 u x) :
    ellOp a b c (fun y => -u y) x = -ellOp a b c u x := by
  rw [ellOp_eq_linOp, ellOp_eq_linOp, MongeAmpere.linOp_neg a b hu]
  ring

/-- `ξ ⬝ᵥ (A *ᵥ ξ) = ∑ᵢⱼ Aᵢⱼ ξᵢ ξⱼ` for `ξ ∈ ℝ^d`. -/
theorem dotProduct_mulVec_ofLp (A : Matrix (Fin d) (Fin d) ℝ) (ξ : E d) :
    (WithLp.ofLp ξ) ⬝ᵥ (A *ᵥ WithLp.ofLp ξ) = ∑ i, ∑ j, A i j * ξ i * ξ j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `ξ ⬝ᵥ ξ = ‖ξ‖²` for `ξ ∈ ℝ^d`. -/
theorem dotProduct_self_ofLp (ξ : E d) : (WithLp.ofLp ξ) ⬝ᵥ (WithLp.ofLp ξ) = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq]
  exact Finset.sum_congr rfl fun i _ => (abs_mul_abs_self _).symm

/-- The ellipticity condition `λ ξ·ξ ≤ ξ·aξ` in the library's form `λ ‖ξ‖² ≤ ∑ᵢⱼ aᵢⱼ ξᵢ ξⱼ`. -/
theorem sum_mul_mul_of_dotProduct {A : Matrix (Fin d) (Fin d) ℝ} {lam : ℝ}
    (h : ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (A *ᵥ ξ)) (ξ : E d) :
    lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j := by
  have := h (WithLp.ofLp ξ)
  rwa [dotProduct_mulVec_ofLp, dotProduct_self_ofLp] at this

/-- The open set `{x ∈ U | M < u x}` and its frontier: `u ≤ M` there. -/
theorem frontier_superlevel_le {U : Set (E d)} (hUo : IsOpen U) {u : (E d) → ℝ} {M : ℝ}
    (huc : ContinuousOn u (closure U)) (hM : ∀ x ∈ frontier U, u x ≤ M) :
    IsOpen (U ∩ u ⁻¹' Ioi M) ∧ closure (U ∩ u ⁻¹' Ioi M) ⊆ closure U ∧
      ∀ x ∈ frontier (U ∩ u ⁻¹' Ioi M), u x ≤ M := by
  have hVo : IsOpen (U ∩ u ⁻¹' Ioi M) :=
    (huc.mono subset_closure).isOpen_inter_preimage hUo isOpen_Ioi
  have hcl : closure (U ∩ u ⁻¹' Ioi M) ⊆ closure U := closure_mono inter_subset_left
  refine ⟨hVo, hcl, fun x hx => ?_⟩
  rw [hVo.frontier_eq] at hx
  by_cases hxU : x ∈ U
  · by_contra hlt
    exact hx.2 ⟨hxU, lt_of_not_ge hlt⟩
  · exact hM x (by rw [hUo.frontier_eq]; exact ⟨hcl hx.1, hxU⟩)

/-- **`C⁰` bound for subsolutions with `c ≤ 0`** [GT, Thm 3.7]: if `L u ≥ -F` in
`U ⊆ B̄_R(c₀)`, `u ≤ M` on `∂U` and `M ≥ 0`, then `u ≤ M + (F/θ) e^{2(|B|/θ+1)R}` on `Ū`. -/
theorem le_of_ellOp_ge [NeZero d] {U : Set (E d)} (hUo : IsOpen U)
    {θ B M F R : ℝ} {c₀ : E d} (hθ : 0 < θ) (hF : 0 ≤ F) (hM0 : 0 ≤ M)
    (hUR : U ⊆ closedBall c₀ R)
    {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d} {c u : (E d) → ℝ}
    (hell : ∀ x ∈ U, ∀ ξ : E d, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (hc : ∀ x ∈ U, c x ≤ 0)
    (huc : ContinuousOn u (closure U)) (hu : ContDiffOn ℝ 2 u U)
    (hL : ∀ x ∈ U, -F ≤ ellOp a b c u x) (hM : ∀ x ∈ frontier U, u x ≤ M) :
    ∀ x ∈ closure U, u x ≤ M + F / θ * Real.exp (2 * (|B| / θ + 1) * R) := by
  obtain ⟨hVo, hcl, hfr⟩ := frontier_superlevel_le hUo huc hM
  have hVU : U ∩ u ⁻¹' Ioi M ⊆ U := inter_subset_left
  have hV := MongeAmpere.le_of_linOp_ge hVo hθ hF (hVU.trans hUR)
    (fun x hx => hell x (hVU hx)) (fun x hx => hb x (hVU hx)) (huc.mono hcl)
    (hu.mono hVU) (fun x hx => by
      have h1 := hL x hx.1
      rw [ellOp_eq_linOp] at h1
      have h2 : c x * u x ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (hc x hx.1) (hM0.trans (le_of_lt hx.2))
      linarith) hfr
  have hE : 0 ≤ F / θ * Real.exp (2 * (|B| / θ + 1) * R) :=
    mul_nonneg (div_nonneg hF hθ.le) (Real.exp_pos _).le
  intro x hx
  by_cases hux : u x ≤ M
  · linarith
  by_cases hxU : x ∈ U
  · exact hV x (subset_closure ⟨hxU, lt_of_not_ge hux⟩)
  · exact absurd (hM x (by rw [hUo.frontier_eq]; exact ⟨hx, hxU⟩)) hux

/-- **Weak maximum principle with `c ≤ 0`** [GT, Cor 3.2]: `L u ≥ 0` in a bounded open `U`,
`u ≤ M` on `∂U`, `M ≥ 0` ⇒ `u ≤ M` on `Ū`. -/
theorem le_of_ellOp_nonneg [NeZero d] {U : Set (E d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {θ B M : ℝ} (hθ : 0 < θ) (hM0 : 0 ≤ M)
    {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d} {c u : (E d) → ℝ}
    (hell : ∀ x ∈ U, ∀ ξ : E d, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (hc : ∀ x ∈ U, c x ≤ 0)
    (huc : ContinuousOn u (closure U)) (hu : ContDiffOn ℝ 2 u U)
    (hL : ∀ x ∈ U, 0 ≤ ellOp a b c u x) (hM : ∀ x ∈ frontier U, u x ≤ M) :
    ∀ x ∈ closure U, u x ≤ M := by
  obtain ⟨R, hR⟩ := hUb.subset_closedBall 0
  intro x hx
  have := le_of_ellOp_ge hUo hθ le_rfl hM0 hR hell hb hc huc hu
    (fun y hy => by rw [neg_zero]; exact hL y hy) hM x hx
  simpa using this

/-- **`C⁰` bound** with `c ≤ 0`: `|L u| ≤ F` in `U ⊆ B̄_R(c₀)`, `|u| ≤ M` on `∂U`, `M ≥ 0` ⇒
`|u| ≤ M + (F/θ) e^{2(|B|/θ+1)R}` on `Ū`. -/
theorem abs_le_of_abs_ellOp_le [NeZero d] {U : Set (E d)} (hUo : IsOpen U)
    {θ B M F R : ℝ} {c₀ : E d} (hθ : 0 < θ) (hF : 0 ≤ F) (hM0 : 0 ≤ M)
    (hUR : U ⊆ closedBall c₀ R)
    {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d} {c u : (E d) → ℝ}
    (hell : ∀ x ∈ U, ∀ ξ : E d, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (hc : ∀ x ∈ U, c x ≤ 0)
    (huc : ContinuousOn u (closure U)) (hu : ContDiffOn ℝ 2 u U)
    (hL : ∀ x ∈ U, |ellOp a b c u x| ≤ F) (hM : ∀ x ∈ frontier U, |u x| ≤ M) :
    ∀ x ∈ closure U, |u x| ≤ M + F / θ * Real.exp (2 * (|B| / θ + 1) * R) := by
  intro x hx
  have h1 := le_of_ellOp_ge hUo hθ hF hM0 hUR hell hb hc huc hu
    (fun y hy => (abs_le.1 (hL y hy)).1) (fun y hy => (abs_le.1 (hM y hy)).2) x hx
  have h2 := le_of_ellOp_ge (u := fun y => -u y) hUo hθ hF hM0 hUR hell hb hc huc.neg hu.neg
    (fun y hy => by
      rw [ellOp_neg a b c (hu.contDiffAt (hUo.mem_nhds hy))]
      have := (abs_le.1 (hL y hy)).2; linarith)
    (fun y hy => by have := (abs_le.1 (hM y hy)).1; linarith) x hx
  exact abs_le.2 ⟨by linarith, h1⟩

/-- **Uniqueness** for `L u = f` in `U`, `u = φ` on `∂U`, `c ≤ 0` [GT, Thm 3.3]. -/
theorem eqOn_of_ellOp_eq [NeZero d] {U : Set (E d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {θ B : ℝ} (hθ : 0 < θ)
    {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d} {c u v : (E d) → ℝ}
    (hell : ∀ x ∈ U, ∀ ξ : E d, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (hc : ∀ x ∈ U, c x ≤ 0)
    (huc : ContinuousOn u (closure U)) (hu : ContDiffOn ℝ 2 u U)
    (hvc : ContinuousOn v (closure U)) (hv : ContDiffOn ℝ 2 v U)
    (hL : ∀ x ∈ U, ellOp a b c u x = ellOp a b c v x) (hbd : ∀ x ∈ frontier U, u x = v x) :
    EqOn u v (closure U) := by
  intro x hx
  have key : ∀ u v : (E d) → ℝ, ContinuousOn u (closure U) → ContDiffOn ℝ 2 u U →
      ContinuousOn v (closure U) → ContDiffOn ℝ 2 v U →
      (∀ x ∈ U, ellOp a b c u x = ellOp a b c v x) → (∀ x ∈ frontier U, u x = v x) →
      u x - v x ≤ 0 := fun u v huc hu hvc hv hL hbd =>
    le_of_ellOp_nonneg (u := fun y => u y - v y) hUo hUb hθ le_rfl hell hb hc (huc.sub hvc)
      (hu.sub hv) (fun y hy => by
        rw [ellOp_sub a b c (hu.contDiffAt (hUo.mem_nhds hy)) (hv.contDiffAt (hUo.mem_nhds hy)),
          hL y hy, sub_self])
      (fun y hy => by simp only [hbd y hy, sub_self, le_refl]) x hx
  have h1 := key u v huc hu hvc hv hL hbd
  have h2 := key v u hvc hv huc hu (fun y hy => (hL y hy).symm) (fun y hy => (hbd y hy).symm)
  linarith

/-- **Comparison principle** with `c ≤ 0` [GT, Thm 3.3]: `L v ≤ L u` in a bounded open `U`,
`u ≤ v` on `∂U` ⇒ `u ≤ v` on `Ū`. -/
theorem le_of_ellOp_le [NeZero d] {U : Set (E d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {θ B : ℝ} (hθ : 0 < θ)
    {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d} {c u v : (E d) → ℝ}
    (hell : ∀ x ∈ U, ∀ ξ : E d, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ U, ∀ i, |b x i| ≤ B) (hc : ∀ x ∈ U, c x ≤ 0)
    (huc : ContinuousOn u (closure U)) (hu : ContDiffOn ℝ 2 u U)
    (hvc : ContinuousOn v (closure U)) (hv : ContDiffOn ℝ 2 v U)
    (hL : ∀ x ∈ U, ellOp a b c v x ≤ ellOp a b c u x) (hbd : ∀ x ∈ frontier U, u x ≤ v x) :
    ∀ x ∈ closure U, u x ≤ v x := by
  intro x hx
  have := le_of_ellOp_nonneg (u := fun y => u y - v y) hUo hUb hθ le_rfl hell hb hc
    (huc.sub hvc) (hu.sub hv) (fun y hy => by
      rw [ellOp_sub a b c (hu.contDiffAt (hUo.mem_nhds hy)) (hv.contDiffAt (hUo.mem_nhds hy))]
      linarith [hL y hy])
    (fun y hy => by linarith [hbd y hy]) x hx
  linarith

/-- **`existsUnique_linear_dirichlet#unique`**: the uniqueness half of
`existsUnique_linear_dirichlet`, under its hypotheses (only
ellipticity, boundedness of `b`, `c ≤ 0` and boundedness of `Ω` are used). -/
theorem unique {d : ℕ} (hd : 0 < d) (Ω : Set (E d)) (a : (E d) → Matrix (Fin d) (Fin d) ℝ)
    (b : (E d) → E d) (c f : (E d) → ℝ) (lam : ℝ)
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (hc : ∀ x ∈ Ω, c x ≤ 0) (hb : ∃ K : ℝ, ∀ x ∈ Ω, ∀ i, |b x i| ≤ K)
    {u w : (E d) → ℝ} (huc : ContinuousOn u (closure Ω)) (hu : ContDiffOn ℝ 2 u Ω)
    (hLu : ∀ x ∈ Ω, ellOp a b c u x = f x)
    (hwc : ContinuousOn w (closure Ω)) (hw : ContDiffOn ℝ 2 w Ω)
    (hLw : ∀ x ∈ Ω, ellOp a b c w x = f x) (hbd : ∀ x ∈ frontier Ω, w x = u x) :
    EqOn w u (closure Ω) := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨K, hK⟩ := hb
  exact eqOn_of_ellOp_eq hΩo hΩb hlam (fun x hx => sum_mul_mul_of_dotProduct (hell x hx)) hK hc
    hwc hw huc hu (fun x hx => by rw [hLu x hx, hLw x hx]) hbd

end MongeAmpere.LinearDirichlet

end
