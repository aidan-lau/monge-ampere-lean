/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.DetHessianGE
public import MongeAmpere.Statements.StrictConvexity.DetHessianLE
public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import MongeAmpere.Statements.InteriorC1Alpha.IsAlexandrovMeasure
public import MongeAmpere.Statements.InteriorC1Alpha.ExistsUniqueAlexandrovMeasure
public import MongeAmpere.AlexandrovMeasure.SubgradientImage
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.Compact

/-!
# Definitions for the `W^{2,p}` estimates, and Lemmas 2A and E

Section 0 (`w2p:sec:0`) and Section 1 (`w2p:sec:1`).

* `relSubdiff`, `relSubdiff_eq_of_isOpen`: the relative subdifferential `∂_O a(x)` and the
  identity `∂_O u = ∂u` on `O` (`w2p:notation#relative-subdifferential`). The subgradient image
  `∂u(E)` with respect to the convex domain `U` is the 1991 `subgradientImage U u E`; `∂_O a(O)` is
  `subgradientImage O a O` (`subgradientImage_self_eq_iUnion_relSubdiff`).
* `IsWeakMASolution`, `MAMeasureGE`, `MAMeasureLE`, `exists_alexandrovMeasure_w2p`: Definition 0.2
  (`w2p:def:alex`).
* `detHessianGEFun_const_iff`, `detHessianLEFun_const_iff`: the constant right-hand side clause of
  Definition 0.3 (`w2p:def:visc#constant-rhs`).
* `sectionOf`, `sectionHeight`, `sectionAt`, `sectionRadius`, `eq_of_mem_frontier_sectionOf`:
  Definition 0.4 (`w2p:def:section`).
* `mem_subgradientImage_ball_of_abs_sub_le`: Lemma 2A (`w2p:lem:2A`).
* `subgradientImage_self_subset_of_le`: Lemma E (`w2p:lem:E`).
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal


variable {n : ℕ}

/-! ### The relative subdifferential (`w2p:notation#relative-subdifferential`) -/

/-- The relative subdifferential `∂_O a(x)` (`w2p:notation#relative-subdifferential`): the slopes
`p` with `a y ≥ a x + p · (y - x)` for all `y ∈ O`. -/
def relSubdiff (O : Set (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {p | ∀ y ∈ O, a x + ⟪p, y - x⟫_ℝ ≤ a y}

/-- The subgradient image `∂_O a(O)` is the union of the relative subdifferentials over `O`
(`w2p:notation#relative-subdifferential`). -/
theorem subgradientImage_self_eq_iUnion_relSubdiff (O : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → ℝ) :
    subgradientImage O a O = ⋃ x ∈ O, relSubdiff O a x := by
  ext p
  simp only [subgradientImage, inter_self, mem_ofPred_eq, mem_iUnion, relSubdiff, exists_prop]

/-- The subgradient image `∂u(E)` with respect to `U` is the union of the subdifferentials
`∂u(x) = ∂_U u(x)` over `x ∈ E ∩ U` (`w2p:notation#relative-subdifferential`). -/
theorem subgradientImage_eq_iUnion_relSubdiff (U E : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    subgradientImage U u E = ⋃ x ∈ E ∩ U, relSubdiff U u x := by
  ext p
  simp only [subgradientImage, mem_ofPred_eq, mem_iUnion, relSubdiff, exists_prop]

/-- `w2p:notation#relative-subdifferential`: if `u` is convex on the convex domain `U` and `O ⊆ U`
is open, then `∂_O u = ∂u` on `O` (a local supporting affine function is global, (F1)). The
source states it for convex `O`; openness suffices. -/
theorem relSubdiff_eq_of_isOpen {U O : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ConvexOn ℝ U u) (hO : IsOpen O) (hOU : O ⊆ U)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ O) :
    relSubdiff O u x = relSubdiff U u x := by
  ext p
  exact ⟨fun hp => support_on_domain_of_support_on_open hu hO hOU hx hp,
    fun hp y hy => hp y (hOU hy)⟩

/-- `∂_O u(O) = ∂u(O)` for an open `O` inside the convex domain `U`
(`w2p:notation#relative-subdifferential`). -/
theorem subgradientImage_self_eq_of_isOpen {U O : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ConvexOn ℝ U u) (hO : IsOpen O) (hOU : O ⊆ U) :
    subgradientImage O u O = subgradientImage U u O :=
  subgradientImage_restrict hu hO hOU subset_rfl

/-! ### Definition 0.2 (`w2p:def:alex`) -/

/-- Definition 0.2 (`w2p:def:alex`): `u` is a weak (Alexandrov) solution of `det D²u = f` in `U`:
`MA_u(E) = |∂u(E)| = ∫_E f` for every Borel `E ⊆ U`. -/
def IsWeakMASolution (U : Set (EuclideanSpace ℝ (Fin n))) (u f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Prop :=
  ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E → E ⊆ U →
    volume (subgradientImage U u E) = ∫⁻ x in E, ENNReal.ofReal (f x)

/-- Definition 0.2 (`w2p:def:alex`): `MA_u ≥ lam` in `U`, i.e. `lam |E| ≤ MA_u(E)` for every Borel
`E ⊆ U`. -/
def MAMeasureGE (U : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (lam : ℝ) : Prop :=
  ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E → E ⊆ U →
    ENNReal.ofReal lam * volume E ≤ volume (subgradientImage U u E)

/-- Definition 0.2 (`w2p:def:alex`): `MA_u ≤ Lam` in `U`, i.e. `MA_u(E) ≤ Lam |E|` for every Borel
`E ⊆ U`. -/
def MAMeasureLE (U : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (Lam : ℝ) : Prop :=
  ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E → E ⊆ U →
    volume (subgradientImage U u E) ≤ ENNReal.ofReal Lam * volume E

/-- Definition 0.2 (`w2p:def:alex`), the measure clause: for `u` convex on a convex domain `U`,
`MA_u(E) = |∂u(E)|` is a Borel measure, finite on compact subsets of `U` (`srp:setup`, (F2)). -/
theorem exists_alexandrovMeasure_w2p [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U) (hUne : U.Nonempty)
    (hu : ConvexOn ℝ U u) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin n)),
      (∀ E, MeasurableSet E → μ E = volume (subgradientImage U u E)) ∧
        ∀ K ⊆ U, IsCompact K → μ K < ∞ := by
  obtain ⟨μ, ⟨hμ, hfin⟩, -⟩ := Proofs.existsUnique_alexandrovMeasure hU hUne hu
  exact ⟨μ, hμ, hfin⟩

/-! ### Constant right-hand sides (`w2p:def:visc#constant-rhs`) -/

/-- `w2p:def:visc#constant-rhs`: (S1) with `f ≡ lam` is literally (V1) of the 1990
`def:viscosity`. -/
theorem detHessianGEFun_const_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} :
    MongeAmpere.DetHessianGEFun U u (fun _ => lam) ↔ DetHessianGE U u lam :=
  Iff.rfl

/-- `w2p:def:visc#constant-rhs`: (S2) with `f ≡ Lam` is literally (V2) of the 1990
`def:viscosity`. -/
theorem detHessianLEFun_const_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {Lam : ℝ} :
    MongeAmpere.DetHessianLEFun U u (fun _ => Lam) ↔ DetHessianLE U u Lam :=
  Iff.rfl

/-! ### Definition 0.4 (`w2p:def:section`) -/

/-- Definition 0.4 (`w2p:def:section`): the set `S = {x ∈ Ω : u x < ℓ x}` cut by the affine
function `ℓ x = ⟪q, x⟫ + a`; it is a section when nonempty. -/
def sectionOf (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (a : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | u x < ⟪q, x⟫_ℝ + a}

/-- Definition 0.4 (`w2p:def:section`): the height `sup_S (ℓ - u)` of the section. -/
noncomputable def sectionHeight (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (q : EuclideanSpace ℝ (Fin n)) (a : ℝ) : ℝ :=
  sSup ((fun x => ⟪q, x⟫_ℝ + a - u x) '' sectionOf Ω u q a)

/-- Definition 0.4 (`w2p:def:section`): `S_h(x₀) = {x ∈ Ω : u x < ℓ_{x₀} x + h}` with
`ℓ_{x₀} x = u x₀ + ∇u(x₀) · (x - x₀)`. -/
def sectionAt (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (h : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ Ω | u x < u x₀ + ⟪gradient u x₀, x - x₀⟫_ℝ + h}

/-- Definition 0.4 (`w2p:def:section`): `R_h(x₀) = sup {|x - x₀| : x ∈ S_h(x₀)}`. -/
noncomputable def sectionRadius (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (h : ℝ) : ℝ :=
  sSup ((fun x => ‖x - x₀‖) '' sectionAt Ω u x₀ h)

/-- `S_h(x₀)` is the section cut by `ℓ_{x₀} + h` (`w2p:def:section`). -/
theorem sectionAt_eq_sectionOf (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (h : ℝ) :
    sectionAt Ω u x₀ h =
      sectionOf Ω u (gradient u x₀) (u x₀ - ⟪gradient u x₀, x₀⟫_ℝ + h) := by
  ext x
  simp only [sectionAt, sectionOf, mem_ofPred_eq, inner_sub_right]
  constructor <;> rintro ⟨hx, h'⟩ <;> exact ⟨hx, by linarith⟩

/-- A section of a convex function on an open convex set is open. -/
theorem isOpen_sectionOf {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u) (q : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    IsOpen (sectionOf Ω u q a) := by
  have hc : ContinuousOn (fun x => ⟪q, x⟫_ℝ + a - u x) Ω :=
    ((continuous_const.inner continuous_id).add continuous_const).continuousOn.sub
      (hu.continuousOn hΩ)
  have := hc.isOpen_inter_preimage hΩ (isOpen_Ioi (a := (0 : ℝ)))
  convert this using 1
  ext x
  simp only [sectionOf, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi, sub_pos]

/-- Definition 0.4 (`w2p:def:section`), the clause "if `S` is compactly contained then `u = ℓ` on
`∂S`" (left implicit in the source, proved here from the continuity of `u`). -/
theorem eq_of_mem_frontier_sectionOf {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    {q : EuclideanSpace ℝ (Fin n)} {a : ℝ} (hcl : closure (sectionOf Ω u q a) ⊆ Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier (sectionOf Ω u q a)) :
    u x = ⟪q, x⟫_ℝ + a := by
  have hopen := isOpen_sectionOf hΩ hu q a
  rw [hopen.frontier_eq] at hx
  obtain ⟨hxcl, hxS⟩ := hx
  have hxΩ : x ∈ Ω := hcl hxcl
  have hge : ⟪q, x⟫_ℝ + a ≤ u x := by
    by_contra h
    exact hxS ⟨hxΩ, not_le.1 h⟩
  refine le_antisymm ?_ hge
  by_contra h
  push Not at h
  have hcont : ContinuousAt (fun y => u y - (⟪q, y⟫_ℝ + a)) x :=
    ((hu.continuousOn hΩ).continuousAt (hΩ.mem_nhds hxΩ)).sub
      ((continuous_const.inner continuous_id).add continuous_const).continuousAt
  have hev : ∀ᶠ y in 𝓝 x, 0 < u y - (⟪q, y⟫_ℝ + a) :=
    hcont.eventually (lt_mem_nhds (by linarith))
  obtain ⟨y, hy, hyS⟩ := mem_closure_iff_nhds.1 hxcl _ hev
  exact absurd hyS.2 (not_lt.2 (by simp only [mem_ofPred_eq] at hy; linarith))

/-! ### Lemma 2A (`w2p:lem:2A`) -/

/-- **Lemma 2A** (`w2p:lem:2A`): let `Γ` be convex on the convex domain `Ω`,
`closedBall x₀ r ⊆ Ω` (`r > 0`), `g` continuous on the closed ball, `η ≥ 0` and `p` a slope. If
`|Γ - g| ≤ η` on the closed ball and `g x - g x₀ - p · (x - x₀) > 2η` on the sphere
`|x - x₀| = r`, then `p ∈ ∂Γ(B_r(x₀))`. -/
theorem mem_subgradientImage_ball_of_abs_sub_le {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {Γ g : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ p : EuclideanSpace ℝ (Fin n)} {r η : ℝ}
    (hΩ : IsOpen Ω) (hΓ : ConvexOn ℝ Ω Γ) (hr : 0 < r) (hball : closedBall x₀ r ⊆ Ω)
    (_hg : ContinuousOn g (closedBall x₀ r)) (_hη : 0 ≤ η)
    (hclose : ∀ x ∈ closedBall x₀ r, |Γ x - g x| ≤ η)
    (hsphere : ∀ x ∈ sphere x₀ r, 2 * η < g x - g x₀ - ⟪p, x - x₀⟫_ℝ) :
    p ∈ subgradientImage Ω Γ (ball x₀ r) := by
  set G : EuclideanSpace ℝ (Fin n) → ℝ := fun x => Γ x - ⟪p, x⟫_ℝ with hG
  have hGc : ContinuousOn G (closedBall x₀ r) :=
    ((hΓ.continuousOn hΩ).mono hball).sub (continuous_const.inner continuous_id).continuousOn
  obtain ⟨x₁, hx₁, hmin⟩ := (isCompact_closedBall x₀ r).exists_isMinOn
    ⟨x₀, mem_closedBall_self hr.le⟩ hGc
  have hx₀c : x₀ ∈ closedBall x₀ r := mem_closedBall_self hr.le
  -- the minimum is not on the sphere
  have hsph : ∀ x ∈ sphere x₀ r, G x₀ < G x := by
    intro x hx
    have h1 := hclose x (sphere_subset_closedBall hx)
    have h2 := hclose x₀ hx₀c
    have h3 := hsphere x hx
    rw [abs_le] at h1 h2
    simp only [hG, inner_sub_right] at h3 ⊢
    linarith
  have hx₁b : x₁ ∈ ball x₀ r := by
    rcases (mem_closedBall.1 hx₁).lt_or_eq with h | h
    · exact mem_ball.2 h
    · exact absurd (hmin hx₀c) (not_le.2 (hsph x₁ (mem_sphere.2 h)))
  refine ⟨x₁, ⟨hx₁b, hball (ball_subset_closedBall hx₁b)⟩, ?_⟩
  refine support_on_domain_of_support_on_open hΓ isOpen_ball
    (ball_subset_closedBall.trans hball) hx₁b fun z hz => ?_
  have := hmin (ball_subset_closedBall hz)
  simp only [hG, mem_ofPred_eq, inner_sub_right] at this ⊢
  linarith

/-! ### Lemma E (`w2p:lem:E`) -/

/-- **Lemma E** (`w2p:lem:E`): let `O` be open and bounded, `a, b` continuous on `closure O`,
`a ≤ b` in `O` and `a = b` on `∂O`. Then `∂_O b(O) ⊆ ∂_O a(O)`. -/
theorem subgradientImage_self_subset_of_le {O : Set (EuclideanSpace ℝ (Fin n))}
    {a b : EuclideanSpace ℝ (Fin n) → ℝ} (hO : IsOpen O) (hOb : Bornology.IsBounded O)
    (ha : ContinuousOn a (closure O)) (hb : ContinuousOn b (closure O))
    (hab : ∀ x ∈ O, a x ≤ b x) (hbd : ∀ x ∈ frontier O, a x = b x) :
    subgradientImage O b O ⊆ subgradientImage O a O := by
  rintro p ⟨x₀, ⟨hx₀, -⟩, hp⟩
  set ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => b x₀ + ⟪p, y - x₀⟫_ℝ with hℓ
  have hℓc : Continuous ℓ := continuous_const.add (continuous_const.inner (by fun_prop))
  -- `ℓ ≤ b` on the closure of `O`
  have hℓb : ∀ y ∈ closure O, ℓ y ≤ b y := by
    have hcl : IsClosed (closure O ∩ {y | ℓ y - b y ≤ 0}) :=
      (hℓc.continuousOn.sub hb).preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
    intro y hy
    have hsub : O ⊆ closure O ∩ {y | ℓ y - b y ≤ 0} := fun z hz =>
      ⟨subset_closure hz, by simp only [mem_ofPred_eq, hℓ]; linarith [hp z hz]⟩
    have := (closure_minimal hsub hcl) hy
    simp only [mem_inter_iff, mem_ofPred_eq] at this
    linarith [this.2]
  have hK : IsCompact (closure O) := hOb.isCompact_closure
  obtain ⟨x₁, hx₁, hmax⟩ := hK.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩ (hℓc.continuousOn.sub ha)
  set m := ℓ x₁ - a x₁ with hm
  have hm0 : ℓ x₀ - a x₀ ≤ m := hmax (subset_closure hx₀)
  have hℓx₀ : ℓ x₀ = b x₀ := by simp [hℓ]
  -- choose the contact point
  obtain ⟨x₂, hx₂, hx₂m⟩ : ∃ x₂ ∈ O, ℓ x₂ - a x₂ = m := by
    by_cases heq : ℓ x₀ - a x₀ = m
    · exact ⟨x₀, hx₀, heq⟩
    · refine ⟨x₁, ?_, rfl⟩
      have hmpos : 0 < m := by
        have := hab x₀ hx₀
        have hlt : ℓ x₀ - a x₀ < m := lt_of_le_of_ne hm0 heq
        linarith
      by_contra hnot
      have hfr : x₁ ∈ frontier O := by
        rw [frontier, hO.interior_eq]
        exact ⟨hx₁, hnot⟩
      have := hℓb x₁ hx₁
      rw [← hbd x₁ hfr] at this
      linarith
  refine ⟨x₂, ⟨hx₂, hx₂⟩, fun z hz => ?_⟩
  have h1 : ℓ z - a z ≤ m := hmax (subset_closure hz)
  simp only [hℓ] at h1 hx₂m
  rw [inner_sub_right] at h1 hx₂m
  rw [inner_sub_right]
  linarith

end MongeAmpere

end
