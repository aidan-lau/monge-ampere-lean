/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.NearUnitDensity.Engulfing
public import MongeAmpere.Section.NearUnitDensity.CompactContainment
public import MongeAmpere.W2p.ContactSet.TangentParaboloid
public import MongeAmpere.W2p.ContactSet.MeasureEstimate
import MongeAmpere.Convex.ClosureConvexEnvelope

/-!
# Section 4: the sets `D_λ`, `A_λ`, Lemma D, and the constants

Section 4:

* Definition 4.1 (`w2p:def:D`): `D_λ` is the set of `x₀ ∈ Ω` at which `u` has a tangent
  paraboloid of opening `1/λ` from below in `Ω`, and `A_λ = Ω \ D_λ` (`setD`, `setA`).
* Lemma D (`w2p:lem:D`): monotonicity, closedness, and `x₀ ∈ D_λ ↔ ∀ t > 0, R_t(x₀)² ≤ λ t`.
* The constant `h_ρ` of Lemma N (c) is not a fixed function in Lean (Lemma N (c) is an existence
  statement); the results of Section 4 are stated for every `h` with the property of `h_ρ`
  (`IsSectionScale n ρ h`), which Lemma N (c) provides (`exists_isSectionScale`). The decay
  consequence of Lemma N (e) holds for every such `h` (`IsSectionScale.sectionRadius_le`).
* The universal constants `K₁ = 2K²`, `N₂ = N(n, ρ₂)`, `M = max {m₂ N₂, 8K}`, `M₁ = 8KM`,
  `C_d = n^n (K K₁ m₂/m₁)^{n/2}`, `δ₂(ε) = C₆(n, ρ₂) ε^{1/2}`, as functions of the constant `C_P` of
  Lemma M.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### Definition 4.1 -/

/-- Definition 4.1 (`w2p:def:D`): `D_λ` is the set of `x₀ ∈ Ω` at which `u` has a tangent
paraboloid of opening `1/λ` from below in `Ω`:
`u(x) ≥ ℓ_{x₀}(x) + |x - x₀|²/λ` for all `x ∈ Ω`, with `ℓ_{x₀}(x) = u(x₀) + ∇u(x₀)·(x - x₀)`. -/
def setD (Ω : Set (E n)) (u : (E n) → ℝ) (lam : ℝ) : Set (E n) :=
  {x₀ ∈ Ω | ∀ x ∈ Ω, u x₀ + ⟪gradient u x₀, x - x₀⟫ + ‖x - x₀‖ ^ 2 / lam ≤ u x}

/-- Definition 4.1 (`w2p:def:D`): `A_λ = Ω \ D_λ`. -/
def setA (Ω : Set (E n)) (u : (E n) → ℝ) (lam : ℝ) : Set (E n) := Ω \ setD Ω u lam

/-! ### The constants -/

/-- `K₁ = 2K²` (L2077). -/
noncomputable def decayK₁ (CP : ℝ → ℝ) (n : ℕ) : ℝ := 2 * cor3bK CP n ^ 2

/-- `N₂ = N(n, ρ₂)` of Corollary 1 (L2077). -/
noncomputable def decayN₂ (CP : ℝ → ℝ) (n : ℕ) : ℝ := cor1Const CP n (sectRho₂ n)

/-- `M = max {m₂ N₂, 8K}` (L2077). -/
noncomputable def decayM (CP : ℝ → ℝ) (n : ℕ) : ℝ :=
  max (sectM₂ n * decayN₂ CP n) (8 * cor3bK CP n)

/-- `M₁ = 8KM` (L2078). -/
noncomputable def decayM₁ (CP : ℝ → ℝ) (n : ℕ) : ℝ := 8 * cor3bK CP n * decayM CP n

/-- `C_d = n^n (K K₁ m₂/m₁)^{n/2}` (L2078). -/
noncomputable def decayCd (CP : ℝ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ n * (cor3bK CP n * decayK₁ CP n * sectM₂ n / sectM₁ n) ^ ((n : ℝ) / 2)

/-- `δ₂(ε) = C₆(n, ρ₂) ε^{1/2}` (Lemma 6 with `ρ = ρ₂`, L2080). -/
noncomputable def decayδ₂ (CP : ℝ → ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  lem6Const CP n (sectRho₂ n) * Real.sqrt ε

/-- The stopping height of Lemma P: `t̄(x₀) = sup {t > 0 : R_t(x₀)² > λ t}`. -/
noncomputable def stopHeight (Ω : Set (E n)) (u : (E n) → ℝ) (lam : ℝ) (x₀ : E n) : ℝ :=
  sSup {t : ℝ | 0 < t ∧ lam * t < sectionRadius Ω u x₀ t ^ 2}

/-- The property of the constant `h_ρ` of Lemma N (c) (`w2p:lem:N.c`): `0 < h ≤ 1` and, for every
`(Ω, u)` satisfying `(H_ε)`, every `x₀ ∈ Ω_ρ` and `0 < t ≤ h`, `closure (S_t(x₀)) ⊆ B_{ρ/2}(x₀)`,
`S_t(x₀)` is compactly contained, and `S_t(x₀) ⊆ Ω_{ρ/2}`. -/
def IsSectionScale (n : ℕ) (ρ h : ℝ) : Prop :=
  0 < h ∧ h ≤ 1 ∧
    ∀ (Ω : Set (E n)) (u : (E n) → ℝ) (ε : ℝ), IsNearUnitSolution ε Ω u →
      ∀ x₀ ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)}, ∀ t : ℝ, 0 < t → t ≤ h →
        closure (sectionAt Ω u x₀ t) ⊆ ball x₀ (ρ / 2) ∧ closure (sectionAt Ω u x₀ t) ⊆ Ω ∧
          sectionAt Ω u x₀ t ⊆ {x ∈ Ω | ρ / 2 < infDist x (frontier Ω)}

end MongeAmpere

end

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### Basic facts -/

/-- `(H_ε)` (`IsNearUnitSolution`) in the bundled form `NearUnitSolution`. -/
theorem IsNearUnitSolution.sectHyp {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : IsNearUnitSolution ε Ω u) :
    NearUnitSolution Ω u ε :=
  ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2⟩

theorem NearUnitSolution.supp (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : NearUnitSolution Ω u ε)
    {x₀ : E n} (hx₀ : x₀ ∈ Ω) {x : E n} (hx : x ∈ Ω) :
    u x₀ + ⟪gradient u x₀, x - x₀⟫ ≤ u x :=
  isSupportingAt_gradient_of_convexOn h.convexOn hx₀ (h.differentiableAt hn hx₀) x hx

theorem NearUnitSolution.sectionAt_isBounded {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : NearUnitSolution Ω u ε)
    (x₀ : E n) (t : ℝ) : Bornology.IsBounded (sectionAt Ω u x₀ t) :=
  h.isBounded.subset fun _ hx => hx.1

theorem NearUnitSolution.continuousOn_gradient (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : NearUnitSolution Ω u ε) : ContinuousOn (gradient u) Ω := by
  have hf : ContinuousOn (fderiv ℝ u) Ω :=
    (h.lemN_a hn).2.continuousOn_fderiv_of_isOpen h.isOpen le_rfl
  exact (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp_continuousOn hf

theorem NearUnitSolution.norm_sub_lt {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : NearUnitSolution Ω u ε) {x y : E n} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ‖x - y‖ < 2 * n := by
  have h1 := mem_ball_zero_iff.1 (h.subset_ball hx)
  have h2 := mem_ball_zero_iff.1 (h.subset_ball hy)
  linarith [norm_sub_le x y]

theorem sectionRadius_nonneg' {Ω : Set (E n)} {u : (E n) → ℝ} {x₀ : E n} (hx₀ : x₀ ∈ Ω)
    {t : ℝ} (ht : 0 < t) (hb : Bornology.IsBounded (sectionAt Ω u x₀ t)) :
    0 ≤ sectionRadius Ω u x₀ t := by
  have := norm_sub_le_sectionRadius hb (mem_sectionAt_self hx₀ ht)
  simpa using this

/-- Points of a section are within the radius: `|x - y| ≤ 2 R_t(x₀)` for `x, y ∈ S_t(x₀)`. -/
theorem norm_sub_le_two_mul_sectionRadius {Ω : Set (E n)} {u : (E n) → ℝ} {x₀ : E n} {t : ℝ}
    (hb : Bornology.IsBounded (sectionAt Ω u x₀ t)) {x y : E n} (hx : x ∈ sectionAt Ω u x₀ t)
    (hy : y ∈ sectionAt Ω u x₀ t) : ‖x - y‖ ≤ 2 * sectionRadius Ω u x₀ t := by
  have h1 := norm_sub_le_sectionRadius hb hx
  have h2 := norm_sub_le_sectionRadius hb hy
  have : x - y = (x - x₀) - (y - x₀) := by abel
  rw [this]
  linarith [norm_sub_le (x - x₀) (y - x₀)]

/-- `R_t(x₀) < 2n` for a section of a normalized domain. -/
theorem NearUnitSolution.sectionRadius_le {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : NearUnitSolution Ω u ε) {x₀ : E n} (hx₀ : x₀ ∈ Ω) {t : ℝ}
    (ht : 0 < t) : sectionRadius Ω u x₀ t ≤ 2 * n :=
  MongeAmpere.sectionRadius_le ⟨x₀, mem_sectionAt_self hx₀ ht⟩ fun _ hx =>
      (h.norm_sub_lt hx.1 hx₀).le

/-! ### Lemma D -/

theorem setD_mono {Ω : Set (E n)} {u : (E n) → ℝ} {lam lam' : ℝ} (hlam : 0 < lam)
    (hll : lam ≤ lam') : setD Ω u lam ⊆ setD Ω u lam' := by
  rintro x₀ ⟨hx₀, hD⟩
  refine ⟨hx₀, fun x hx => le_trans ?_ (hD x hx)⟩
  gcongr

theorem setA_anti {Ω : Set (E n)} {u : (E n) → ℝ} {lam lam' : ℝ} (hlam : 0 < lam)
    (hll : lam ≤ lam') : setA Ω u lam' ⊆ setA Ω u lam :=
  sdiff_subset_sdiff_right (setD_mono hlam hll)

theorem NearUnitSolution.isOpen_setA (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : NearUnitSolution Ω u ε) (lam : ℝ) : IsOpen (setA Ω u lam) := by
  have heq : setA Ω u lam = ⋃ x ∈ Ω,
      (Ω ∩ (fun x₀ => u x₀ + ⟪gradient u x₀, x - x₀⟫ + ‖x - x₀‖ ^ 2 / lam - u x) ⁻¹'
        Ioi 0) := by
    ext x₀
    simp only [mem_iUnion, mem_inter_iff, mem_preimage, mem_Ioi, sub_pos, exists_prop]
    constructor
    · rintro ⟨hx₀, hnD⟩
      by_contra hno
      push Not at hno
      exact hnD ⟨hx₀, fun x hx => hno x hx hx₀⟩
    · rintro ⟨x, hx, hx₀, hlt⟩
      exact ⟨hx₀, fun hD => absurd (hD.2 x hx) (not_le.2 hlt)⟩
  rw [heq]
  refine isOpen_biUnion fun x _ => ?_
  have hu : ContinuousOn u Ω := h.convexOn.continuousOn h.isOpen
  have hg := h.continuousOn_gradient hn
  have hc : ContinuousOn
      (fun x₀ => u x₀ + ⟪gradient u x₀, x - x₀⟫ + ‖x - x₀‖ ^ 2 / lam - u x) Ω := by
    refine ((hu.add (hg.inner (continuousOn_const.sub continuousOn_id))).add ?_).sub
      continuousOn_const
    exact ((continuousOn_const.sub continuousOn_id).norm.pow 2).div_const _
  exact hc.isOpen_inter_preimage h.isOpen isOpen_Ioi

theorem NearUnitSolution.mem_setD_iff (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : NearUnitSolution Ω u ε) {lam : ℝ} (hlam : 0 < lam) {x₀ : E n} (hx₀ : x₀ ∈ Ω) :
    x₀ ∈ setD Ω u lam ↔ ∀ t : ℝ, 0 < t → sectionRadius Ω u x₀ t ^ 2 ≤ lam * t := by
  constructor
  · rintro ⟨-, hD⟩ t ht
    have hR : sectionRadius Ω u x₀ t ≤ Real.sqrt (lam * t) := by
      refine MongeAmpere.sectionRadius_le ⟨x₀, mem_sectionAt_self hx₀ ht⟩ fun x hx => ?_
      refine Real.le_sqrt_of_sq_le ?_
      have h1 := hD x hx.1
      have h2 := hx.2
      have h3 : ‖x - x₀‖ ^ 2 / lam < t := by linarith
      rw [div_lt_iff₀ hlam] at h3
      linarith
    have h0 := sectionRadius_nonneg' hx₀ ht (h.sectionAt_isBounded x₀ t)
    calc sectionRadius Ω u x₀ t ^ 2 ≤ Real.sqrt (lam * t) ^ 2 := pow_le_pow_left₀ h0 hR 2
      _ = lam * t := Real.sq_sqrt (by positivity)
  · intro hR
    refine ⟨hx₀, fun x hx => ?_⟩
    set s := u x - (u x₀ + ⟪gradient u x₀, x - x₀⟫) with hs
    have hs0 : 0 ≤ s := by have := h.supp hn hx₀ hx; linarith
    have key : ∀ t : ℝ, s < t → ‖x - x₀‖ ^ 2 ≤ lam * t := by
      intro t hst
      have ht : 0 < t := lt_of_le_of_lt hs0 hst
      have hxS : x ∈ sectionAt Ω u x₀ t := ⟨hx, by linarith⟩
      have h1 := norm_sub_le_sectionRadius (h.sectionAt_isBounded x₀ t) hxS
      calc ‖x - x₀‖ ^ 2 ≤ sectionRadius Ω u x₀ t ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ lam * t := hR t ht
    have hle : ‖x - x₀‖ ^ 2 ≤ lam * s := by
      by_contra hlt
      push Not at hlt
      have := key ((s + ‖x - x₀‖ ^ 2 / lam) / 2) (by
        have : s < ‖x - x₀‖ ^ 2 / lam := by rw [lt_div_iff₀ hlam]; linarith
        linarith)
      have h2 : lam * ((s + ‖x - x₀‖ ^ 2 / lam) / 2) = (lam * s + ‖x - x₀‖ ^ 2) / 2 := by
        field_simp
      linarith
    have : ‖x - x₀‖ ^ 2 / lam ≤ s := by rw [div_le_iff₀ hlam]; linarith
    linarith

/-- **Lemma D** (`w2p:lem:D`). Let `(Ω, u)` satisfy `(H_ε)` (the standing hypothesis of Section 4;
`ε ≤ ε₁` is not used). Then: (a) `D_λ ⊆ D_{λ'}` for `0 < λ ≤ λ'`; (b) `D_λ` is closed in `Ω`
(`closure D_λ ∩ Ω ⊆ D_λ`) and `A_λ` is open; (c) for `λ > 0` and `x₀ ∈ Ω`, `x₀ ∈ D_λ` if and only
if `R_t(x₀)² ≤ λ t` for all `t > 0`. Graph dependencies: `w2p:def:D`, `w2p:lem:N.a` (continuity
of `∇u` in (b), and `ℓ_{x₀}` supports `u` in (c)), `w2p:def:section`. -/
theorem setD_mono_closed_and_mem_iff {ε : ℝ} {Ω : Set (E n)} {u : (E n) → ℝ}
    (hH : IsNearUnitSolution ε Ω u) :
    (∀ lam lam' : ℝ, 0 < lam → lam ≤ lam' → setD Ω u lam ⊆ setD Ω u lam') ∧
    (∀ lam : ℝ, closure (setD Ω u lam) ∩ Ω ⊆ setD Ω u lam ∧ IsOpen (setA Ω u lam)) ∧
    (∀ lam : ℝ, 0 < lam → ∀ x₀ ∈ Ω,
      (x₀ ∈ setD Ω u lam ↔ ∀ t : ℝ, 0 < t → sectionRadius Ω u x₀ t ^ 2 ≤ lam * t)) := by
  have hn := hH.1
  have h := hH.sectHyp
  refine ⟨fun _ _ hl hll => setD_mono hl hll, fun lam => ⟨?_, h.isOpen_setA hn lam⟩,
    fun _ hl _ hx₀ => h.mem_setD_iff hn hl hx₀⟩
  rintro x ⟨hxcl, hxΩ⟩
  by_contra hxD
  have hxA : x ∈ setA Ω u lam := ⟨hxΩ, hxD⟩
  obtain ⟨y, hyA, hyD⟩ := mem_closure_iff.1 hxcl _ (h.isOpen_setA hn lam) hxA
  exact hyA.2 hyD

/-! ### The constant `h_ρ` of Lemma N (c) -/

/-- Lemma N (c) (`w2p:lem:N.c`) provides a constant `h_ρ` with the property `IsSectionScale`. -/
theorem exists_isSectionScale (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) :
    ∃ h : ℝ, IsSectionScale n ρ h := by
  obtain ⟨h, h0, h1, hc⟩ := exists_section_subset_ball hn hρ hρ2
  refine ⟨h, h0, h1, fun Ω u ε hH => ?_⟩
  obtain ⟨-, hε, hε2, hΩo, hΩc, hB1, hBn, hu, huc, hu0, hGE, hLE⟩ := hH
  exact hc Ω u ε hΩo hΩc hB1 hBn hu huc hu0 hε hε2 hGE hLE

theorem IsSectionScale.mono {ρ h h' : ℝ} (hh : IsSectionScale n ρ h) (h0 : 0 < h')
    (hle : h' ≤ h) : IsSectionScale n ρ h' :=
  ⟨h0, hle.trans hh.2.1, fun Ω u ε hH x₀ hx₀ t ht hth => hh.2.2 Ω u ε hH x₀ hx₀ t ht
    (hth.trans hle)⟩

/-- The consequence of Lemma N (e) (`w2p:lem:N.e`) for every `h` with the property of `h_ρ`:
`R_t(x₀) ≤ ρ (t/h)^b` for `x₀ ∈ Ω_ρ` and `0 < t ≤ h`, with `b = sectExpB n`. -/
theorem IsSectionScale.sectionRadius_le (hn : 2 ≤ n) {ρ h : ℝ} (hρ : 0 < ρ)
    (hh : IsSectionScale n ρ h) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (hH : IsNearUnitSolution ε Ω u)
    {x₀ : E n} (hx₀ : x₀ ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)}) {t : ℝ} (ht : 0 < t)
    (hth : t ≤ h) : sectionRadius Ω u x₀ t ≤ ρ * (t / h) ^ sectExpB n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hh0, -, hNc'⟩ := hh
  have hNc := hNc' Ω u ε hH x₀ hx₀
  have h' := hH.sectHyp
  have hx₀Ω : x₀ ∈ Ω := hx₀.1
  set q := 1 - sectC₃ n with hq
  have hq0 : 0 < q := by linarith [sectC₃_le_quarter n]
  have hdy : ∀ j : ℕ, sectionRadius Ω u x₀ (h / 2 ^ j) ≤ q ^ j * (ρ / 2) := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, div_one, one_mul]
      refine MongeAmpere.sectionRadius_le ⟨x₀, mem_sectionAt_self hx₀Ω hh0⟩ fun x hx => ?_
      have := (hNc h hh0 le_rfl).1 (subset_closure hx)
      rw [mem_ball, dist_eq_norm] at this
      exact this.le
    | succ j ih =>
      have hpos : 0 < h / 2 ^ (j + 1) := by positivity
      have h2 : 2 * (h / 2 ^ (j + 1)) = h / 2 ^ j := by rw [pow_succ]; field_simp
      have hcl : closure (sectionAt Ω u x₀ (2 * (h / 2 ^ (j + 1)))) ⊆ Ω := by
        rw [h2]
        exact (hNc _ (by positivity) (div_le_self hh0.le (one_le_pow₀ (by norm_num)))).2.1
      have := (h'.lemN_e hn hx₀Ω hpos hcl).2
      rw [h2] at this
      calc sectionRadius Ω u x₀ (h / 2 ^ (j + 1)) ≤ q * sectionRadius Ω u x₀ (h / 2 ^ j) :=
            this
        _ ≤ q * (q ^ j * (ρ / 2)) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = q ^ (j + 1) * (ρ / 2) := by ring
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := h / t) (y := (2 : ℝ))
    (by rw [le_div_iff₀ ht, one_mul]; exact hth) (by norm_num)
  have htj : t ≤ h / 2 ^ j := by
    rw [le_div_iff₀ (by positivity)]; rw [le_div_iff₀ ht] at hj1; linarith
  have hR := (sectionRadius_mono hx₀Ω ht htj (h'.sectionAt_isBounded _ _)).trans (hdy j)
  set b := sectExpB n with hb
  have hb0 : 0 < b := sectExpB_pos n
  have hqb : q = ((2 : ℝ) ^ b)⁻¹ := by rw [two_rpow_sectExpB, one_div, inv_inv]
  have hqj : q ^ j = (((2 : ℝ) ^ j)⁻¹) ^ b := by
    rw [hqb, ← Real.rpow_natCast, ← Real.rpow_natCast, Real.inv_rpow (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have hlt : ((2 : ℝ) ^ j)⁻¹ ≤ 2 * (t / h) := by
    rw [div_lt_iff₀ ht, pow_succ] at hj2
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    rw [show 2 * (t / h) * 2 ^ j = (2 ^ j * 2 * t) / h by ring, le_div_iff₀ hh0, one_mul]
    exact hj2.le
  have h2b : (2 : ℝ) ^ b ≤ 2 := by
    rw [two_rpow_sectExpB, div_le_iff₀ hq0]; linarith [sectC₃_le_quarter n]
  have hfin : q ^ j ≤ 2 * (t / h) ^ b := by
    rw [hqj]
    calc (((2 : ℝ) ^ j)⁻¹) ^ b ≤ (2 * (t / h)) ^ b :=
          Real.rpow_le_rpow (by positivity) hlt hb0.le
      _ = 2 ^ b * (t / h) ^ b := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (t / h) ^ b :=
          mul_le_mul_of_nonneg_right h2b (Real.rpow_nonneg (by positivity) _)
  calc sectionRadius Ω u x₀ t ≤ q ^ j * (ρ / 2) := hR
    _ ≤ 2 * (t / h) ^ b * (ρ / 2) := mul_le_mul_of_nonneg_right hfin (by positivity)
    _ = ρ * (t / h) ^ b := by ring

/-! ### Elementary facts on the constants -/

theorem cor3bK_pos (CP : ℝ → ℝ) (n : ℕ) : 0 < cor3bK CP n := by
  linarith [four_le_cor3bK CP n]

theorem decayK₁_pos (CP : ℝ → ℝ) (n : ℕ) : 0 < decayK₁ CP n := by
  have := cor3bK_pos CP n; unfold decayK₁; positivity

theorem eight_mul_le_decayM (CP : ℝ → ℝ) (n : ℕ) : 8 * cor3bK CP n ≤ decayM CP n :=
  le_max_right _ _

theorem one_le_decayM (CP : ℝ → ℝ) (n : ℕ) : 1 ≤ decayM CP n := by
  linarith [eight_mul_le_decayM CP n, four_le_cor3bK CP n]

theorem decayM_pos (CP : ℝ → ℝ) (n : ℕ) : 0 < decayM CP n := by
  linarith [one_le_decayM CP n]

theorem one_lt_decayM₁ (CP : ℝ → ℝ) (n : ℕ) : 1 < decayM₁ CP n := by
  have h1 := one_le_decayM CP n
  have h2 := four_le_cor3bK CP n
  unfold decayM₁
  nlinarith

theorem decayM₁_pos (CP : ℝ → ℝ) (n : ℕ) : 0 < decayM₁ CP n := by
  linarith [one_lt_decayM₁ CP n]

end MongeAmpere

end
