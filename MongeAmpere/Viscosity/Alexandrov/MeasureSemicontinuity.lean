/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Viscosity.Alexandrov.RelativeSubdifferential
public import MongeAmpere.AlexandrovMeasure.CompactConjugate
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.UniformSpace.UniformConvergence
import MongeAmpere.AlexandrovMeasure.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lemma R: semicontinuity of the Monge–Ampère measure

Lemma R (`w2p:lem:R`) with its Steps 1–3 (`w2p:lemR:step1`, `w2p:lemR:step2`, `w2p:lemR:step3`), and
the parts of (F2) (`ext:w2p:F:ma`) they use: the set `Z_u` of slopes touching at two distinct points
is Lebesgue null (`volume_contactOverlap`), and subgradient images of Borel sets are Lebesgue
measurable (`nullMeasurableSet_subgradientImage`).

"Uniformly on compact subsets of `U`" is `∀ K ⊆ U, IsCompact K → TendstoUniformlyOn uk u atTop K`.

## Main results

* `eventually_mem_subgradientImage_of_tendstoUniformlyOn`: Step 1.
* `volume_subgradientImage_le_liminf`: Lemma R (a) (Step 2).
* `limsup_volume_subgradientImage_le`: Lemma R (b) (Step 3).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal NNReal


variable {n : ℕ}

/-- The set `Z_u` of (F2) (`ext:w2p:F:ma`): slopes `p ∈ ∂u(x) ∩ ∂u(y)` for some `x ≠ y` in `U`. -/
def contactOverlap (U : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {p | ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ (∀ z ∈ U, u x + ⟪p, z - x⟫_ℝ ≤ u z) ∧
    ∀ z ∈ U, u y + ⟪p, z - y⟫_ℝ ≤ u z}

/-- A compact exhaustion of an open set of `ℝⁿ`. -/
theorem exists_compact_exhaustion_of_isOpen {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsOpen D) :
    ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin n)), Monotone K ∧ (∀ i, IsCompact (K i)) ∧
      (∀ i, K i ⊆ D) ∧ (∀ x ∈ D, ∃ i, x ∈ interior (K i)) := by
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  let C := CompactExhaustion.choice D
  let K : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦ Subtype.val '' C i
  refine ⟨K, fun i j hij ↦ image_mono (C.subset hij),
    fun i ↦ (C.isCompact i).image continuous_subtype_val, ?_, ?_⟩
  · rintro i _ ⟨x, _, rfl⟩
    exact x.property
  · intro x hx
    let xD : D := ⟨x, hx⟩
    obtain ⟨i, hi⟩ := C.exists_mem xD
    refine ⟨i + 1, ?_⟩
    have hopen := hD.isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_interior (s := C (i + 1)))
    exact interior_maximal (image_mono interior_subset) hopen
      (mem_image_of_mem Subtype.val (C.subset_interior_succ i hi))

/-- (F2) (`ext:w2p:F:ma`): for `u` convex on an open convex set `U`, the set `Z_u` of slopes that
touch at two distinct points is Lebesgue null. -/
theorem volume_contactOverlap {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U) (hu : ConvexOn ℝ U u) :
    volume (contactOverlap U u) = 0 := by
  obtain ⟨K, hmono, hcompact, hsub, hcover⟩ := exists_compact_exhaustion_of_isOpen hU
  have hcont (i : ℕ) : ContinuousOn u (K i) := (hu.continuousOn hU).mono (hsub i)
  have hae : ∀ᵐ p ∂volume, ∀ i, (K i).Nonempty →
      DifferentiableAt ℝ (compactConjugate (K i) u) p := by
    rw [ae_all_iff]
    intro i
    by_cases hi : (K i).Nonempty
    · exact (ae_differentiableAt_compactConjugate (hcompact i) hi (hcont i)).mono
        fun _ hd _ ↦ hd
    · exact Eventually.of_forall fun _ h ↦ (hi h).elim
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hae] with p hp
  rintro ⟨x, hx, y, hy, hne, hsx, hsy⟩
  obtain ⟨i, hxi⟩ := hcover x hx
  obtain ⟨j, hyj⟩ := hcover y hy
  have hxk : x ∈ K (max i j) := hmono (le_max_left i j) (interior_subset hxi)
  have hyk : y ∈ K (max i j) := hmono (le_max_right i j) (interior_subset hyj)
  have hd := hp (max i j) ⟨x, hxk⟩
  have hgx := eq_gradient_compactConjugate_of_isMaxOn (hcompact _) (hcont _)
    hxk (isMaxOn_of_support (hsub _) hsx) hd
  have hgy := eq_gradient_compactConjugate_of_isMaxOn (hcompact _) (hcont _)
    hyk (isMaxOn_of_support (hsub _) hsy) hd
  exact hne (hgx.trans hgy.symm)

/-- (F2) (`ext:w2p:F:ma`): for `u` convex on an open convex set `U` and `E` Borel, `∂u(E)` is
Lebesgue measurable. -/
theorem nullMeasurableSet_subgradientImage {U E : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U) (hu : ConvexOn ℝ U u)
    (hE : MeasurableSet E) : NullMeasurableSet (subgradientImage U u E) volume := by
  obtain ⟨K, -, hcompact, hsub, hcover⟩ := exists_compact_exhaustion_of_isOpen hU
  have hUnion : subgradientImage U u E = ⋃ i, subgradientImage U u (E ∩ interior (K i)) := by
    ext p
    constructor
    · rintro ⟨x, ⟨hxE, hxD⟩, hp⟩
      obtain ⟨i, hi⟩ := hcover x hxD
      exact mem_iUnion.mpr ⟨i, x, ⟨⟨hxE, hi⟩, hxD⟩, hp⟩
    · intro hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact subgradientImage_mono inter_subset_left hi
  rw [hUnion]
  refine NullMeasurableSet.iUnion fun i ↦ ?_
  rcases (K i).eq_empty_or_nonempty with hi | hi
  · simp [hi]
  · exact nullMeasurableSet_subgradientImage_inter_interior hu (hcompact i) hi
      (hsub i) ((hu.continuousOn hU).mono (hsub i)) hE

/-- A slope off `Z_u` touches `u` at a single point: `u > ℓ` off the contact point. -/
theorem lt_of_not_mem_contactOverlap {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ p : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ U)
    (hs : ∀ z ∈ U, u x₀ + ⟪p, z - x₀⟫_ℝ ≤ u z) (hp : p ∉ contactOverlap U u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) (hne : x ≠ x₀) :
    u x₀ + ⟪p, x - x₀⟫_ℝ < u x := by
  refine lt_of_le_of_ne (hs x hx) fun heq => hp ⟨x, hx, x₀, hx₀, hne, fun z hz => ?_, hs⟩
  have := hs z hz
  have e : ⟪p, z - x₀⟫_ℝ = ⟪p, x - x₀⟫_ℝ + ⟪p, z - x⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  linarith

/-- **Lemma R, Step 1** (`w2p:lemR:step1`): let `u_k, u` be convex on the convex domain `U` with
`u_k → u` uniformly on compact subsets of `U`, `O ⊆ U` open and `K ⊆ O` compact. Every
`p ∈ ∂u(K) \ Z_u` lies in `∂u_k(O)` for all large `k`. -/
theorem eventually_mem_subgradientImage_of_tendstoUniformlyOn
    {U : Set (EuclideanSpace ℝ (Fin n))} {uk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U) (hu : ConvexOn ℝ U u)
    (huk : ∀ k, ConvexOn ℝ U (uk k))
    (hlim : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn uk u atTop K)
    {O K : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (hOU : O ⊆ U) (_hK : IsCompact K)
    (hKO : K ⊆ O) {p : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ subgradientImage U u K \ contactOverlap U u) :
    ∀ᶠ k in atTop, p ∈ subgradientImage U (uk k) O := by
  obtain ⟨⟨x₀, ⟨hx₀K, hx₀U⟩, hs⟩, hpZ⟩ := hp
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO x₀ (hKO hx₀K)
  set r := ε / 2 with hr
  have hr0 : 0 < r := by positivity
  have hcb : closedBall x₀ r ⊆ O := (closedBall_subset_ball (by linarith)).trans hεO
  have hcbU : closedBall x₀ r ⊆ U := hcb.trans hOU
  set ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => u x₀ + ⟪p, x - x₀⟫_ℝ with hℓ
  -- a positive margin on the sphere
  obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ x ∈ sphere x₀ r, m ≤ u x - ℓ x := by
    rcases (sphere x₀ r).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · have hc : ContinuousOn (fun x => u x - ℓ x) (sphere x₀ r) :=
        ((hu.continuousOn hU).mono (sphere_subset_closedBall.trans hcbU)).sub
          (continuous_const.add (continuous_const.inner (by fun_prop))).continuousOn
      obtain ⟨x', hx', hmin⟩ := (isCompact_sphere x₀ r).exists_isMinOn hne hc
      have hne' : x' ≠ x₀ := by
        intro h
        rw [h, mem_sphere, dist_self] at hx'
        linarith
      have hpos := lt_of_not_mem_contactOverlap hx₀U hs hpZ
        (hcbU (sphere_subset_closedBall hx')) hne'
      exact ⟨u x' - ℓ x', by simp only [hℓ]; linarith, fun x hx => hmin hx⟩
  have hunif := Metric.tendstoUniformlyOn_iff.1 (hlim _ hcbU (isCompact_closedBall x₀ r))
    (m / 3) (by positivity)
  filter_upwards [hunif] with k hk
  refine subgradientImage_mono (ball_subset_closedBall.trans hcb) ?_
  refine mem_subgradientImage_ball_of_abs_sub_le (η := m / 3) hU (huk k) hr0 hcbU
    ((hu.continuousOn hU).mono hcbU) (by positivity) (fun x hx => ?_) (fun x hx => ?_)
  · have := hk x hx
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this.le
  · have := hmle x hx
    simp only [hℓ] at this
    linarith

/-- **Lemma R (a)** (`w2p:lem:R`, proved in Step 2, `w2p:lemR:step2`): let `u_k, u` be convex on
the convex domain `U` with `u_k → u` uniformly on compact subsets of `U`. For every open
`O ⊆ U`, `|∂u(O)| ≤ liminf_k |∂u_k(O)|`. -/
theorem volume_subgradientImage_le_liminf
    {U : Set (EuclideanSpace ℝ (Fin n))} {uk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U) (hu : ConvexOn ℝ U u)
    (huk : ∀ k, ConvexOn ℝ U (uk k))
    (hlim : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn uk u atTop K)
    {O : Set (EuclideanSpace ℝ (Fin n))} (hO : IsOpen O) (hOU : O ⊆ U) :
    volume (subgradientImage U u O) ≤
      liminf (fun k => volume (subgradientImage U (uk k) O)) atTop := by
  set A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k => subgradientImage U (uk k) O
  -- Fatou's lemma for sets
  have hfatou : volume (⋃ j, ⋂ k ≥ j, A k) ≤ liminf (fun k => volume (A k)) atTop := by
    have hmono : Monotone fun j : ℕ => ⋂ k ≥ j, A k := fun i j hij x hx =>
      mem_iInter₂.2 fun k hk => mem_iInter₂.1 hx k (le_trans hij hk)
    rw [hmono.measure_iUnion, liminf_eq_iSup_iInf_of_nat]
    exact iSup_mono fun j => le_iInf₂ fun k hk => measure_mono (fun x hx => mem_iInter₂.1 hx k hk)
  -- compact subsets
  have hcpt : ∀ K, IsCompact K → K ⊆ O →
      volume (subgradientImage U u K) ≤ liminf (fun k => volume (A k)) atTop := by
    intro K hK hKO
    refine le_trans ?_ hfatou
    rw [← measure_sdiff_null (volume_contactOverlap hU hu)]
    refine measure_mono fun p hp => ?_
    obtain ⟨j, hj⟩ := eventually_atTop.1
      (eventually_mem_subgradientImage_of_tendstoUniformlyOn hU hu huk hlim hO hOU hK hKO hp)
    exact mem_iUnion.2 ⟨j, mem_iInter₂.2 hj⟩
  -- exhaustion
  obtain ⟨K, hKm, hKc, hKO, hcover⟩ := exists_compact_exhaustion_of_isOpen hO
  have hUnion : subgradientImage U u O = ⋃ i, subgradientImage U u (K i) := by
    rw [← subgradientImage_iUnion]
    congr 1
    refine subset_antisymm (fun x hx => ?_) (iUnion_subset hKO)
    obtain ⟨i, hi⟩ := hcover x hx
    exact mem_iUnion.2 ⟨i, interior_subset hi⟩
  have hm : Monotone fun i => subgradientImage U u (K i) := fun i j hij =>
    subgradientImage_mono (hKm hij)
  rw [hUnion, hm.measure_iUnion]
  exact iSup_le fun i => hcpt (K i) (hKc i) (hKO i)

/-- The subgradient images of `u_k` over a compact `K ⊆ U` lie eventually in a common ball. -/
theorem eventually_subgradientImage_subset_closedBall
    {U : Set (EuclideanSpace ℝ (Fin n))} {uk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U) (hu : ConvexOn ℝ U u)
    (hlim : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn uk u atTop K)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ R : ℝ, ∀ᶠ k in atTop, subgradientImage U (uk k) K ⊆ closedBall 0 R := by
  obtain ⟨r, hr, hthick⟩ := hK.exists_cthickening_subset_open hU hKU
  have hC : IsCompact (cthickening r K) := hK.cthickening
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn ((hu.continuousOn hU).mono hthick)
  refine ⟨(2 * B + 2) / r, ?_⟩
  have hunif := Metric.tendstoUniformlyOn_iff.1 (hlim _ hthick hC) 1 one_pos
  filter_upwards [hunif] with k hk
  rintro p ⟨x, ⟨hxK, _⟩, hp⟩
  have hball : closedBall x r ⊆ cthickening r K := closedBall_subset_cthickening hxK r
  have hbd : ∀ z ∈ cthickening r K, |uk k z| ≤ B + 1 := by
    intro z hz
    have h1 := hk z hz
    have h2 := hB z hz
    rw [Real.dist_eq] at h1
    rw [Real.norm_eq_abs] at h2
    have := abs_sub_abs_le_abs_sub (uk k z) (u z)
    rw [abs_sub_comm] at h1
    linarith
  rw [mem_closedBall, dist_zero_right]
  refine norm_support_le_div_of_closedBall hr (by linarith [(abs_nonneg _).trans (hB x
    (self_subset_cthickening K hxK))]) (hball.trans hthick) (fun z hz => ?_) hp
  have h1 := hbd z (hball hz)
  have h2 := hbd x (self_subset_cthickening K hxK)
  rw [abs_le] at h1 h2
  linarith

/-- **Lemma R (b)** (`w2p:lem:R`, proved in Step 3, `w2p:lemR:step3`): let `u_k, u` be convex on
the convex domain `U` with `u_k → u` uniformly on compact subsets of `U`. For every compact
`K ⊆ U`, `limsup_k |∂u_k(K)| ≤ |∂u(K)|`. -/
theorem limsup_volume_subgradientImage_le
    {U : Set (EuclideanSpace ℝ (Fin n))} {uk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U) (hu : ConvexOn ℝ U u)
    (huk : ∀ k, ConvexOn ℝ U (uk k))
    (hlim : ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn uk u atTop K)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U) :
    limsup (fun k => volume (subgradientImage U (uk k) K)) atTop ≤
      volume (subgradientImage U u K) := by
  obtain ⟨R, hR⟩ := eventually_subgradientImage_subset_closedBall hU hu hlim hK hKU
  set A : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun k => subgradientImage U (uk k) K ∩ closedBall 0 R with hA
  have hcongr : limsup (fun k => volume (subgradientImage U (uk k) K)) atTop =
      limsup (fun k => volume (A k)) atTop := by
    refine limsup_congr ?_
    filter_upwards [hR] with k hk
    simp only [hA, inter_eq_left.2 hk]
  rw [hcongr]
  set T : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun j => ⋃ k ≥ j, A k with hT
  have hTanti : Antitone T := fun i j hij x hx => by
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨k, le_trans hij hk, hxk⟩
  have hTmeas : ∀ j, NullMeasurableSet (T j) volume := fun j =>
    .biUnion (to_countable _) fun k _ =>
      (nullMeasurableSet_subgradientImage hU (huk k) hK.measurableSet).inter
        measurableSet_closedBall.nullMeasurableSet
  have hTfin : ∃ j, volume (T j) ≠ ∞ := ⟨0, ne_top_of_le_ne_top
    measure_closedBall_lt_top.ne (measure_mono (iUnion₂_subset fun k _ => inter_subset_right))⟩
  -- the reverse Fatou lemma
  have hrev : limsup (fun k => volume (A k)) atTop ≤ volume (⋂ j, T j) := by
    rw [hTanti.measure_iInter hTmeas hTfin, limsup_eq_iInf_iSup_of_nat]
    exact iInf_mono fun j => iSup₂_le fun k hk =>
      measure_mono (fun x hx => mem_iUnion₂.2 ⟨k, hk, hx⟩)
  refine hrev.trans (measure_mono fun p hp => ?_)
  -- a slope in infinitely many `∂u_k(K)` is in `∂u(K)`
  have hfreq : ∃ᶠ k in atTop, p ∈ A k := by
    rw [frequently_atTop]
    intro j
    obtain ⟨k, hk, hpk⟩ := mem_iUnion₂.1 (mem_iInter.1 hp j)
    exact ⟨k, hk, hpk⟩
  obtain ⟨φ, hφ, hpφ⟩ := extraction_of_frequently_atTop hfreq
  choose x hxK hsupp using fun i => (hpφ i).1
  obtain ⟨x', hx'K, ψ, hψ, hlimx⟩ := hK.tendsto_subseq fun i => (hxK i).1
  refine ⟨x', ⟨hx'K, hKU hx'K⟩, fun z hz => ?_⟩
  have hσ : Tendsto (φ ∘ ψ) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hunifK : TendstoUniformlyOn (fun i => uk ((φ ∘ ψ) i)) u atTop K :=
    fun V hV => hσ.eventually (hlim K hKU hK V hV)
  have hcontK : ContinuousWithinAt u K x' :=
    ((hu.continuousOn hU).mono hKU) x' hx'K
  have h1 : Tendsto (fun i => uk ((φ ∘ ψ) i) (x (ψ i))) atTop (𝓝 (u x')) :=
    hunifK.tendsto_comp hcontK (tendsto_nhdsWithin_iff.2 ⟨hlimx, Eventually.of_forall
      fun i => (hxK (ψ i)).1⟩)
  have hz' : TendstoUniformlyOn uk u atTop {z} :=
    hlim {z} (singleton_subset_iff.2 hz) isCompact_singleton
  have h2 : Tendsto (fun i => uk ((φ ∘ ψ) i) z) atTop (𝓝 (u z)) :=
    (hz'.tendsto_at (mem_singleton z)).comp hσ
  have h3 : Tendsto (fun i => ⟪p, z - x (ψ i)⟫_ℝ) atTop (𝓝 ⟪p, z - x'⟫_ℝ) :=
    (tendsto_const_nhds.inner (tendsto_const_nhds.sub hlimx))
  exact le_of_tendsto_of_tendsto (h1.add h3) h2
    (Eventually.of_forall fun i => hsupp (ψ i) z hz)

end MongeAmpere

end
