/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.AlexandrovMeasure.Basic
public import MongeAmpere.AlexandrovMeasure.CompactConjugate
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Construction of the Alexandrov measure

On a compact exhaustion, differentiability of the conjugates excludes shared
slopes between distinct contact points almost everywhere. This yields
countable additivity on Borel sets.
-/

public section

namespace MongeAmpere

open Filter Function MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {n : ℕ} {D : Set (Space n)} {u : Space n → ℝ}

private theorem exists_compact_exhaustion (hD : IsOpen D) :
    ∃ K : ℕ → Set (Space n), Monotone K ∧ (∀ i, IsCompact (K i)) ∧
      (∀ i, K i ⊆ D) ∧ (∀ x ∈ D, ∃ i, x ∈ interior (K i)) := by
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  let C := CompactExhaustion.choice D
  let K : ℕ → Set (Space n) := fun i ↦ Subtype.val '' C i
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

private theorem exists_alexandrovMeasure (hD : IsOpen D) (hu : ConvexOn ℝ D u) :
    ∃ μ : Measure (Space n), IsAlexandrovMeasure D u μ := by
  obtain ⟨K, hmono, hcompact, hsub, hcover⟩ := exists_compact_exhaustion hD
  have hcont (i : ℕ) : ContinuousOn u (K i) := (hu.continuousOn hD).mono (hsub i)
  have hmeas (E : Set (Space n)) (hE : MeasurableSet E) :
      NullMeasurableSet (subgradientImage D u E) volume := by
    have hUnion : subgradientImage D u E =
        ⋃ i, subgradientImage D u (E ∩ interior (K i)) := by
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
        (hsub i) (hcont i) hE
  have hae : ∀ᵐ p ∂volume, ∀ i, (K i).Nonempty →
      DifferentiableAt ℝ (compactConjugate (K i) u) p := by
    rw [ae_all_iff]
    intro i
    by_cases hi : (K i).Nonempty
    · exact (ae_differentiableAt_compactConjugate (hcompact i) hi (hcont i)).mono
        fun _ hd _ ↦ hd
    · exact Eventually.of_forall fun _ h ↦ (hi h).elim
  have hdisjoint {E F : Set (Space n)} (hEF : Disjoint E F) :
      AEDisjoint volume (subgradientImage D u E) (subgradientImage D u F) := by
    change volume (subgradientImage D u E ∩ subgradientImage D u F) = 0
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hae] with p hp
    rintro ⟨⟨x, ⟨hxE, hxD⟩, hsx⟩, ⟨y, ⟨hyF, hyD⟩, hsy⟩⟩
    obtain ⟨i, hxi⟩ := hcover x hxD
    obtain ⟨j, hyj⟩ := hcover y hyD
    let k := max i j
    have hxk : x ∈ K k := hmono (le_max_left i j) (interior_subset hxi)
    have hyk : y ∈ K k := hmono (le_max_right i j) (interior_subset hyj)
    have hd := hp k ⟨x, hxk⟩
    have hgx := eq_gradient_compactConjugate_of_isMaxOn (hcompact k) (hcont k)
      hxk (isMaxOn_of_support (hsub k) hsx) hd
    have hgy := eq_gradient_compactConjugate_of_isMaxOn (hcompact k) (hcont k)
      hyk (isMaxOn_of_support (hsub k) hsy) hd
    exact disjoint_left.mp hEF hxE ((hgx.trans hgy.symm) ▸ hyF)
  let m (E : Set (Space n)) (_ : MeasurableSet E) := volume (subgradientImage D u E)
  have hm0 : m ∅ MeasurableSet.empty = 0 := by simp [m]
  have hmU ⦃s : ℕ → Set (Space n)⦄ (hs : ∀ i, MeasurableSet (s i))
      (hd : Pairwise (Disjoint on s)) :
      m (⋃ i, s i) (MeasurableSet.iUnion hs) = tsum (fun i ↦ m (s i) (hs i)) := by
    simpa only [m, subgradientImage_iUnion] using
      (measure_iUnion₀ (fun _ _ hij ↦ hdisjoint (hd hij)) (fun i ↦ hmeas (s i) (hs i)))
  exact ⟨Measure.ofMeasurable m hm0 hmU, fun E hE ↦ Measure.ofMeasurable_apply E hE⟩

/-- The Alexandrov measure is uniquely determined and finite on every
compact subset of the open convex domain. -/
theorem Proofs.existsUnique_alexandrovMeasure {n : ℕ} [NeZero n]
    {D : Set (Space n)} {u : Space n → ℝ}
    (hD : IsOpen D) (_hDne : D.Nonempty) (hu : ConvexOn ℝ D u) :
    ∃! μ : Measure (Space n), IsAlexandrovMeasure D u μ ∧
      ∀ K ⊆ D, IsCompact K → μ K < ∞ := by
  obtain ⟨μ, hμ⟩ := exists_alexandrovMeasure hD hu
  refine ⟨μ, ⟨hμ, ?_⟩, fun ν hν ↦ alexandrovMeasure_unique hν.1 hμ⟩
  intro K hKD hK
  rw [hμ K hK.measurableSet]
  exact volume_subgradientImage_lt_top_of_isCompact hD hu hK hKD

end MongeAmpere
