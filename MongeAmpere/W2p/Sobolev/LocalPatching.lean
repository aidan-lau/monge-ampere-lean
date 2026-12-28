/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.Sobolev.WeakDerivative
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Patching local `W^{2,q}` bounds

The passage from the local bounds near each point `x₀` to a bound on every open `V` with compact
closure in `U`, in Theorem L (`w2p:thm:L#part-a`) (left implicit in the source: the source only says
`u ∈ W^{2,q}_loc(U)`). The weak derivatives on the pieces of a finite cover agree almost everywhere
on the overlaps (the fundamental lemma of the calculus of variations), and a smooth partition of
unity subordinate to the cover glues the weak-derivative identities.

## Main results

* `HasWeakDerivOn.mono_open`: restriction of weak derivatives to an open subset.
* `ae_eq_of_hasWeakDerivOn`: uniqueness of weak derivatives.
* `hasW2q_of_forall_mem_compact`: local `W^{2,q}` bounds near every point of a compact `K`
  give a `W^{2,q}` bound on every `V ⊆ K`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped ContDiff Manifold

variable {n : ℕ}

/-- Weak derivatives restrict to open subsets. -/
theorem HasWeakDerivOn.mono_open {k : ℕ} {N N' : Set (EuclideanSpace ℝ (Fin n))}
    (hN' : N' ⊆ N) {u g : EuclideanSpace ℝ (Fin n) → ℝ} {α : Fin k → Fin n}
    (h : MongeAmpere.HasWeakDerivOn N u α g) : MongeAmpere.HasWeakDerivOn N' u α g := by
  refine ⟨h.1.mono_set hN', h.2.1.mono_set hN', fun φ hφ hc hs => ?_⟩
  have e := h.2.2 φ hφ hc (hs.trans hN')
  have z1 : ∀ s : Set (EuclideanSpace ℝ (Fin n)), tsupport φ ⊆ s →
      ∫ x in s, u x * testDeriv φ α x = ∫ x, u x * testDeriv φ α x := fun s hs' =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [testDeriv_eq_zero α fun h => hx (hs' h), mul_zero]
  have z2 : ∀ s : Set (EuclideanSpace ℝ (Fin n)), tsupport φ ⊆ s →
      ∫ x in s, g x * φ x = ∫ x, g x * φ x := fun s hs' =>
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs' h), mul_zero]
  change ∫ x in N', u x * testDeriv φ α x = _
  change ∫ x in N, u x * testDeriv φ α x = _ at e
  rw [z1 N' hs, z2 N' hs]
  rw [z1 N (hs.trans hN'), z2 N (hs.trans hN')] at e
  exact e

/-- Uniqueness of weak derivatives: two weak derivatives `D^α u` on open sets `N₁`, `N₂` agree
almost everywhere on `N₁ ∩ N₂`. -/
theorem ae_eq_of_hasWeakDerivOn {k : ℕ} {N₁ N₂ : Set (EuclideanSpace ℝ (Fin n))}
    (h₁ : IsOpen N₁) (h₂ : IsOpen N₂) {u g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    {α : Fin k → Fin n} (hg₁ : MongeAmpere.HasWeakDerivOn N₁ u α g₁)
    (hg₂ : MongeAmpere.HasWeakDerivOn N₂ u α g₂) : ∀ᵐ x, x ∈ N₁ ∩ N₂ → g₁ x = g₂ x := by
  set O := N₁ ∩ N₂
  have hO : IsOpen O := h₁.inter h₂
  have a₁ := HasWeakDerivOn.mono_open (N' := O) inter_subset_left hg₁
  have a₂ := HasWeakDerivOn.mono_open (N' := O) inter_subset_right hg₂
  have hloc : LocallyIntegrableOn (fun x => g₁ x - g₂ x) O volume := a₁.2.1.sub a₂.2.1
  have hz := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hc hs => by
    have e₁ := a₁.2.2 φ hφ hc hs
    have e₂ := a₂.2.2 φ hφ hc hs
    have hpow : ((-1 : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
    have e : ∫ x in O, g₁ x * φ x = ∫ x in O, g₂ x * φ x :=
      mul_left_cancel₀ hpow (e₁.symm.trans e₂)
    have z : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
        ∫ x in O, g x * φ x = ∫ x, g x * φ x := fun g =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), mul_zero]
    rw [z, z] at e
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub, sub_eq_zero]
    · simpa only [mul_comm] using e
    · simpa only [mul_comm] using integrable_mul_test a₁.2.1 hφ hc hs
    · simpa only [mul_comm] using integrable_mul_test a₂.2.1 hφ hc hs
  filter_upwards [hz] with x hx hxO
  exact sub_eq_zero.1 (hx hxO)

/-- `MemLp` on a finite union of sets. -/
theorem memLp_restrict_biUnion {ι : Type*} (t : Finset ι) (W : ι → Set (EuclideanSpace ℝ (Fin n)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {p : ENNReal}
    (h : ∀ i ∈ t, MemLp f p (volume.restrict (W i))) :
    MemLp f p (volume.restrict (⋃ i ∈ t, W i)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.set_biUnion_insert]
    exact ((h a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).mono_measure
      (Measure.restrict_union_le _ _)

private theorem integrableAtFilter_congr {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {W : Set (EuclideanSpace ℝ (Fin n))}
    (hf : IntegrableAtFilter f (𝓝 x) volume) (hfg : ∀ᵐ y, y ∈ W → f y = g y) (hW : W ∈ 𝓝 x) :
    IntegrableAtFilter g (𝓝 x) volume := by
  obtain ⟨s, hs, hfs⟩ := hf
  obtain ⟨o, hos, ho, hxo⟩ := _root_.mem_nhds_iff.1 (inter_mem hs hW)
  refine ⟨o, ho.mem_nhds hxo, (hfs.mono_set (hos.trans inter_subset_left)).congr_fun_ae ?_⟩
  exact (ae_restrict_iff' ho.measurableSet).2 (hfg.mono fun y hy hyo => hy (hos hyo).2)

/-- **Patching.** If `u` is in `W^{2,q}` on an open neighbourhood of every point of the compact
set `K`, then `u ∈ W^{2,q}(V)` for every open `V ⊆ K`. -/
theorem hasW2q_of_forall_mem_compact {K V : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hVK : V ⊆ K) {u : EuclideanSpace ℝ (Fin n) → ℝ} {q : ℝ}
    (h : ∀ x ∈ K, ∃ N, IsOpen N ∧ x ∈ N ∧ HasW2q N u q) : HasW2q V u q := by
  classical
  choose! N hNo hxN hNW using h
  simp only [HasW2q] at hNW
  choose! Dl hDl using hNW
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover N fun x hx => (hNo x hx).mem_nhds (hxN x hx)
  have hcov : ∀ x ∈ K, ∃ i : t, x ∈ N i := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hKt hx)
    exact ⟨⟨y, hy⟩, hxy⟩
  have hNi : ∀ i : t, IsOpen (N i) := fun i => hNo i (htK i i.2)
  have hDi : ∀ (i : t) (k : Fin 3) (α : Fin k → Fin n),
      MongeAmpere.HasWeakDerivOn (N i) u α (Dl i k α) ∧
        MemLp (Dl i k α) (ENNReal.ofReal q) (volume.restrict (N i)) :=
    fun i => hDl i (htK i i.2)
  set D : (k : Fin 3) → (Fin k → Fin n) → EuclideanSpace ℝ (Fin n) → ℝ := fun k α x =>
    if h : ∃ i : t, x ∈ N i then Dl h.choose k α x else 0 with hD
  have hae : ∀ (i : t) (k : Fin 3) (α : Fin k → Fin n),
      ∀ᵐ x, x ∈ N i → D k α x = Dl i k α x := by
    intro i k α
    have hall : ∀ᵐ x, ∀ j : t, x ∈ N i ∩ N j → Dl i k α x = Dl j k α x :=
      ae_all_iff.2 fun j => ae_eq_of_hasWeakDerivOn (hNi i) (hNi j) (hDi i k α).1 (hDi j k α).1
    filter_upwards [hall] with x hx hxi
    have hex : ∃ j : t, x ∈ N j := ⟨i, hxi⟩
    simp only [hD, hex, ↓reduceDIte]
    exact (hx _ ⟨hxi, hex.choose_spec⟩).symm
  have hloc_at : ∀ (i : t) {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)},
      LocallyIntegrableOn f (N i) volume → x ∈ N i → IntegrableAtFilter f (𝓝 x) volume := by
    intro i f x hf hx
    have := hf x hx
    rwa [nhdsWithin_eq_nhds.2 ((hNi i).mem_nhds hx)] at this
  have hlocu : LocallyIntegrableOn u V volume := fun x hx => by
    obtain ⟨i, hxi⟩ := hcov x (hVK hx)
    exact (hloc_at i (hDi i 0 Fin.elim0).1.1 hxi).filter_mono nhdsWithin_le_nhds
  have hlocD : ∀ (k : Fin 3) (α : Fin k → Fin n), LocallyIntegrableOn (D k α) V volume :=
    fun k α x hx => by
      obtain ⟨i, hxi⟩ := hcov x (hVK hx)
      refine (integrableAtFilter_congr (hloc_at i (hDi i k α).1.2.1 hxi) ?_
        ((hNi i).mem_nhds hxi)).filter_mono nhdsWithin_le_nhds
      exact (hae i k α).mono fun y hy hyi => (hy hyi).symm
  refine ⟨D, fun k α => ⟨⟨hlocu, hlocD k α, fun φ hφ hc hs => ?_⟩, ?_⟩⟩
  · -- the weak-derivative identity, by a partition of unity
    have hcovφ : tsupport φ ⊆ ⋃ i : t, N i := fun x hx => by
      obtain ⟨i, hxi⟩ := hcov x (hVK (hs hx))
      exact mem_iUnion.2 ⟨i, hxi⟩
    obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
      (isClosed_tsupport φ) (fun i : t => N i) hNi hcovφ
    set φi : t → EuclideanSpace ℝ (Fin n) → ℝ := fun i x => ρ i x * φ x with hφi
    have hρs : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i => contMDiff_iff_contDiff.1 (ρ i).contMDiff
    have hφis : ∀ i, ContDiff ℝ ∞ (φi i) := fun i => (hρs i).mul hφ
    have hφit : ∀ i, tsupport (φi i) ⊆ tsupport φ := fun i => tsupport_mul_subset_right
    have hφic : ∀ i, HasCompactSupport (φi i) := fun i =>
      hc.of_isClosed_subset (isClosed_tsupport _) (hφit i)
    have hφiV : ∀ i, tsupport (φi i) ⊆ V := fun i => (hφit i).trans hs
    have hφiN : ∀ i, tsupport (φi i) ⊆ N i := fun i => tsupport_mul_subset_left.trans (hρ i)
    have hφsum : φ = fun x => ∑ i, φi i x := by
      funext x
      by_cases hx : x ∈ tsupport φ
      · have h1 := ρ.sum_eq_one hx
        rw [finsum_eq_sum_of_fintype] at h1
        simp only [hφi, ← Finset.sum_mul, h1, one_mul]
      · simp [hφi, image_eq_zero_of_notMem_tsupport hx]
    have htest : ∀ x, testDeriv φ α x = ∑ i, testDeriv (φi i) α x := fun x => by
      simp only [testDeriv]
      rw [hφsum, iteratedFDeriv_fun_sum_apply fun i _ => (hφis i).contDiffAt.of_le
        (by exact_mod_cast le_top)]
      simp only [sum_apply]
    have hz1 : ∀ i (s : Set (EuclideanSpace ℝ (Fin n))), tsupport (φi i) ⊆ s →
        ∫ x in s, u x * testDeriv (φi i) α x = ∫ x, u x * testDeriv (φi i) α x := fun i s hs' =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [testDeriv_eq_zero α fun h => hx (hs' h), mul_zero]
    have hz2 : ∀ i (s : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ),
        tsupport (φi i) ⊆ s → ∫ x in s, g x * φi i x = ∫ x, g x * φi i x := fun i s g hs' =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs' h), mul_zero]
    have piece : ∀ i, ∫ x in V, u x * testDeriv (φi i) α x =
        (-1) ^ (k : ℕ) * ∫ x in V, D k α x * φi i x := by
      intro i
      have e := (hDi i k α).1.2.2 (φi i) (hφis i) (hφic i) (hφiN i)
      change ∫ x in N i, u x * testDeriv (φi i) α x = _ at e
      rw [hz1 i V (hφiV i), ← hz1 i (N i) (hφiN i), e, hz2 i (N i) _ (hφiN i),
        hz2 i V _ (hφiV i)]
      congr 1
      refine integral_congr_ae ((hae i k α).mono fun x hx => ?_)
      by_cases hxi : x ∈ N i
      · simp only [hx hxi]
      · simp only [image_eq_zero_of_notMem_tsupport fun h => hxi (hφiN i h), mul_zero]
    change ∫ x in V, u x * testDeriv φ α x = (-1) ^ (k : ℕ) * ∫ x in V, D k α x * φ x
    simp only [htest, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ =>
      (integrable_mul_testDeriv hlocu (hφis i) (hφic i) (hφiV i) α).integrableOn]
    conv_rhs => rw [hφsum]
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ =>
      (integrable_mul_test (hlocD k α) (hφis i) (hφic i) (hφiV i)).integrableOn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => piece i
  · -- `D^α u ∈ L^q(V)`
    have hV' : V ⊆ ⋃ x ∈ t, N x := hVK.trans hKt
    refine MemLp.mono_measure (Measure.restrict_mono hV' le_rfl) ?_
    refine memLp_restrict_biUnion t N fun x hx => ?_
    refine (hDi ⟨x, hx⟩ k α).2.ae_eq ?_
    exact (ae_restrict_iff' (hNi ⟨x, hx⟩).measurableSet).2
      ((hae ⟨x, hx⟩ k α).mono fun y hy hyi => (hy hyi).symm)

end MongeAmpere

end
