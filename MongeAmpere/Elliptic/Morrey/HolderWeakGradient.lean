/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
import MongeAmpere.Elliptic.Morrey.LocalRepresentative
import Mathlib.Topology.Separation.Regular
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Proof of `MongeAmpere.exists_holder_weak_gradient_of_w2p_loc`

This module proves the public statement `MongeAmpere.exists_holder_weak_gradient_of_w2p_loc`
(stated in `MongeAmpere.Statements.Classical.ExistsHolderWeakGradientOfW2pLoc`),
in namespace `MongeAmpere`.
It does not import the statement module.
-/

public section

namespace MongeAmpere

open Set Filter Topology MeasureTheory
open scoped ContDiff

/-- (F11) (`w2p:F:morrey`): for `v ∈ W^{2,p}_loc(U)` with `p > m`, the weak gradient `∇v` has a
representative that is `(1 - m/p)`-Hölder on every compact subset of `U`. The local
representatives given by Morrey's embedding on relatively compact open subsets of `U`
(`exists_local_holder_rep`) agree on overlaps (`eqOn_of_hasWeakDerivOn`) and glue to `G`. -/
theorem Proofs.exists_holder_weak_gradient_of_w2p_loc {m : ℕ} [NeZero m]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {v : EuclideanSpace ℝ (Fin m) → ℝ} {p : ℝ} (hp : (m : ℝ) < p)
    (hv : ∀ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V → IsCompact (closure V) →
      closure V ⊆ U → ∃ C : ℝ, MongeAmpere.HasW2qBound V v p C) :
    ∃ G : Fin m → EuclideanSpace ℝ (Fin m) → ℝ,
      (∀ i, MongeAmpere.HasWeakDerivOn U v ![i] (G i)) ∧
      ∀ K ⊆ U, IsCompact K → ∃ C : ℝ, ∀ i, ∀ x ∈ K, ∀ y ∈ K,
        |G i x - G i y| ≤ C * dist x y ^ (1 - (m : ℝ) / p) := by
  have hloc : ∀ V : Set (EuclideanSpace ℝ (Fin m)),
      (IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ U) → ∀ i : Fin m,
        ∃ W : EuclideanSpace ℝ (Fin m) → ℝ, ContinuousOn W V ∧
          MongeAmpere.HasWeakDerivOn V v ![i] W ∧
          ∀ K ⊆ V, IsCompact K → ∃ C' : ℝ, ∀ x ∈ K, ∀ y ∈ K,
            |W x - W y| ≤ C' * dist x y ^ (1 - (m : ℝ) / p) := by
    rintro V ⟨hVo, hVc, hVU⟩ i
    obtain ⟨C, hC⟩ := hv V hVo hVc hVU
    exact exists_local_holder_rep hVo
      ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne hp hC i
  choose! Wsel hWc hWd hWh using hloc
  have hnbhd : ∀ K ⊆ U, IsCompact K → ∃ V : Set (EuclideanSpace ℝ (Fin m)),
      (IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ U) ∧ K ⊆ V := by
    intro K hKU hK
    obtain ⟨V, hVo, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
    exact ⟨V, ⟨hVo, hVc, hVU⟩, hKV⟩
  have hpt : ∀ x ∈ U, ∃ V : Set (EuclideanSpace ℝ (Fin m)),
      (IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ U) ∧ x ∈ V := fun x hx => by
    obtain ⟨V, hV, hxV⟩ := hnbhd {x} (singleton_subset_iff.2 hx) isCompact_singleton
    exact ⟨V, hV, hxV rfl⟩
  choose! Vx hVx hxVx using hpt
  set G : Fin m → EuclideanSpace ℝ (Fin m) → ℝ := fun i x => Wsel (Vx x) i x with hGdef
  have hGeq : ∀ V : Set (EuclideanSpace ℝ (Fin m)),
      (IsOpen V ∧ IsCompact (closure V) ∧ closure V ⊆ U) → ∀ i, EqOn (G i) (Wsel V i) V := by
    intro V hV i x hxV
    have hxU : x ∈ U := hV.2.2 (subset_closure hxV)
    exact eqOn_of_hasWeakDerivOn (hVx x hxU).1 hV.1 (hWd _ (hVx x hxU) i) (hWd V hV i)
      (hWc _ (hVx x hxU) i) (hWc V hV i) ⟨hxVx x hxU, hxV⟩
  have hGc : ∀ i, ContinuousOn (G i) U := by
    intro i x hxU
    have hV := hVx x hxU
    have hev : Wsel (Vx x) i =ᶠ[𝓝 x] G i :=
      eventuallyEq_of_mem (hV.1.mem_nhds (hxVx x hxU)) fun y hy => (hGeq _ hV i hy).symm
    exact (((hWc _ hV i).continuousAt (hV.1.mem_nhds (hxVx x hxU))).congr hev).continuousWithinAt
  refine ⟨G, fun i => ⟨?_, (hGc i).locallyIntegrableOn hU.measurableSet, ?_⟩, ?_⟩
  · intro x hxU
    have hV := hVx x hxU
    have h := (hWd _ hV i).1 x (hxVx x hxU)
    rw [hV.1.nhdsWithin_eq (hxVx x hxU)] at h
    exact h.filter_mono nhdsWithin_le_nhds
  · intro φ hφ hc hs
    obtain ⟨V, hV, hKV⟩ := hnbhd _ hs hc.isCompact
    have hVU : V ⊆ U := subset_closure.trans hV.2.2
    have h := (hWd V hV i).2.2 φ hφ hc hKV
    have e1 : ∫ x in U, v x *
          iteratedFDeriv ℝ 1 φ x (fun l => EuclideanSpace.single (![i] l) (1 : ℝ)) =
        ∫ x in V, v x *
          iteratedFDeriv ℝ 1 φ x (fun l => EuclideanSpace.single (![i] l) (1 : ℝ)) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU
        fun x hx => ?_
      have hx' : x ∉ tsupport φ := fun h => hx.2 (hKV h)
      rw [iteratedFDeriv_one_apply, fderiv_of_notMem_tsupport ℝ hx']
      simp
    have e2 : ∫ x in U, G i x * φ x = ∫ x in V, Wsel V i x * φ x := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hVU fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hKV h)), mul_zero]]
      exact setIntegral_congr_fun hV.1.measurableSet fun x hx => by simp only [hGeq V hV i hx]
    rw [e1, e2, h]
  · intro K hKU hK
    obtain ⟨V, hV, hKV⟩ := hnbhd K hKU hK
    choose C hC using fun i => hWh V hV i K hKV hK
    refine ⟨∑ i, |C i|, fun i x hx y hy => ?_⟩
    rw [hGeq V hV i (hKV hx), hGeq V hV i (hKV hy)]
    refine (hC i x hx y hy).trans ?_
    gcongr
    exact (le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i))

end MongeAmpere

end
