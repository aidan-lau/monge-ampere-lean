/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.ClassD
public import Mathlib.Analysis.Convex.Measure

/-!
# Volumes of sections under graph convergence (Savin (5.3) in the limit)

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §5, p. 17: the limit of a sequence in `D^σ_μ` keeps
(5.3).

If `u_j → u` in the sense of Definition 2.3 (`GraphTendsto`), then

* `ClassD_volume_sect_le_of_forall`: `|S_h(u_j)| ≤ V` for all `j` gives `|S_h(u)| ≤ V` (inner
  regularity of the open set `S_h(u)`, uniform convergence on its compact subsets);
* `ClassD_le_volume_sect_of_forall`: `V ≤ |S_{h₁}(u_j)|` for all `j` and `h₁ < h₂` give
  `V ≤ |S_{h₂}(u)|`: for large `j`, `S_{h₁}(u_j)` lies in a thin closed thickening of the
  projection `K` of `Ū ∩ {t ≤ (h₁ + h₂)/2}`, and `K ⊆ S_{h₂}(u) ∪ ∂Ω` with `|∂Ω| = 0`.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ} {Ω : ℕ → Set (Ep m)} {u : ℕ → Ep m → ℝ} {Ω' : Set (Ep m)} {u' : Ep m → ℝ}

/-- Upper volume bounds of sections pass to the limit. -/
theorem ClassD_volume_sect_le_of_forall {M : ℝ} (hΩo : ∀ k, IsOpen (Ω k))
    (hΩc : ∀ k, Convex ℝ (Ω k)) (hΩne : ∀ k, (Ω k).Nonempty)
    (hΩb : ∀ k, Bornology.IsBounded (Ω k)) (hΩ'o : IsOpen Ω') (hΩ'c : Convex ℝ Ω')
    (hΩ'ne : Ω'.Nonempty) (hΩ'b : Bornology.IsBounded Ω') (hu : ∀ k, ConvexOn ℝ (Ω k) (u k))
    (hu' : ConvexOn ℝ Ω' u') (hM : ∀ k, ∀ x ∈ Ω k, |u k x| ≤ M) (hG : GraphTendsto Ω u Ω' u')
    {h : ℝ} {V : ℝ≥0∞} (hV : ∀ j, volume (sect (Ω j) (u j) h) ≤ V) :
    volume (sect Ω' u' h) ≤ V := by
  by_contra hcon
  push Not at hcon
  obtain ⟨K, hKS, hK, hVK⟩ := (isOpen_sect hΩ'o hu' h).exists_lt_isCompact hcon
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · rw [hKe, measure_empty] at hVK
    exact (not_lt.2 bot_le) hVK
  have hKΩ : K ⊆ Ω' := hKS.trans (sect_subset _ _ _)
  have hcont : ContinuousOn u' K := (hu'.continuousOn hΩ'o).mono hKΩ
  obtain ⟨x₀, hx₀K, hmax⟩ := hK.exists_isMaxOn hKne hcont
  set c := u' x₀
  have hch : c < h := (hKS hx₀K).2
  have hsub := eventually_subset_of_graphTendsto hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b hG hK hKΩ
  have hunif := tendstoUniformlyOn_of_graphTendsto hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b hu hu'
    hM hG hK hKΩ
  have hε : 0 < h - c := sub_pos.2 hch
  obtain ⟨j, hj1, hj2⟩ := (hsub.and (Metric.tendstoUniformlyOn_iff.1 hunif (h - c) hε)).exists
  have hKj : K ⊆ sect (Ω j) (u j) h := fun x hx => by
    refine ⟨hj1 hx, ?_⟩
    have h1 := hj2 x hx
    rw [Real.dist_eq] at h1
    have h2 : u' x ≤ c := hmax hx
    have h3 := (abs_lt.1 h1).1
    linarith
  exact (not_lt.2 ((measure_mono hKj).trans (hV j))) hVK

/-- Lower volume bounds of sections pass to the limit, at a slightly larger height. -/
theorem ClassD_le_volume_sect_of_forall {R : ℝ} (hΩ'o : IsOpen Ω') (hΩ'c : Convex ℝ Ω')
    (hΩ'R : Ω' ⊆ closedBall 0 R) (hu' : ConvexOn ℝ Ω' u') (hnn : ∀ x ∈ Ω', 0 ≤ u' x)
    (hG : GraphTendsto Ω u Ω' u') {h₁ h₂ : ℝ} (h12 : h₁ < h₂) {V : ℝ≥0∞}
    (hV : ∀ j, V ≤ volume (sect (Ω j) (u j) h₁)) : V ≤ volume (sect Ω' u' h₂) := by
  set h₃ := (h₁ + h₂) / 2 with hh₃
  set T := closure (upperGraph Ω' u') ∩ {p : Ep m × ℝ | p.2 ≤ h₃} with hT
  have hTsub : T ⊆ closedBall (0 : Ep m) R ×ˢ Icc 0 h₃ := by
    intro p hp
    refine ⟨?_, ?_, hp.2⟩
    · exact closure_minimal hΩ'R isClosed_closedBall
        (fst_mem_closure_of_mem_closure_upperGraph hp.1)
    · have hcl : closure (upperGraph Ω' u') ⊆ {p : Ep m × ℝ | 0 ≤ p.2} :=
        closure_minimal (fun q hq => (hnn q.1 hq.1).trans hq.2)
          (isClosed_le continuous_const continuous_snd)
      exact hcl hp.1
  have hTc : IsCompact T :=
    (isCompact_closedBall _ _ |>.prod isCompact_Icc).of_isClosed_subset
      (isClosed_closure.inter (isClosed_le continuous_snd continuous_const)) hTsub
  set K := Prod.fst '' T with hK
  have hKc : IsCompact K := hTc.image continuous_fst
  -- `|K| ≤ |S_{h₂}(u)|`
  have hKS : volume K ≤ volume (sect Ω' u' h₂) := by
    have hsub : K ⊆ sect Ω' u' h₂ ∪ frontier Ω' := by
      rintro x ⟨p, hp, rfl⟩
      have hcl := fst_mem_closure_of_mem_closure_upperGraph hp.1
      by_cases hx : p.1 ∈ Ω'
      · left
        refine ⟨hx, ?_⟩
        have := le_of_mem_closure_upperGraph hp.1 hx ((hu'.continuousOn hΩ'o) _ hx)
        have h2 : p.2 ≤ h₃ := hp.2
        linarith
      · right
        rw [hΩ'o.frontier_eq]
        exact ⟨hcl, hx⟩
    calc volume K ≤ volume (sect Ω' u' h₂ ∪ frontier Ω') := measure_mono hsub
      _ ≤ volume (sect Ω' u' h₂) + volume (frontier Ω') := measure_union_le _ _
      _ = volume (sect Ω' u' h₂) := by rw [hΩ'c.addHaar_frontier (μ := volume), add_zero]
  refine le_trans ?_ hKS
  by_contra hcon
  push Not at hcon
  have htend := tendsto_measure_cthickening_of_isCompact (μ := volume) hKc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((tendsto_order.1 htend).2 V hcon)
  set δ := ε / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hδε : volume (cthickening δ K) < V := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδpos]; linarith)
  set η := min δ (h₃ - h₁) with hη
  have hηpos : 0 < η := lt_min hδpos (by linarith)
  have hev : ∀ᶠ j in atTop, hausdorffEDist (closure (upperGraph (Ω j) (u j)))
      (closure (upperGraph Ω' u')) < ENNReal.ofReal η :=
    (tendsto_order.1 hG).2 _ (ENNReal.ofReal_pos.2 hηpos)
  obtain ⟨j, hj⟩ := hev.exists
  have hsub : sect (Ω j) (u j) h₁ ⊆ cthickening δ K := by
    intro x hx
    have hmem : (x, h₁) ∈ closure (upperGraph (Ω j) (u j)) := subset_closure ⟨hx.1, hx.2.le⟩
    obtain ⟨q, hq, hdist⟩ := exists_edist_lt_of_hausdorffEDist_lt hmem hj
    rw [Prod.edist_eq, max_lt_iff] at hdist
    obtain ⟨hd1, hd2⟩ := hdist
    rw [edist_lt_ofReal, Real.dist_eq] at hd2
    have hq2 : q.2 ≤ h₃ := by
      have := (abs_lt.1 hd2).1
      have : η ≤ h₃ - h₁ := min_le_right _ _
      linarith
    refine mem_cthickening_of_edist_le x q.1 δ K ⟨q, ⟨hq, hq2⟩, rfl⟩ ?_
    exact hd1.le.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  exact (not_lt.2 ((hV j).trans (measure_mono hsub))) hδε

end MongeAmpere.LocalizationClass

end
