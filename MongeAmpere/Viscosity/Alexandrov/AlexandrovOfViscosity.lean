/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Viscosity.Alexandrov.RelativeSubdifferential
public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
import MongeAmpere.Viscosity.Alexandrov.BallVolumeBounds
import MongeAmpere.Viscosity.Alexandrov.MeasureSemicontinuity
import MongeAmpere.AlexandrovMeasure.SubgradientImage
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Lemma 3(b), (c): viscosity bounds imply Alexandrov bounds

Lemma 3(b) (`w2p:lem:3.b`) and Lemma 3(c) (`w2p:lem:3.c`): for `u` convex on the convex domain `U`,
`det D²u ≤ Lam` in the viscosity sense implies `MA_u ≤ Lam`, and `det D²u ≥ lam` in the viscosity
sense implies `MA_u ≥ lam`.

The ball estimates are Step 1 of each proof (`w2p:lem3:b1`, `w2p:lem3:c1`, in
`Viscosity/Alexandrov/BallVolumeBounds.lean`). The source passes from balls to Borel sets by a
Vitali covering, the absolute continuity of `MA_u`, the Radon–Nikodym theorem and the Lebesgue
density theorem (Steps 2, 3 of (b), `w2p:lem3:b2`, `w2p:lem3:b3`; Step 2 of (c), `w2p:lem3:c2`, with
outer regularity). Here the passage is made in one step by the Besicovitch covering theorem in the
form `VitaliFamily.measure_le_of_frequently_le` (a measure `ρ ≪ μ` with `ρ(B) ≤ ν(B)` on arbitrarily
small closed balls `B` centred at every point of `s` satisfies `ρ(s) ≤ ν(s)`), applied to the Vitali
family of closed balls of the finite measure `MA_u` restricted to a compact set (for (b)) or of
Lebesgue measure (for (c)); this replaces (F5), (F6) and the Radon–Nikodym theorem, and needs no
absolute continuity for (b).

(F7) enters through the hypothesis `hF7`, the public statement of
`MongeAmpere.existsUnique_smooth_dirichlet` verbatim.

## Main results

* `mAMeasureLE_of_detHessianLE`: Lemma 3(b).
* `mAMeasureGE_of_detHessianGE`: Lemma 3(c).
-/

public section

namespace MongeAmpere

open Set Filter Topology Metric MeasureTheory
open scoped InnerProductSpace ENNReal NNReal ContDiff

variable {n : ℕ}

private theorem iInter_ball_eq_closedBall (x : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    (⋂ k : ℕ, ball x (r + r / ((k : ℝ) + 1))) = closedBall x r := by
  ext y
  simp only [mem_iInter, mem_ball, mem_closedBall]
  constructor
  · intro h
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hε hr)
    have h1 : r / ((k : ℝ) + 1) < ε := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hk1]
      rw [div_lt_div_iff₀ hk1 hr, one_mul] at hk
      linarith
    linarith [h k]
  · intro h k
    have : 0 < r / ((k : ℝ) + 1) := by positivity
    linarith

/-- **Lemma 3(b)** (`w2p:lem:3.b`): let `u` be convex on the convex domain `U` (open), `Lam > 0`
and `det D²u ≤ Lam` in `U` in the viscosity sense. Then `MA_u ≤ Lam` in `U`; in particular
`|∂u(B)| ≤ Lam |B|` for every ball `B ⊆ U`. -/
theorem mAMeasureLE_of_detHessianLE [NeZero n]
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {Lam : ℝ}
    (hUo : IsOpen U) (hu : ConvexOn ℝ U u) (hLam : 0 < Lam) (hLE : DetHessianLE U u Lam) :
    MAMeasureLE U u Lam ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ), ball x₀ r ⊆ U →
      volume (subgradientImage U u (ball x₀ r)) ≤ ENNReal.ofReal Lam * volume (ball x₀ r) := by
  have hmain : MAMeasureLE U u Lam := by
    intro E hE hEU
    rcases U.eq_empty_or_nonempty with hU0 | hUne
    · have : E = ∅ := eq_empty_of_subset_empty (hU0 ▸ hEU)
      subst this
      simp [subgradientImage]
    obtain ⟨μ, hμ, hμfin⟩ := exists_alexandrovMeasure_w2p hUo hUne hu
    obtain ⟨K, hKm, hKc, hKU, hKint⟩ := exists_compact_exhaustion_of_isOpen hUo
    rw [← hμ E hE]
    -- `μ (E ∩ interior K_i) ≤ Lam |E|` for every `i`
    have hi : ∀ i, μ (E ∩ interior (K i)) ≤ ENNReal.ofReal Lam * volume E := by
      intro i
      set ρ := μ.restrict (K i) with hρ
      have : IsFiniteMeasure ρ :=
        ⟨by rw [hρ, Measure.restrict_apply_univ]; exact hμfin _ (hKU i) (hKc i)⟩
      set s := E ∩ interior (K i) with hs
      have hsm : MeasurableSet s := hE.inter isOpen_interior.measurableSet
      have key := (Besicovitch.vitaliFamily ρ).measure_le_of_frequently_le
        (ρ := ρ) ((Real.toNNReal Lam) • volume) Measure.AbsolutelyContinuous.rfl s ?_
      · rw [hρ, Measure.restrict_apply hsm, inter_eq_left.2
          (inter_subset_right.trans interior_subset)] at key
        refine key.trans ?_
        rw [smul_apply, ENNReal.smul_def, smul_eq_mul]
        exact mul_le_mul_right (measure_mono inter_subset_left) _
      intro x hx
      rw [VitaliFamily.frequently_filterAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδK⟩ := Metric.isOpen_iff.1 isOpen_interior x hx.2
      set r := min ε δ / 4 with hr
      have hr0 : 0 < r := by positivity
      have hrε : r ≤ ε := by rw [hr]; linarith [min_le_left ε δ, lt_min hε hδ]
      have h2r : 2 * r < δ := by rw [hr]; linarith [min_le_right ε δ, lt_min hε hδ]
      refine ⟨closedBall x r, ⟨r, hr0, rfl⟩, closedBall_subset_closedBall hrε, ?_⟩
      set sk : ℕ → ℝ := fun k => r + r / ((k : ℝ) + 1) with hsk
      have hsk1 : ∀ k, r < sk k ∧ sk k ≤ 2 * r := by
        intro k
        have h1 : 0 < r / ((k : ℝ) + 1) := by positivity
        have h2 : r / ((k : ℝ) + 1) ≤ r := div_le_self hr0.le (by linarith [k.cast_nonneg (α := ℝ)])
        exact ⟨by simp only [hsk]; linarith, by simp only [hsk]; linarith⟩
      have hball : ∀ k, closedBall x (sk k) ⊆ U := fun k =>
        (closedBall_subset_ball (by linarith [(hsk1 k).2])).trans
          (hδK.trans (interior_subset.trans (hKU i)))
      have hcb : ρ (closedBall x r) ≤ μ (closedBall x r) := Measure.restrict_apply_le _ _
      refine hcb.trans ?_
      rw [hμ _ measurableSet_closedBall]
      have hanti : Antitone fun k => ball x (sk k) := by
        intro a b hab
        refine ball_subset_ball ?_
        simp only [hsk]
        have : (a : ℝ) ≤ b := by exact_mod_cast hab
        have : r / ((b : ℝ) + 1) ≤ r / ((a : ℝ) + 1) := by gcongr
        linarith
      have hinter := hanti.measure_iInter (μ := volume)
        (fun k => measurableSet_ball.nullMeasurableSet) ⟨0, measure_ball_lt_top.ne⟩
      rw [iInter_ball_eq_closedBall x hr0] at hinter
      rw [smul_apply, ENNReal.smul_def, smul_eq_mul, hinter,
        ENNReal.mul_iInf_of_ne (by simpa using hLam) ENNReal.coe_ne_top]
      refine le_iInf fun k => ?_
      have h1 := volume_subgradientImage_ball_le hF7 hUo hu hLam hLE (hr0.trans (hsk1 k).1)
        (hball k)
      refine (measure_mono (subgradientImage_mono
        (closedBall_subset_ball (hsk1 k).1))).trans (h1.trans_eq ?_)
      rfl
    -- exhaustion
    have hmono : Monotone fun i => E ∩ interior (K i) :=
      fun a b hab => inter_subset_inter_right _ (interior_mono (hKm hab))
    have hunion : (⋃ i, E ∩ interior (K i)) = E := by
      refine Subset.antisymm (iUnion_subset fun i => inter_subset_left) fun x hx => ?_
      obtain ⟨i, hi⟩ := hKint x (hEU hx)
      exact mem_iUnion.2 ⟨i, hx, hi⟩
    rw [← hunion, hmono.measure_iUnion]
    exact iSup_le fun i => (hi i).trans (by rw [hunion])
  refine ⟨hmain, fun x₀ r hB => hmain _ measurableSet_ball hB⟩

/-- **Lemma 3(c)** (`w2p:lem:3.c`): let `u` be convex on the convex domain `U` (open), `lam > 0`
and `det D²u ≥ lam` in `U` in the viscosity sense. Then `MA_u ≥ lam` in `U`. -/
theorem mAMeasureGE_of_detHessianGE [NeZero n]
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ}
    (hUo : IsOpen U) (hu : ConvexOn ℝ U u) (hlam : 0 < lam) (hGE : DetHessianGE U u lam) :
    MAMeasureGE U u lam := by
  intro E hE hEU
  rcases U.eq_empty_or_nonempty with hU0 | hUne
  · have : E = ∅ := eq_empty_of_subset_empty (hU0 ▸ hEU)
    subst this
    simp
  obtain ⟨μ, hμ, hμfin⟩ := exists_alexandrovMeasure_w2p hUo hUne hu
  obtain ⟨K, hKm, hKc, hKU, hKint⟩ := exists_compact_exhaustion_of_isOpen hUo
  rw [← hμ E hE]
  have hi : ∀ i, ENNReal.ofReal lam * volume (E ∩ interior (K i)) ≤ μ E := by
    intro i
    set ν := μ.restrict (K i) with hν
    have : IsFiniteMeasure ν :=
      ⟨by rw [hν, Measure.restrict_apply_univ]; exact hμfin _ (hKU i) (hKc i)⟩
    set s := E ∩ interior (K i) with hs
    have hsm : MeasurableSet s := hE.inter isOpen_interior.measurableSet
    have key := (Besicovitch.vitaliFamily
      (volume : Measure (EuclideanSpace ℝ (Fin n)))).measure_le_of_frequently_le
      (ρ := (Real.toNNReal lam) • volume) ν (Measure.AbsolutelyContinuous.rfl.smul_left _) s ?_
    · rw [smul_apply, ENNReal.smul_def, smul_eq_mul] at key
      refine key.trans ?_
      rw [hν, Measure.restrict_apply hsm]
      exact measure_mono (inter_subset_left.trans inter_subset_left)
    intro x hx
    rw [VitaliFamily.frequently_filterAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδK⟩ := Metric.isOpen_iff.1 isOpen_interior x hx.2
    set r := min ε δ / 2 with hr
    have hr0 : 0 < r := by positivity
    have hrε : r ≤ ε := by rw [hr]; linarith [min_le_left ε δ, lt_min hε hδ]
    have hrδ : r < δ := by rw [hr]; linarith [min_le_right ε δ, lt_min hε hδ]
    refine ⟨closedBall x r, ⟨r, hr0, rfl⟩, closedBall_subset_closedBall hrε, ?_⟩
    have hcbK : closedBall x r ⊆ K i :=
      (closedBall_subset_ball hrδ).trans (hδK.trans interior_subset)
    have h1 := le_volume_subgradientImage_ball hF7 hUo hu hlam hGE hr0 (hcbK.trans (hKU i))
    rw [hν, Measure.restrict_apply measurableSet_closedBall, inter_eq_left.2 hcbK,
      hμ _ measurableSet_closedBall, smul_apply, ENNReal.smul_def, smul_eq_mul,
      Measure.addHaar_closedBall_eq_addHaar_ball]
    exact h1.trans (measure_mono (subgradientImage_mono ball_subset_closedBall))
  have hmono : Monotone fun i => E ∩ interior (K i) :=
    fun a b hab => inter_subset_inter_right _ (interior_mono (hKm hab))
  have hunion : (⋃ i, E ∩ interior (K i)) = E := by
    refine Subset.antisymm (iUnion_subset fun i => inter_subset_left) fun x hx => ?_
    obtain ⟨i, hi⟩ := hKint x (hEU hx)
    exact mem_iUnion.2 ⟨i, hx, hi⟩
  conv_lhs => rw [← hunion, hmono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le hi

end MongeAmpere

end
