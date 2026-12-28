/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Viscosity.Alexandrov.RelativeSubdifferential
public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
import MongeAmpere.Viscosity.ConstantBounds
import MongeAmpere.Viscosity.Alexandrov.ViscosityOfAlexandrov
import MongeAmpere.Viscosity.Alexandrov.AlexandrovOfViscosity
import MongeAmpere.Viscosity.Alexandrov.MeasureSemicontinuity
import MongeAmpere.AlexandrovMeasure.SubgradientImage
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Lemma 3(d): viscosity and weak solutions coincide

Lemma 3(d) (`w2p:lem:3.d`, proof `w2p:lem3:d`): for `u` convex on the convex domain `U` and
`f : U → (0, ∞)` continuous, `u` is a viscosity solution of `det D²u = f` ((S1) and (S2),
`DetHessianGEFun`, `DetHessianLEFun`) if and only if it is a weak solution (`IsWeakMASolution`,
Definition 0.2).

The proof is the source's: on a small ball `B ∋ x₀` with `|f - f(x₀)| ≤ η`, Lemma A(d) and
Lemma 3(b), (c) give `(f(x₀) - η)|E| ≤ MA_u(E) ≤ (f(x₀) + η)|E|`; conversely, Lemma 3(a) on `B`
gives the viscosity inequalities up to `η`. The source identifies the density of `MA_u` by the
Radon–Nikodym theorem; here the comparison of `MA_u` with `f dx` is made directly by the
Besicovitch covering theorem (`VitaliFamily.measure_le_of_frequently_le`), as in
`Viscosity/Alexandrov/AlexandrovOfViscosity.lean`.

(F7) enters through the hypothesis `hF7`, the public statement of
`MongeAmpere.existsUnique_smooth_dirichlet` verbatim.

## Main results

* `detHessianFun_iff_isWeakMASolution`: Lemma 3(d).
-/

public section

namespace MongeAmpere

open Set Filter Topology Metric MeasureTheory
open scoped InnerProductSpace ENNReal NNReal ContDiff

variable {n : ℕ}

/-- Two-sided local bounds for `MA_u` on small closed balls (Lemma A(d) with Lemma 3(b), (c)). -/
private theorem local_bounds [NeZero n]
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    {U : Set (EuclideanSpace ℝ (Fin n))} {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hUo : IsOpen U) (hu : ConvexOn ℝ U u) (hf : ContinuousOn f U) (hfpos : ∀ x ∈ U, 0 < f x)
    (hGE : MongeAmpere.DetHessianGEFun U u f) (hLE : MongeAmpere.DetHessianLEFun U u f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ball x δ ⊆ U ∧ (∀ y ∈ ball x δ, |f y - f x| ≤ η) ∧ ∀ r, 0 < r → r < δ →
      volume (subgradientImage U u (closedBall x r)) ≤
          ENNReal.ofReal (f x + η) * volume (closedBall x r) ∧
        ENNReal.ofReal (f x - η) * volume (closedBall x r) ≤
          volume (subgradientImage U u (closedBall x r)) := by
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (hUo.mem_nhds hx)) η hη
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.isOpen_iff.1 hUo x hx
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (ball_subset_ball (min_le_right _ _)).trans h2, ?_, ?_⟩
  · intro y hy
    have := h1 (lt_of_lt_of_le (mem_ball.1 hy) (min_le_left _ _))
    rw [Real.dist_eq] at this
    exact this.le
  set δ := min δ₁ δ₂
  have hBU : ball x δ ⊆ U := (ball_subset_ball (min_le_right _ _)).trans h2
  have hfB : ∀ y ∈ ball x δ, |f y - f x| ≤ η := by
    intro y hy
    have := h1 (lt_of_lt_of_le (mem_ball.1 hy) (min_le_left _ _))
    rw [Real.dist_eq] at this
    exact this.le
  have huB : ConvexOn ℝ (ball x δ) u := hu.subset hBU (convex_ball _ _)
  intro r hr hrδ
  have hcb : closedBall x r ⊆ ball x δ := closedBall_subset_ball hrδ
  rw [← subgradientImage_restrict hu isOpen_ball hBU hcb]
  constructor
  · have hLEB : DetHessianLE (ball x δ) u (f x + η) :=
      detHessianLE_of_detHessianLEFun (U := ball x δ)
        (fun y hy φ hφ hc hmin =>
          hLE y (hBU hy) φ hφ hc ((hmin.isLocalMin (isOpen_ball.mem_nhds hy)).isLocalMinOn U))
        (fun y hy => by linarith [(abs_le.1 (hfB y hy)).2])
    exact (mAMeasureLE_of_detHessianLE hF7 isOpen_ball huB (by linarith [hfpos x hx]) hLEB).1
      _ measurableSet_closedBall hcb
  · by_cases h0 : f x - η ≤ 0
    · rw [ENNReal.ofReal_of_nonpos h0, zero_mul]
      exact zero_le
    have hGEB : DetHessianGE (ball x δ) u (f x - η) :=
      detHessianGE_of_detHessianGEFun (U := ball x δ)
        (fun y hy φ hφ hmax =>
          hGE y (hBU hy) φ hφ ((hmax.isLocalMax (isOpen_ball.mem_nhds hy)).isLocalMaxOn U))
        (fun y hy => by linarith [(abs_le.1 (hfB y hy)).1])
    exact mAMeasureGE_of_detHessianGE hF7 isOpen_ball huB (by linarith) hGEB
      _ measurableSet_closedBall hcb

private theorem le_of_forall_le_add_ofReal {a b V : ℝ≥0∞} (hV : V ≠ (⊤ : ℝ≥0∞))
    (h : ∀ k : ℕ, a ≤ b + ENNReal.ofReal (2 * (1 / ((k : ℝ) + 1))) * V) : a ≤ b := by
  have h0 : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
  have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal (2 * (1 / ((k : ℝ) + 1))) * V) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h0) (Or.inr hV)
    simpa using this
  have h2 := (tendsto_const_nhds (x := b)).add h1
  rw [add_zero] at h2
  exact ge_of_tendsto' h2 h

/-- **Lemma 3(d)** (`w2p:lem:3.d`): let `u` be convex on the convex domain `U` (open) and
`f : U → (0, ∞)` continuous. Then `u` is a viscosity solution of `det D²u = f` in `U` ((S1) and
(S2)) if and only if it is a weak solution (`MA_u = f dx` on Borel subsets of `U`). -/
theorem detHessianFun_iff_isWeakMASolution [NeZero n]
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    {U : Set (EuclideanSpace ℝ (Fin n))} {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hUo : IsOpen U) (hu : ConvexOn ℝ U u) (hf : ContinuousOn f U) (hfpos : ∀ x ∈ U, 0 < f x) :
    (MongeAmpere.DetHessianGEFun U u f ∧
    MongeAmpere.DetHessianLEFun U u f) ↔ IsWeakMASolution U u f := by
  constructor
  · rintro ⟨hGE, hLE⟩ E hE hEU
    rcases U.eq_empty_or_nonempty with hU0 | hUne
    · have : E = ∅ := eq_empty_of_subset_empty (hU0 ▸ hEU)
      subst this
      simp
    obtain ⟨μ, hμ, hμfin⟩ := exists_alexandrovMeasure_w2p hUo hUne hu
    obtain ⟨K, hKm, hKc, hKU, hKint⟩ := exists_compact_exhaustion_of_isOpen hUo
    rw [← hμ E hE]
    have hi : ∀ i, μ (E ∩ interior (K i)) = ∫⁻ x in E ∩ interior (K i), ENNReal.ofReal (f x) := by
      intro i
      set s := E ∩ interior (K i) with hs
      have hsm : MeasurableSet s := hE.inter isOpen_interior.measurableSet
      have hsK : s ⊆ K i := inter_subset_right.trans interior_subset
      have hsfin : volume s ≠ (⊤ : ℝ≥0∞) := ((measure_mono hsK).trans_lt (hKc i).measure_lt_top).ne
      have hfin : IsFiniteMeasure (μ.restrict (K i)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hμfin _ (hKU i) (hKc i)⟩
      -- small balls around a point of `s`
      have hsmall : ∀ x ∈ s, ∀ η > 0, ∀ ε > (0 : ℝ), ∃ r > 0, r ≤ ε ∧ closedBall x r ⊆ K i ∧
          (∀ y ∈ closedBall x r, |f y - f x| ≤ η) ∧
          volume (subgradientImage U u (closedBall x r)) ≤
            ENNReal.ofReal (f x + η) * volume (closedBall x r) ∧
          ENNReal.ofReal (f x - η) * volume (closedBall x r) ≤
            volume (subgradientImage U u (closedBall x r)) := by
        intro x hx η hη ε hε
        obtain ⟨δ, hδ, -, hfδ, hb⟩ := local_bounds hF7 hUo hu hf hfpos hGE hLE (hKU i (hsK hx)) hη
        obtain ⟨δ', hδ', hδ'K⟩ := Metric.isOpen_iff.1 isOpen_interior x hx.2
        set r := min ε (min δ δ') / 2 with hr
        have hm : 0 < min ε (min δ δ') := lt_min hε (lt_min hδ hδ')
        have hr0 : 0 < r := by positivity
        have hrε : r ≤ ε := by rw [hr]; linarith [min_le_left ε (min δ δ')]
        have hrδ : r < δ := by
          rw [hr]; linarith [min_le_right ε (min δ δ'), min_le_left δ δ']
        have hrδ' : r < δ' := by
          rw [hr]; linarith [min_le_right ε (min δ δ'), min_le_right δ δ']
        exact ⟨r, hr0, hrε, (closedBall_subset_ball hrδ').trans (hδ'K.trans interior_subset),
          fun y hy => hfδ y (closedBall_subset_ball hrδ hy), hb r hr0 hrδ⟩
      apply le_antisymm
      · -- upper bound
        refine le_of_forall_le_add_ofReal hsfin fun k => ?_
        set η : ℝ := 1 / ((k : ℝ) + 1) with hη
        have hη0 : 0 < η := by positivity
        obtain ⟨C, hC⟩ := (hKc i).exists_bound_of_continuousOn (hf.mono (hKU i))
        set ν := (volume.restrict (K i)).withDensity (fun y => ENNReal.ofReal (f y + 2 * η))
        have hνfin : IsFiniteMeasure ν := by
          refine ⟨?_⟩
          rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
          calc ∫⁻ y in K i, ENNReal.ofReal (f y + 2 * η)
              ≤ ∫⁻ _ in K i, ENNReal.ofReal (C + 2 * η) :=
                setLIntegral_mono' (hKc i).measurableSet fun y hy =>
                  ENNReal.ofReal_le_ofReal (by
                    have := (abs_le.1 (by simpa [Real.norm_eq_abs] using hC y hy)).2
                    linarith)
            _ < (⊤ : ℝ≥0∞) := by
                rw [setLIntegral_const]
                exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hKc i).measure_lt_top
        have key := (Besicovitch.vitaliFamily (μ.restrict (K i))).measure_le_of_frequently_le
          (ρ := μ.restrict (K i)) ν Measure.AbsolutelyContinuous.rfl s ?_
        · rw [Measure.restrict_apply hsm, inter_eq_left.2 hsK, withDensity_apply _ hsm,
            Measure.restrict_restrict hsm, inter_eq_left.2 hsK] at key
          refine key.trans ?_
          calc ∫⁻ y in s, ENNReal.ofReal (f y + 2 * η)
              ≤ ∫⁻ y in s, (ENNReal.ofReal (f y) + ENNReal.ofReal (2 * η)) :=
                lintegral_mono fun y => ENNReal.ofReal_add_le
            _ = _ := by rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        intro x hx
        rw [VitaliFamily.frequently_filterAt_iff]
        intro ε hε
        obtain ⟨r, hr0, hrε, hrK, hfr, hup, -⟩ := hsmall x hx η hη0 ε hε
        refine ⟨closedBall x r, ⟨r, hr0, rfl⟩, closedBall_subset_closedBall hrε, ?_⟩
        rw [Measure.restrict_apply measurableSet_closedBall, inter_eq_left.2 hrK,
          hμ _ measurableSet_closedBall, withDensity_apply _ measurableSet_closedBall,
          Measure.restrict_restrict measurableSet_closedBall, inter_eq_left.2 hrK]
        refine hup.trans ?_
        rw [← setLIntegral_const]
        exact setLIntegral_mono' measurableSet_closedBall fun y hy =>
          ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hfr y hy)).1])
      · -- lower bound
        refine le_of_forall_le_add_ofReal hsfin fun k => ?_
        set η : ℝ := 1 / ((k : ℝ) + 1) with hη
        have hη0 : 0 < η := by positivity
        set ρ := volume.withDensity (fun y => ENNReal.ofReal (f y - 2 * η))
        have key := (Besicovitch.vitaliFamily
          (volume : Measure (EuclideanSpace ℝ (Fin n)))).measure_le_of_frequently_le
          (ρ := ρ) (μ.restrict (K i)) (withDensity_absolutelyContinuous _ _) s ?_
        · rw [withDensity_apply _ hsm, Measure.restrict_apply hsm, inter_eq_left.2 hsK] at key
          calc ∫⁻ y in s, ENNReal.ofReal (f y)
              ≤ ∫⁻ y in s, (ENNReal.ofReal (f y - 2 * η) + ENNReal.ofReal (2 * η)) :=
                lintegral_mono fun y => by
                  have := ENNReal.ofReal_add_le (p := f y - 2 * η) (q := 2 * η)
                  rwa [sub_add_cancel] at this
            _ = (∫⁻ y in s, ENNReal.ofReal (f y - 2 * η)) + ENNReal.ofReal (2 * η) * volume s := by
                rw [lintegral_add_right _ measurable_const, setLIntegral_const]
            _ ≤ _ := add_le_add key le_rfl
        intro x hx
        rw [VitaliFamily.frequently_filterAt_iff]
        intro ε hε
        obtain ⟨r, hr0, hrε, hrK, hfr, -, hlow⟩ := hsmall x hx η hη0 ε hε
        refine ⟨closedBall x r, ⟨r, hr0, rfl⟩, closedBall_subset_closedBall hrε, ?_⟩
        rw [Measure.restrict_apply measurableSet_closedBall, inter_eq_left.2 hrK,
          hμ _ measurableSet_closedBall, withDensity_apply _ measurableSet_closedBall]
        refine le_trans ?_ hlow
        rw [← setLIntegral_const]
        exact setLIntegral_mono' measurableSet_closedBall fun y hy =>
          ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hfr y hy)).2])
    -- exhaustion
    have hmono : Monotone fun i => E ∩ interior (K i) :=
      fun a b hab => inter_subset_inter_right _ (interior_mono (hKm hab))
    have hunion : (⋃ i, E ∩ interior (K i)) = E := by
      refine Subset.antisymm (iUnion_subset fun i => inter_subset_left) fun x hx => ?_
      obtain ⟨i, hi⟩ := hKint x (hEU hx)
      exact mem_iUnion.2 ⟨i, hx, hi⟩
    set ν0 := volume.withDensity (fun y => ENNReal.ofReal (f y))
    have hν0 : ∀ A, MeasurableSet A → ∫⁻ x in A, ENNReal.ofReal (f x) = ν0 A :=
      fun A hA => (withDensity_apply _ hA).symm
    rw [hν0 E hE, ← hunion, hmono.measure_iUnion, hmono.measure_iUnion]
    refine iSup_congr fun i => ?_
    rw [hi i, hν0 _ (hE.inter isOpen_interior.measurableSet)]
  · intro hW
    -- continuity of `f` gives balls on which `f` is almost constant
    have hloc : ∀ x ∈ U, ∀ η > 0, ∃ δ > 0, ball x δ ⊆ U ∧ ∀ y ∈ ball x δ, |f y - f x| ≤ η := by
      intro x hx η hη
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (hUo.mem_nhds hx)) η hη
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.isOpen_iff.1 hUo x hx
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (ball_subset_ball (min_le_right _ _)).trans h2,
        fun y hy => ?_⟩
      have := h1 (lt_of_lt_of_le (mem_ball.1 hy) (min_le_left _ _))
      rw [Real.dist_eq] at this
      exact this.le
    constructor
    · intro x₀ hx₀ φ hφ hmax
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set η := min ε (f x₀ / 2) with hηdef
      have hη : 0 < η := lt_min hε (by linarith [hfpos x₀ hx₀])
      have hηf : η < f x₀ := by linarith [min_le_right ε (f x₀ / 2), hfpos x₀ hx₀]
      obtain ⟨δ, hδ, hBU, hfB⟩ := hloc x₀ hx₀ η hη
      have hMA : MAMeasureGE (ball x₀ δ) u (f x₀ - η) := by
        intro E hE hEB
        rw [subgradientImage_restrict hu isOpen_ball hBU hEB, hW E hE (hEB.trans hBU),
          ← setLIntegral_const]
        exact setLIntegral_mono' hE fun y hy =>
          ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hfB y (hEB hy))).1])
      have h1 := detHessianGE_of_mAMeasureGE isOpen_ball (hu.subset hBU (convex_ball _ _))
        (by linarith) hMA x₀ (mem_ball_self hδ) φ hφ (hmax.mono hBU)
      linarith [min_le_left ε (f x₀ / 2)]
    · intro x₀ hx₀ φ hφ hconv hmin
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨δ, hδ, hBU, hfB⟩ := hloc x₀ hx₀ ε hε
      have hMA : MAMeasureLE (ball x₀ δ) u (f x₀ + ε) := by
        intro E hE hEB
        rw [subgradientImage_restrict hu isOpen_ball hBU hEB, hW E hE (hEB.trans hBU),
          ← setLIntegral_const]
        exact setLIntegral_mono' hE fun y hy =>
          ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hfB y (hEB hy))).2])
      exact detHessianLE_of_mAMeasureLE isOpen_ball (hu.subset hBU (convex_ball _ _))
        (by linarith [hfpos x₀ hx₀]) hMA x₀ (mem_ball_self hδ) φ hφ hconv (hmin.mono hBU)

end MongeAmpere

end
