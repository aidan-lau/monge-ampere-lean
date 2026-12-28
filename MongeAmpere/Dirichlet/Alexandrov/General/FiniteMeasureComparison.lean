/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Alexandrov.Uniqueness
public import MongeAmpere.AlexandrovMeasure.LipschitzImage
public import MongeAmpere.AlexandrovMeasure.SupportingSlope
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Comparison principle for Alexandrov solutions with a general finite measure

Uniqueness half of `existsUnique_dirichlet_isMongeAmpereMeasure` (Figalli, Thm 2.10; Gutiérrez,
Thm 1.4.6). Gutiérrez's argument needs `μ(G) > 0` for open `G`, which holds for Lebesgue measure. For a
general finite `μ` we argue in two steps. Let `w, w'` be two solutions
with zero boundary values and `w x₀ < w' x₀`.

1. With `v = λ w' - δ` (`λ > 1`) and `G = {w < v}`, Gutiérrez's Lemma 1.4.1
   (`subgradientImage_subset_of_lt`) gives `λⁿ μ(G) ≤ μ(G)`, hence `μ(G) = 0`.
2. With `f = v + ε (|x - x₀|² - R²)` and `H = {w < f} ⊆ G`, Lemma 1.4.1 gives
   `|∂f(H)| ≤ μ(H) = 0`. But the subgradient map of the strongly convex `f` has a
   `1/(2ε)`-Lipschitz inverse on the slopes `a + 2ε(x - x₀)`, `a ∈ ∂v(x)`, which cover `H`
   (`volume_subgradientImage_quadratic_pos`), so `|H| = 0`, contradicting `H ≠ ∅` open.

* `levelSet_props`: the set `{w < f}` lies compactly inside `U` when `f < w` on `∂U`;
* `volume_subgradientImage_quadratic_pos`: `|∂(v + ε|· - x₀|²)(H)| > 0` for open `H ≠ ∅`;
* `le_of_isAlexandrovMeasure`, `eqOn_of_isAlexandrovMeasure`: the comparison principle.
-/

public section

namespace MongeAmpere.AlexandrovDirichlet

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace Topology Pointwise

variable {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}

/-- The strict superlevel set `{w < f}` of `f - w` in `U` is open, lies compactly inside `U`,
and `w = f` on its frontier, provided `f < w` on `∂U`. -/
theorem levelSet_props (hU_open : IsOpen U) (hU_bdd : Bornology.IsBounded U)
    {w f : EuclideanSpace ℝ (Fin n) → ℝ} (hwc : ContinuousOn w (closure U))
    (hfc : ContinuousOn f (closure U)) (hfr : ∀ x ∈ frontier U, f x < w x) :
    IsOpen (U ∩ {z | w z < f z}) ∧ closure (U ∩ {z | w z < f z}) ⊆ U ∧
      IsCompact (closure (U ∩ {z | w z < f z})) ∧
      ∀ z ∈ frontier (U ∩ {z | w z < f z}), w z = f z := by
  set G := U ∩ {z | w z < f z}
  have hdiffc : ContinuousOn (fun z ↦ f z - w z) (closure U) := hfc.sub hwc
  have hG : IsOpen G := by
    have := (hdiffc.mono subset_closure).isOpen_inter_preimage hU_open (isOpen_Ioi (a := (0 : ℝ)))
    convert this using 2
    ext z
    simp [sub_pos]
  have hclosed : IsClosed (closure U ∩ (fun z ↦ f z - w z) ⁻¹' Ici 0) :=
    hdiffc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hclG : closure G ⊆ closure U ∩ (fun z ↦ f z - w z) ⁻¹' Ici 0 := by
    refine closure_minimal (fun z hz ↦ ⟨subset_closure hz.1, ?_⟩) hclosed
    simp only [mem_preimage, mem_Ici, sub_nonneg]
    exact le_of_lt hz.2
  have hGU : closure G ⊆ U := by
    intro z hz
    obtain ⟨hzU, hzv⟩ := hclG hz
    by_contra hzn
    have hfrz : z ∈ frontier U := by
      rw [hU_open.frontier_eq]
      exact ⟨hzU, hzn⟩
    simp only [mem_preimage, mem_Ici, sub_nonneg] at hzv
    linarith only [hfr z hfrz, hzv]
  refine ⟨hG, hGU, (hU_bdd.subset (subset_closure.trans hGU)).isCompact_closure, ?_⟩
  intro z hz
  have hzc := hclG (frontier_subset_closure hz)
  have hzn : z ∉ G := by
    rw [hG.frontier_eq] at hz
    exact hz.2
  have hzU : z ∈ U := hGU (frontier_subset_closure hz)
  have h1 : ¬ (w z < f z) := fun h ↦ hzn ⟨hzU, h⟩
  have h2 := hzc.2
  simp only [mem_preimage, mem_Ici, sub_nonneg] at h2
  linarith only [not_lt.mp h1, h2]

/-- Slopes `a + 2ε (x - x₀)` with `a ∈ ∂v(x)` support `v + ε (|· - x₀|² - c)` at `x`. -/
theorem support_add_quadratic {v : EuclideanSpace ℝ (Fin n) → ℝ} {x x₀ a : EuclideanSpace ℝ (Fin n)}
    {ε c : ℝ} (hε : 0 ≤ ε) (ha : ∀ z ∈ U, v x + ⟪a, z - x⟫_ℝ ≤ v z) :
    ∀ z ∈ U, v x + ε * (‖x - x₀‖ ^ 2 - c) + ⟪a + (2 * ε) • (x - x₀), z - x⟫_ℝ ≤
      v z + ε * (‖z - x₀‖ ^ 2 - c) := by
  intro z hz
  have h1 := ha z hz
  have h2 : ‖z - x₀‖ ^ 2 = ‖z - x‖ ^ 2 + 2 * ⟪z - x, x - x₀⟫_ℝ + ‖x - x₀‖ ^ 2 := by
    rw [← norm_add_sq_real, sub_add_sub_cancel]
  have h3 : ⟪a + (2 * ε) • (x - x₀), z - x⟫_ℝ =
      ⟪a, z - x⟫_ℝ + 2 * ε * ⟪z - x, x - x₀⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_comm (z - x) (x - x₀)]
  have h4 : 0 ≤ ε * ‖z - x‖ ^ 2 := by positivity
  rw [h3, h2]
  nlinarith only [h1, h4]

/-- Strong monotonicity: if `p = a + 2ε (x - x₀)` and `p' = a' + 2ε (x' - x₀)` with
`a ∈ ∂v(x)`, `a' ∈ ∂v(x')`, then `2ε |x - x'| ≤ |p - p'|`. -/
theorem two_mul_dist_le {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x x' x₀ a a' : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hx : x ∈ U) (hx' : x' ∈ U)
    (ha : ∀ z ∈ U, v x + ⟪a, z - x⟫_ℝ ≤ v z) (ha' : ∀ z ∈ U, v x' + ⟪a', z - x'⟫_ℝ ≤ v z) :
    2 * ε * dist x x' ≤ dist (a + (2 * ε) • (x - x₀)) (a' + (2 * ε) • (x' - x₀)) := by
  have h1 := ha x' hx'
  have h2 := ha' x hx
  have hmono : 0 ≤ ⟪a - a', x - x'⟫_ℝ := by
    have e1 : ⟪a, x' - x⟫_ℝ = -⟪a, x - x'⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    rw [inner_sub_left]
    linarith only [h1, h2, e1]
  have hdiff : (a + (2 * ε) • (x - x₀)) - (a' + (2 * ε) • (x' - x₀)) =
      (a - a') + (2 * ε) • (x - x') := by
    rw [smul_sub, smul_sub, smul_sub]
    abel
  have hin : ⟪(a + (2 * ε) • (x - x₀)) - (a' + (2 * ε) • (x' - x₀)), x - x'⟫_ℝ =
      ⟪a - a', x - x'⟫_ℝ + 2 * ε * ‖x - x'‖ ^ 2 := by
    rw [hdiff, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp
  have hcs := real_inner_le_norm ((a + (2 * ε) • (x - x₀)) - (a' + (2 * ε) • (x' - x₀))) (x - x')
  rw [hin] at hcs
  rw [dist_eq_norm, dist_eq_norm]
  rcases (norm_nonneg (x - x')).lt_or_eq with hpos | hzero
  · have : 2 * ε * ‖x - x'‖ * ‖x - x'‖ ≤
        ‖(a + (2 * ε) • (x - x₀)) - (a' + (2 * ε) • (x' - x₀))‖ * ‖x - x'‖ := by
      nlinarith only [hcs, hmono]
    exact le_of_mul_le_mul_right this hpos
  · rw [← hzero, mul_zero]
    exact norm_nonneg _

/-- The subgradient image of `v + ε (|· - x₀|² - c)` over a nonempty open `H ⊆ U` has positive
volume: its slopes `a + 2ε (x - x₀)`, `a ∈ ∂v(x)`, determine `x` in a `1/(2ε)`-Lipschitz way, and
a Lipschitz image of a null set is null. -/
theorem volume_subgradientImage_quadratic_pos (hU_open : IsOpen U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ConvexOn ℝ U v) {H : Set (EuclideanSpace ℝ (Fin n))}
    (hH : IsOpen H) (hHU : H ⊆ U) (hHne : H.Nonempty) (x₀ : EuclideanSpace ℝ (Fin n))
    {ε c : ℝ} (hε : 0 < ε) :
    0 < volume (subgradientImage U (fun z ↦ v z + ε * (‖z - x₀‖ ^ 2 - c)) H) := by
  classical
  set S : Set (EuclideanSpace ℝ (Fin n)) := {p | ∃ x ∈ H, ∃ a,
    (∀ z ∈ U, v x + ⟪a, z - x⟫_ℝ ≤ v z) ∧ p = a + (2 * ε) • (x - x₀)}
  have hSsub : S ⊆ subgradientImage U (fun z ↦ v z + ε * (‖z - x₀‖ ^ 2 - c)) H := by
    rintro p ⟨x, hxH, a, ha, rfl⟩
    exact ⟨x, ⟨hxH, hHU hxH⟩, support_add_quadratic hε.le ha⟩
  obtain ⟨T, hT⟩ : ∃ T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ∀ p ∈ S, T p ∈ H ∧ ∃ a,
        (∀ z ∈ U, v (T p) + ⟪a, z - T p⟫_ℝ ≤ v z) ∧ p = a + (2 * ε) • (T p - x₀) :=
    ⟨fun p ↦ if h : p ∈ S then h.choose else 0, fun p hp ↦ by
      simp only [hp, ↓reduceDIte]
      exact hp.choose_spec⟩
  have hdist (p q : EuclideanSpace ℝ (Fin n)) (hp : p ∈ S) (hq : q ∈ S) :
      2 * ε * dist (T p) (T q) ≤ dist p q := by
    obtain ⟨hpH, a, ha, hpa⟩ := hT p hp
    obtain ⟨hqH, b, hb, hqb⟩ := hT q hq
    have h := two_mul_dist_le (x₀ := x₀) (ε := ε) (hHU hpH) (hHU hqH) ha hb
    rw [← hpa, ← hqb] at h
    exact h
  have hLip : LipschitzOnWith (Real.toNNReal (1 / (2 * ε))) T S := by
    have hK : ((Real.toNNReal (1 / (2 * ε)) : ℝ≥0) : ℝ) = 1 / (2 * ε) :=
      Real.coe_toNNReal _ (by positivity)
    refine LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_
    rw [hK, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), mul_comm]
    exact hdist p q hp hq
  obtain ⟨Φ, hΦ, hΦT⟩ := hLip.extend_finite_dimension
  have hHimg : H ⊆ Φ '' S := by
    intro x hx
    obtain ⟨a, ha⟩ := MongeAmpere.exists_supportingSlope hU_open hv (hHU hx)
    have hpS : a + (2 * ε) • (x - x₀) ∈ S := ⟨x, hx, a, ha, rfl⟩
    refine ⟨_, hpS, ?_⟩
    rw [← hΦT hpS]
    obtain ⟨hTH, b, hb, hpb⟩ := hT _ hpS
    have h := two_mul_dist_le (x₀ := x₀) (ε := ε) (hHU hTH) (hHU hx) hb ha
    rw [← hpb, dist_self] at h
    have h0 : dist (T (a + (2 * ε) • (x - x₀))) x ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have : 0 < 2 * ε * dist (T (a + (2 * ε) • (x - x₀))) x := by positivity
      linarith only [this, h]
    exact dist_le_zero.mp h0
  by_contra hcon
  have hzero : volume (subgradientImage U (fun z ↦ v z + ε * (‖z - x₀‖ ^ 2 - c)) H) = 0 :=
    le_antisymm (not_lt.mp hcon) zero_le
  have hS0 : volume S = 0 := measure_mono_null hSsub hzero
  have hH0 : volume H = 0 :=
    measure_mono_null hHimg (MongeAmpere.volume_image_eq_zero_of_lipschitzWith hΦ hS0)
  exact (hH.measure_pos volume hHne).ne' hH0

/-- `μ(E) = |∂w(E)|` for Borel `E ⊆ U` when `μ.restrict U` is the Alexandrov measure of `w`. -/
theorem volume_subgradientImage_eq_of_isAlexandrovMeasure {μ : Measure (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hwA : IsAlexandrovMeasure U w (μ.restrict U))
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : MeasurableSet E) (hEU : E ⊆ U) :
    volume (subgradientImage U w E) = μ E := by
  rw [← hwA E hE, Measure.restrict_apply hE, inter_eq_left.mpr hEU]

/-- **Comparison principle** (Figalli, Thm 2.10, for equal measures): two Alexandrov solutions
of `det D²w = μ` with `μ(U) < ∞` and zero boundary values are ordered, `w' ≤ w` in `U`. -/
theorem le_of_isAlexandrovMeasure [NeZero n] (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ U ≠ ∞)
    {w w' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hwc : ContinuousOn w (closure U)) (hw : ConvexOn ℝ U w)
    (hwA : IsAlexandrovMeasure U w (μ.restrict U)) (hwf : ∀ x ∈ frontier U, w x = 0)
    (hw'c : ContinuousOn w' (closure U)) (hw' : ConvexOn ℝ U w')
    (hw'A : IsAlexandrovMeasure U w' (μ.restrict U)) (hw'f : ∀ x ∈ frontier U, w' x = 0) :
    ∀ x ∈ U, w' x ≤ w x := by
  intro x₀ hx₀
  by_contra hcon
  push Not at hcon
  -- Step 1: `v = λ w' - δ`, `G = {w < v}` has `μ(G) = 0`.
  set gap := w' x₀ - w x₀ with hgap
  have hgap0 : 0 < gap := by linarith only [hcon]
  set M := |w' x₀|
  have hM : 0 ≤ M := abs_nonneg _
  set η := gap / (4 * (M + 1)) with hη
  have hη0 : 0 < η := div_pos hgap0 (by positivity)
  set lam := 1 + η
  have hlam : 1 < lam := by linarith only [hη0]
  have hlam0 : 0 < lam := by linarith only [hη0]
  set δ := gap / 4
  have hδ : 0 < δ := by positivity
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ lam * w' z - δ with hv_def
  have hvc : ContinuousOn v (closure U) := (continuousOn_const.mul hw'c).sub continuousOn_const
  have hvconv : ConvexOn ℝ U v := by
    have h := (hw'.smul hlam0.le).sub (concaveOn_const δ hw'.1)
    convert h using 1
  have hηM : η * M ≤ gap / 4 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hgap0, hM]
  have hx₀v : w x₀ < v x₀ := by
    have habs : -M ≤ w' x₀ := neg_abs_le _
    have : η * (-M) ≤ η * w' x₀ := mul_le_mul_of_nonneg_left habs hη0.le
    change w x₀ < (1 + η) * w' x₀ - gap / 4
    have hexp : (1 + η) * w' x₀ = w' x₀ + η * w' x₀ := by ring
    rw [hexp]
    have hneg : η * (-M) = -(η * M) := by ring
    linarith only [this, hηM, hgap, hneg, hgap0]
  have hvfr : ∀ x ∈ frontier U, v x < w x := by
    intro x hx
    simp only [hv_def, hw'f x hx, hwf x hx, mul_zero, zero_sub]
    linarith only [hδ]
  obtain ⟨hG, hGU, hGc, hGfr⟩ := levelSet_props hU_open hU_bdd hwc hvc hvfr
  set G := U ∩ {z | w z < v z} with hG_def
  have hx₀G : x₀ ∈ G := ⟨hx₀, hx₀v⟩
  have hGsub : G ⊆ U := inter_subset_left
  have hsub := MongeAmpere.subgradientImage_subset_of_lt (U := U) (v := v) hG hGc
    hGU hw (hwc.mono (hGU.trans subset_closure)) (fun z hz ↦ hz.2) hGfr
  have hvolv : volume (subgradientImage U v G) = ENNReal.ofReal (lam ^ n) * μ G := by
    have hs : subgradientImage U v G = lam • subgradientImage U w' G :=
      MongeAmpere.subgradientImage_smul_sub hlam0
    rw [hs, Measure.addHaar_smul, finrank_euclideanSpace, Fintype.card_fin,
      abs_of_pos (pow_pos hlam0 n),
      volume_subgradientImage_eq_of_isAlexandrovMeasure hw'A hG.measurableSet hGsub]
  have hle := measure_mono (μ := volume) hsub
  rw [volume_subgradientImage_eq_of_isAlexandrovMeasure hwA hG.measurableSet hGsub, hvolv] at hle
  have hfin : μ G ≠ ∞ := ne_top_of_le_ne_top hμ (measure_mono hGsub)
  have hμG : μ G = 0 := by
    have hreal := ENNReal.toReal_mono hfin hle
    have hone : 1 < lam ^ n := one_lt_pow₀ hlam (NeZero.ne n)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith only [hone])] at hreal
    have h0 : (μ G).toReal = 0 := by
      nlinarith only [hreal, hone, ENNReal.toReal_nonneg (a := μ G)]
    rcases (ENNReal.toReal_eq_zero_iff _).mp h0 with h | h
    · exact h
    · exact absurd h hfin
  -- Step 2: `f = v + ε (|· - x₀|² - R²)`, `H = {w < f} ⊆ G`.
  obtain ⟨r, hr⟩ := (hU_bdd.closure).subset_ball x₀
  set R := max r 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hRd (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ closure U) : ‖z - x₀‖ ^ 2 ≤ R ^ 2 := by
    have h1 : dist z x₀ < r := mem_ball.mp (hr hz)
    rw [dist_eq_norm] at h1
    have h2 : ‖z - x₀‖ ≤ R := h1.le.trans (le_max_left _ _)
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  set gap' := v x₀ - w x₀
  have hgap' : 0 < gap' := by linarith only [hx₀v]
  set ε := gap' / (2 * R ^ 2)
  have hε : 0 < ε := by positivity
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ v z + ε * (‖z - x₀‖ ^ 2 - R ^ 2) with hf_def
  have hfv (z : EuclideanSpace ℝ (Fin n)) (hz : z ∈ closure U) : f z ≤ v z := by
    have h1 := hRd z hz
    have h2 : ε * (‖z - x₀‖ ^ 2 - R ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε.le (by linarith only [h1])
    simp only [hf_def]
    linarith only [h2]
  have hfc : ContinuousOn f (closure U) :=
    hvc.add (continuousOn_const.mul
      (((continuous_id.sub continuous_const).norm.pow 2).continuousOn.sub continuousOn_const))
  have hfx₀ : w x₀ < f x₀ := by
    have h1 : ε * (‖x₀ - x₀‖ ^ 2 - R ^ 2) = -(gap' / 2) := by
      have hεR : ε * R ^ 2 = gap' / 2 := by
        rw [show ε = gap' / (2 * R ^ 2) from rfl]
        field_simp
      rw [sub_self, norm_zero, mul_sub, hεR]
      ring
    simp only [hf_def, h1]
    linarith only [hgap']
  have hffr : ∀ x ∈ frontier U, f x < w x := fun x hx ↦
    (hfv x (frontier_subset_closure hx)).trans_lt (hvfr x hx)
  obtain ⟨hH, hHU', hHc, hHfr⟩ := levelSet_props hU_open hU_bdd hwc hfc hffr
  set H := U ∩ {z | w z < f z} with hH_def
  have hx₀H : x₀ ∈ H := ⟨hx₀, hfx₀⟩
  have hHU : H ⊆ U := inter_subset_left
  have hHG : H ⊆ G := fun z hz ↦ ⟨hz.1, hz.2.trans_le (hfv z (subset_closure hz.1))⟩
  have hsub2 := MongeAmpere.subgradientImage_subset_of_lt (U := U) (v := f) hH hHc
    hHU' hw (hwc.mono (hHU'.trans subset_closure)) (fun z hz ↦ hz.2) hHfr
  have hpos := volume_subgradientImage_quadratic_pos hU_open hvconv hH hHU ⟨x₀, hx₀H⟩ x₀
    (c := R ^ 2) hε
  have hzero : volume (subgradientImage U w H) = 0 := by
    rw [volume_subgradientImage_eq_of_isAlexandrovMeasure hwA hH.measurableSet hHU]
    exact measure_mono_null hHG hμG
  exact hpos.ne' (measure_mono_null hsub2 hzero)

/-- **Uniqueness** for the Alexandrov Dirichlet problem with a finite measure and zero boundary
values. -/
theorem eqOn_of_isAlexandrovMeasure [NeZero n] (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : μ U ≠ ∞)
    {w w' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hwc : ContinuousOn w (closure U)) (hw : ConvexOn ℝ U w)
    (hwA : IsAlexandrovMeasure U w (μ.restrict U)) (hwf : ∀ x ∈ frontier U, w x = 0)
    (hw'c : ContinuousOn w' (closure U)) (hw' : ConvexOn ℝ U w')
    (hw'A : IsAlexandrovMeasure U w' (μ.restrict U)) (hw'f : ∀ x ∈ frontier U, w' x = 0) :
    EqOn w' w (closure U) := by
  intro x hx
  by_cases hxU : x ∈ U
  · exact le_antisymm
      (le_of_isAlexandrovMeasure hU_open hU_bdd hμ hwc hw hwA hwf hw'c hw' hw'A hw'f x hxU)
      (le_of_isAlexandrovMeasure hU_open hU_bdd hμ hw'c hw' hw'A hw'f hwc hw hwA hwf x hxU)
  · have hfr : x ∈ frontier U := by
      rw [hU_open.frontier_eq]
      exact ⟨hx, hxU⟩
    rw [hwf x hfr, hw'f x hfr]

end MongeAmpere.AlexandrovDirichlet

end
