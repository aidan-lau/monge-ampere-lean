/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Alexandrov.Existence
public import MongeAmpere.Dirichlet.Alexandrov.LebesgueApproximation
public import MongeAmpere.Dirichlet.Alexandrov.WeakContinuity
public import MongeAmpere.AlexandrovMeasure.ExistsUnique
public import MongeAmpere.Convex.ConvexGeometry
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Convex.Continuous

/-!
# Existence of Alexandrov solutions for a general finite measure

Existence half of `existsUnique_dirichlet_isMongeAmpereMeasure`, adapted from the library's Lebesgue
case (`exists_approx_alexandrov_solution`, `volume_subgradientImage_open_eq`,
`exists_alexandrov_solution` in `Dirichlet/Alexandrov/LebesgueApproximation.lean`,
`Dirichlet/Alexandrov/Existence.lean`): the proofs are the library's with Lebesgue measure replaced
by `μ` where it is the data.

* `exists_approx_alexandrov_solution_measure`: discrete solutions
  (`exists_discrete_alexandrov_solution`, Figalli Thm 2.12) with atoms at the nodes
  of a `δ`-partition of `U`, of weights the `μ`-masses of the cells;
* `volume_subgradientImage_open_eq_measure`: weak continuity (library's `Stability`) identifies
  the Monge–Ampère measure of a uniform limit with `μ` on open subsets of `U`;
* `exists_alexandrov_solution_measure`: existence when `μ(U) ≤ |U|`. The mass bound puts the
  approximations in the library's class `AlexClass` (bounded mass `≤ |U|`), whose uniform bound
  and equicontinuity (`Dirichlet/Alexandrov/UniformEstimates.lean`) give compactness. The general
  case follows by scaling (`Dirichlet/Alexandrov/General/FiniteMeasureDirichlet.lean`).
-/

public section

namespace MongeAmpere.AlexandrovDirichlet

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology BoundedContinuousFunction

variable {n : ℕ} {U : Set (Space n)}

/-- Approximate solutions with discrete Alexandrov measures of mesh `δ`: the atoms are the nodes
of a `δ`-partition of `U`, with weights the `μ`-masses of its cells. -/
theorem exists_approx_alexandrov_solution_measure [NeZero n] (hU_open : IsOpen U)
    (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U) {μ : Measure (Space n)}
    (hμ : μ U ≠ ∞) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : Space n → ℝ, ContinuousOn u (closure U) ∧ ConvexOn ℝ U u ∧
      (∀ y ∈ frontier U, u y = 0) ∧ (∀ z ∈ closure U, u z ≤ 0) ∧
      (∀ E : Set (Space n), μ {y | y ∈ U ∧ ball y δ ⊆ E} ≤
        volume (subgradientImage U u E)) ∧
      (∀ E : Set (Space n), volume (subgradientImage U u E) ≤ μ (U ∩ thickening δ E)) := by
  classical
  obtain ⟨t, htU, htfin, hcover⟩ :=
    finite_approx_of_totallyBounded (hU_bdd.isCompact_closure.totallyBounded.subset subset_closure)
      δ hδ
  set T := htfin.toFinset
  set e : Fin T.card ≃ T := T.equivFin.symm
  set x : Fin T.card → Space n := fun j ↦ (e j : Space n)
  have hx : Function.Injective x := Subtype.val_injective.comp e.injective
  have hxU (j : Fin T.card) : x j ∈ U := htU (htfin.mem_toFinset.mp (e j).property)
  set P : Fin T.card → Set (Space n) :=
    fun j ↦ (U ∩ ball (x j) δ) \ ⋃ i, ⋃ (_ : i < j), ball (x i) δ
  have hPm (j : Fin T.card) : MeasurableSet (P j) :=
    (hU_open.measurableSet.inter measurableSet_ball).diff
      (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_ball)
  have hPU (j : Fin T.card) : P j ⊆ U := fun y hy ↦ hy.1.1
  have hPball (j : Fin T.card) : P j ⊆ ball (x j) δ := fun y hy ↦ hy.1.2
  have hPdisj : Pairwise (Disjoint on P) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine Set.disjoint_left.mpr fun y hyi hyj ↦ hyj.2 ?_
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hlt, hPball i hyi⟩⟩
    · refine Set.disjoint_left.mpr fun y hyi hyj ↦ hyi.2 ?_
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hlt, hPball j hyj⟩⟩
  have hPcover : ∀ y ∈ U, ∃ j, y ∈ P j := by
    intro y hy
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp (hcover hy)
    set s := Finset.univ.filter fun j ↦ y ∈ ball (x j) δ
    have hne : s.Nonempty := by
      refine ⟨e.symm ⟨c, htfin.mem_toFinset.mpr hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [x, Equiv.apply_symm_apply]
      exact hyc
    refine ⟨s.min' hne, ⟨hy, (Finset.mem_filter.mp (s.min'_mem hne)).2⟩, fun hmem ↦ ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    obtain ⟨hlt, hyi⟩ := mem_iUnion.mp hi
    have := s.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyi⟩)
    exact absurd hlt (not_lt.mpr this)
  set a : Fin T.card → ℝ≥0∞ := fun j ↦ μ (P j)
  have ha (j : Fin T.card) : a j ≠ ∞ :=
    ne_top_of_le_ne_top hμ (measure_mono (hPU j))
  obtain ⟨u, hcont, hconv, hfr, hnp, hvol⟩ :=
    MongeAmpere.exists_discrete_alexandrov_solution hU_open hU_conv hU_bdd hxU hx ha
  have hsum (E : Set (Space n)) : volume (subgradientImage U u E) =
      μ (⋃ j ∈ Finset.univ.filter (fun j ↦ x j ∈ E), P j) := by
    rw [hvol E, measure_biUnion_finset (fun i _ j _ hij ↦ hPdisj hij) (fun j _ ↦ hPm j)]
  refine ⟨u, hcont, hconv, hfr, hnp, fun E ↦ ?_, fun E ↦ ?_⟩
  · rw [hsum E]
    refine measure_mono fun y hy ↦ ?_
    obtain ⟨hyU, hyE⟩ := hy
    obtain ⟨j, hj⟩ := hPcover y hyU
    refine mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyE ?_⟩, hj⟩
    rw [mem_ball, dist_comm]
    exact hPball j hj
  · rw [hsum E]
    refine measure_mono fun y hy ↦ ?_
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.mp hy
    exact ⟨hPU j hyj, mem_thickening_iff.mpr ⟨x j, (Finset.mem_filter.mp hj).2, hPball j hyj⟩⟩

/-- Uniform limits of the approximations: the Alexandrov measure is `μ` on every open subset
of `U`. -/
theorem volume_subgradientImage_open_eq_measure [NeZero n] (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) {μ : Measure (Space n)} {F : ℕ → Space n → ℝ} {w : Space n → ℝ}
    (hF : TendstoUniformlyOn F w atTop U) (hw : ConvexOn ℝ U w)
    (hFconv : ∀ k, ConvexOn ℝ U (F k)) {M : ℝ} (hM : ∀ k, ∀ z ∈ U, |F k z| ≤ M)
    (hlow : ∀ k : ℕ, ∀ E : Set (Space n), μ {y | y ∈ U ∧ ball y (1 / ((k : ℝ) + 1)) ⊆ E} ≤
      volume (subgradientImage U (F k) E))
    (hup : ∀ k : ℕ, ∀ E : Set (Space n), volume (subgradientImage U (F k) E) ≤
      μ (U ∩ thickening (1 / ((k : ℝ) + 1)) E))
    {O : Set (Space n)} (hO : IsOpen O) (hOU : O ⊆ U) :
    volume (subgradientImage U w O) = μ O := by
  have hwc : ContinuousOn w U := hw.continuousOn hU_open
  have hOne : (Oᶜ).Nonempty := by
    rw [nonempty_compl]
    exact MongeAmpere.ne_univ_of_isBounded (hU_bdd.subset hOU)
  have hOc : IsClosed Oᶜ := hO.isClosed_compl
  have hpos (y : Space n) : y ∈ O ↔ 0 < infDist y Oᶜ := by
    rw [← hOc.notMem_iff_infDist_pos hOne, notMem_compl_iff]
  have hcont : Continuous fun y : Space n ↦ infDist y Oᶜ := continuous_infDist_pt _
  have hev (r : ℝ) (hr : 0 < r) : ∀ᶠ k : ℕ in atTop, 1 / ((k : ℝ) + 1) ≤ r := by
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt hr
    refine eventually_atTop.mpr ⟨k₀, fun k hk ↦ le_trans ?_ hk₀.le⟩
    gcongr
  have hδpos (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) := by positivity
  apply le_antisymm
  · -- upper bound through inner open sets
    set Oin : ℕ → Set (Space n) := fun k ↦ {y | 2 / ((k : ℝ) + 1) < infDist y Oᶜ}
    have hOrO (k : ℕ) : Oin k ⊆ O := fun y hy ↦ (hpos y).mpr (lt_trans (by positivity) hy)
    have hOrmono : Monotone Oin := by
      intro k₁ k₂ hk y hy
      change 2 / ((k₂ : ℝ) + 1) < _
      refine lt_of_le_of_lt ?_ (show 2 / ((k₁ : ℝ) + 1) < infDist y Oᶜ from hy)
      gcongr
    have hOrU : (⋃ k, Oin k) = O := by
      refine Subset.antisymm (iUnion_subset hOrO) fun y hy ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos ((hpos y).mp hy))
      refine mem_iUnion.mpr ⟨k, ?_⟩
      change 2 / ((k : ℝ) + 1) < _
      have : 2 / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) := by ring
      linarith only [this, hk]
    have hstep (k : ℕ) : volume (subgradientImage U w (Oin k)) ≤ μ O := by
      refine volume_subgradientImage_le_of_tendsto hU_open (isOpen_lt continuous_const hcont)
        ((hOrO k).trans hOU) hF hw hFconv ?_
      filter_upwards [hev (1 / ((k : ℝ) + 1)) (hδpos k)] with m hm
      refine (hup m (Oin k)).trans (measure_mono fun y hy ↦ ?_)
      obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.mp hy.2
      refine (hpos y).mpr ?_
      have h1 : infDist z Oᶜ ≤ infDist y Oᶜ + dist z y := infDist_le_infDist_add_dist
      rw [dist_comm] at h1
      have h2 : 2 / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) := by ring
      change 2 / ((k : ℝ) + 1) < _ at hz
      linarith only [h1, h2, hz, hyz, hm, hδpos k]
    calc volume (subgradientImage U w O)
        = volume (⋃ k, subgradientImage U w (Oin k)) := by
          rw [← subgradientImage_iUnion, hOrU]
      _ = ⨆ k, volume (subgradientImage U w (Oin k)) :=
          (show Monotone fun k ↦ subgradientImage U w (Oin k) from
            fun k₁ k₂ hk ↦ subgradientImage_mono (hOrmono hk)).measure_iUnion
      _ ≤ μ O := iSup_le hstep
  · -- lower bound through compact sets
    set Kr : ℕ → Set (Space n) := fun k ↦ {y | 2 / ((k : ℝ) + 1) ≤ infDist y Oᶜ}
    have hKrO (k : ℕ) : Kr k ⊆ O := fun y hy ↦ (hpos y).mpr (lt_of_lt_of_le (by positivity) hy)
    have hKrmono : Monotone Kr := by
      intro k₁ k₂ hk y hy
      change 2 / ((k₂ : ℝ) + 1) ≤ _
      refine le_trans ?_ (show 2 / ((k₁ : ℝ) + 1) ≤ infDist y Oᶜ from hy)
      gcongr
    have hKrU : (⋃ k, Kr k) = O := by
      refine Subset.antisymm (iUnion_subset hKrO) fun y hy ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos ((hpos y).mp hy))
      refine mem_iUnion.mpr ⟨k, ?_⟩
      change 2 / ((k : ℝ) + 1) ≤ _
      have : 2 / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) := by ring
      linarith only [this, hk]
    set C : ℕ → Set (Space n) := fun k ↦ {y | 1 / ((k : ℝ) + 1) ≤ infDist y Oᶜ}
    have hCcompact (k : ℕ) : IsCompact (C k) := by
      exact Metric.isCompact_of_isClosed_isBounded (isClosed_le continuous_const hcont)
        (hU_bdd.subset fun y hy ↦ hOU ((hpos y).mpr (lt_of_lt_of_le (hδpos k) hy)))
    have hCO (k : ℕ) : C k ⊆ O := fun y hy ↦ (hpos y).mpr (lt_of_lt_of_le (hδpos k) hy)
    have hstep (k : ℕ) : μ (Kr k) ≤ volume (subgradientImage U w O) := by
      refine (le_volume_subgradientImage_of_tendsto hU_open (hCcompact k) ((hCO k).trans hOU)
        hF hwc (fun m ↦ (hFconv m).continuousOn hU_open) hM ?_).trans
        (measure_mono (subgradientImage_mono (hCO k)))
      filter_upwards [hev (1 / ((k : ℝ) + 1)) (hδpos k)] with m hm
      refine le_trans (measure_mono fun y hy ↦ ?_) (hlow m (C k))
      refine ⟨hOU (hKrO k hy), fun z hz ↦ ?_⟩
      have h1 : infDist y Oᶜ ≤ infDist z Oᶜ + dist y z := infDist_le_infDist_add_dist
      rw [mem_ball, dist_comm] at hz
      have h2 : 2 / ((k : ℝ) + 1) = 2 * (1 / ((k : ℝ) + 1)) := by ring
      change 2 / ((k : ℝ) + 1) ≤ _ at hy
      change 1 / ((k : ℝ) + 1) ≤ _
      linarith only [h1, h2, hy, hz, hm]
    calc μ O = μ (⋃ k, Kr k) := by rw [hKrU]
      _ = ⨆ k, μ (Kr k) := hKrmono.measure_iUnion
      _ ≤ _ := iSup_le hstep

/-- **Existence** of an Alexandrov solution of `det D²w = μ` with zero boundary values, for a
measure with `μ(U) ≤ |U|`. -/
theorem exists_alexandrov_solution_measure [NeZero n] (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U) {μ : Measure (Space n)}
    (hμU : μ U ≤ volume U) :
    ∃ w : Space n → ℝ, ContinuousOn w (closure U) ∧ ConvexOn ℝ U w ∧
      IsAlexandrovMeasure U w (μ.restrict U) ∧ ∀ x ∈ frontier U, w x = 0 := by
  classical
  have hfinU : volume U < ∞ := hU_bdd.measure_lt_top
  have hμ : μ U ≠ ∞ := (hμU.trans_lt hfinU).ne
  have hδ (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  choose u hcont hconv hfr hnp hlow hup using
    fun k : ℕ ↦ exists_approx_alexandrov_solution_measure hU_open hU_conv hU_bdd hμ (hδ k)
  have hclass (k : ℕ) : AlexClass U (u k) := by
    refine ⟨hcont k, hconv k, hfr k, hnp k,
      ((hup k U).trans (measure_mono inter_subset_left)).trans hμU⟩
  obtain ⟨M, hM, hbd, -⟩ := exists_alexClass_bounds hU_open hU_conv hU_bdd hU_ne
  have heq := alexClass_equicontinuous hU_open hU_conv hU_bdd hU_ne
  -- Arzelà–Ascoli on the compact closure
  have hcpt : CompactSpace (closure U) :=
    isCompact_iff_compactSpace.mp hU_bdd.isCompact_closure
  let f : ℕ → (closure U →ᵇ ℝ) := fun k ↦ BoundedContinuousFunction.mkOfCompact
    ⟨(closure U).domRestrict (u k), continuousOn_iff_continuous_domRestrict.mp (hcont k)⟩
  have hfapp (k : ℕ) (z : closure U) : f k z = u k z := rfl
  have hA : IsCompact (closure (range f)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc (range f)
      ?_ ?_
    · rintro _ z ⟨k, rfl⟩
      rw [hfapp]
      exact abs_le.mp (hbd (u k) (hclass k) z z.property)
    · intro z₀
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ0, hδle⟩ := heq z₀ z₀.property ε hε
      refine ⟨δ, hδ0, fun z hz i ↦ ?_⟩
      obtain ⟨_, k, rfl⟩ := i
      change dist (f k z₀) (f k z) < ε
      rw [hfapp, hfapp, Real.dist_eq, abs_sub_comm]
      exact hδle (u k) (hclass k) z z.property hz
  obtain ⟨g, -, φ, hφ, hlim⟩ := hA.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
  set w : Space n → ℝ := fun z ↦ if hz : z ∈ closure U then g ⟨z, hz⟩ else 0
  have hwapp (z : closure U) : w z = g z := by simp [w]
  have hunif : TendstoUniformlyOn (fun k ↦ u (φ k)) w atTop (closure U) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hlim ε hε] with k hk z hz
    have h1 := BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := (f ∘ φ) k) ⟨z, hz⟩
    rw [hwapp ⟨z, hz⟩]
    rw [dist_comm] at hk
    exact h1.trans_lt hk
  have hwc : ContinuousOn w (closure U) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (closure U).domRestrict w = g := by
      funext z
      exact hwapp z
    rw [this]
    exact g.continuous
  have hptw (z : Space n) (hz : z ∈ closure U) :
      Tendsto (fun k ↦ u (φ k) z) atTop (𝓝 (w z)) := hunif.tendsto_at hz
  have hwconv : ConvexOn ℝ U w := by
    refine ⟨hU_conv, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
    have hmem : a • z₁ + b • z₂ ∈ U := hU_conv hz₁ hz₂ ha hb hab
    refine le_of_tendsto_of_tendsto' (hptw _ (subset_closure hmem))
      (((hptw z₁ (subset_closure hz₁)).const_smul a).add
        ((hptw z₂ (subset_closure hz₂)).const_smul b)) fun k ↦ ?_
    exact (hconv (φ k)).2 hz₁ hz₂ ha hb hab
  have hwfr : ∀ x ∈ frontier U, w x = 0 := by
    intro x hx
    have := hptw x (frontier_subset_closure hx)
    simp only [hfr _ x hx] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  refine ⟨w, hwc, hwconv, ?_, hwfr⟩
  -- identify the Alexandrov measure
  have hFU : TendstoUniformlyOn (fun k ↦ u (φ k)) w atTop U := hunif.mono subset_closure
  have hmesh (k : ℕ) : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
    gcongr
    exact_mod_cast hφ.id_le k
  have hopen : ∀ O : Set (Space n), IsOpen O → O ⊆ U →
      volume (subgradientImage U w O) = μ O := by
    intro O hO hOU
    refine volume_subgradientImage_open_eq_measure hU_open hU_bdd hFU hwconv
      (fun k ↦ hconv (φ k)) (fun k z hz ↦ hbd _ (hclass (φ k)) z (subset_closure hz))
      (by
        intro k E
        refine le_trans (measure_mono ?_) (hlow (φ k) E)
        intro y hy
        exact ⟨hy.1, (ball_subset_ball (hmesh k)).trans hy.2⟩)
      (fun k E ↦ (hup (φ k) E).trans (measure_mono
        (inter_subset_inter_right _ (thickening_mono (hmesh k) E)))) hO hOU
  obtain ⟨ν, ⟨hν, -⟩, -⟩ := MongeAmpere.Proofs.existsUnique_alexandrovMeasure hU_open hU_ne
    hwconv
  have hνopen (O : Set (Space n)) (hO : IsOpen O) (hOU : O ⊆ U) : ν O = μ O := by
    rw [hν O hO.measurableSet, hopen O hO hOU]
  have : IsFiniteMeasure (ν.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hνopen U hU_open subset_rfl]; exact hμ.lt_top⟩
  have hext : ν.restrict U = μ.restrict U := by
    refine ext_of_generate_finite {s | IsOpen s} BorelSpace.measurable_eq isPiSystem_isOpen
      (fun s hs ↦ ?_) ?_
    · rw [Measure.restrict_apply hs.measurableSet, Measure.restrict_apply hs.measurableSet,
        hνopen _ (hs.inter hU_open) inter_subset_right]
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ,
        hνopen U hU_open subset_rfl]
  intro E hE
  rw [← hext, Measure.restrict_apply hE, hν (E ∩ U) (hE.inter hU_open.measurableSet),
    subgradientImage_inter_self]

end MongeAmpere.AlexandrovDirichlet

end
