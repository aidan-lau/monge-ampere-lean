/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Alexandrov.UniformEstimates
public import MongeAmpere.Statements.InteriorC1Alpha.IsAlexandrovMeasure
import MongeAmpere.Dirichlet.Alexandrov.LebesgueApproximation
import MongeAmpere.Dirichlet.Alexandrov.WeakContinuity
import MongeAmpere.AlexandrovMeasure.ExistsUnique
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Convex.Continuous

/-!
# Existence for the Alexandrov Dirichlet problem

Discrete solutions with mesh `1/(k+1)` are uniformly bounded and equicontinuous on `closure U`
(`AlexEstimates`); Arzelà–Ascoli gives a uniform limit `w`. Weak continuity of Alexandrov
measures (`AlexStability`) identifies its Alexandrov measure with Lebesgue measure on open
subsets of `U`, hence on all Borel sets.
-/

public section

namespace MongeAmpere

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology BoundedContinuousFunction

variable {n : ℕ} {U : Set (Space n)}

theorem subgradientImage_inter_self {u : Space n → ℝ} (E : Set (Space n)) :
    subgradientImage U u (E ∩ U) = subgradientImage U u E := by
  ext p
  constructor
  · rintro ⟨x, ⟨⟨hxE, _⟩, hxU⟩, hp⟩
    exact ⟨x, ⟨hxE, hxU⟩, hp⟩
  · rintro ⟨x, ⟨hxE, hxU⟩, hp⟩
    exact ⟨x, ⟨⟨hxE, hxU⟩, hxU⟩, hp⟩

/-- Uniform limits of the approximations: the Alexandrov measure is Lebesgue measure on every
open subset of `U`. -/
theorem volume_subgradientImage_open_eq [NeZero n] (hU_open : IsOpen U)
    (hU_bdd : Bornology.IsBounded U) {F : ℕ → Space n → ℝ} {w : Space n → ℝ}
    (hF : TendstoUniformlyOn F w atTop U) (hw : ConvexOn ℝ U w)
    (hFconv : ∀ k, ConvexOn ℝ U (F k)) {M : ℝ} (hM : ∀ k, ∀ z ∈ U, |F k z| ≤ M)
    (hlow : ∀ k : ℕ, ∀ E : Set (Space n), volume {y | y ∈ U ∧ ball y (1 / ((k : ℝ) + 1)) ⊆ E} ≤
      volume (subgradientImage U (F k) E))
    (hup : ∀ k : ℕ, ∀ E : Set (Space n), volume (subgradientImage U (F k) E) ≤
      volume (U ∩ thickening (1 / ((k : ℝ) + 1)) E))
    {O : Set (Space n)} (hO : IsOpen O) (hOU : O ⊆ U) :
    volume (subgradientImage U w O) = volume O := by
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
    have hstep (k : ℕ) : volume (subgradientImage U w (Oin k)) ≤ volume O := by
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
      _ ≤ volume O := iSup_le hstep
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
    have hstep (k : ℕ) : volume (Kr k) ≤ volume (subgradientImage U w O) := by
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
    calc volume O = volume (⋃ k, Kr k) := by rw [hKrU]
      _ = ⨆ k, volume (Kr k) := hKrmono.measure_iUnion
      _ ≤ _ := iSup_le hstep

/-- **Existence** of an Alexandrov solution with Lebesgue measure and zero boundary values. -/
theorem exists_alexandrov_solution [NeZero n] (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U) :
    ∃ w : Space n → ℝ, ContinuousOn w (closure U) ∧ ConvexOn ℝ U w ∧
      IsAlexandrovMeasure U w (volume.restrict U) ∧ ∀ x ∈ frontier U, w x = 0 := by
  classical
  have hδ (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  choose u hcont hconv hfr hnp hlow hup using
    fun k : ℕ ↦ exists_approx_alexandrov_solution hU_open hU_conv hU_bdd (hδ k)
  have hclass (k : ℕ) : AlexClass U (u k) := by
    refine ⟨hcont k, hconv k, hfr k, hnp k, (hup k U).trans (measure_mono inter_subset_left)⟩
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
      exact abs_le.mp (hbd (u k) (hclass k) z z.2)
    · intro z₀
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ0, hδle⟩ := heq z₀ z₀.2 ε hε
      refine ⟨δ, hδ0, fun z hz i ↦ ?_⟩
      obtain ⟨_, k, rfl⟩ := i
      change dist (f k z₀) (f k z) < ε
      rw [hfapp, hfapp, Real.dist_eq, abs_sub_comm]
      exact hδle (u k) (hclass k) z z.2 hz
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
      volume (subgradientImage U w O) = volume O := by
    intro O hO hOU
    refine volume_subgradientImage_open_eq hU_open hU_bdd hFU hwconv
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
  have hνopen (O : Set (Space n)) (hO : IsOpen O) (hOU : O ⊆ U) : ν O = volume O := by
    rw [hν O hO.measurableSet, hopen O hO hOU]
  have hfinU : volume U < ∞ := hU_bdd.measure_lt_top
  have : IsFiniteMeasure (ν.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ, hνopen U hU_open subset_rfl]; exact hfinU⟩
  have hext : ν.restrict U = volume.restrict U := by
    refine ext_of_generate_finite {s | IsOpen s} BorelSpace.measurable_eq isPiSystem_isOpen
      (fun s hs ↦ ?_) ?_
    · rw [Measure.restrict_apply hs.measurableSet, Measure.restrict_apply hs.measurableSet,
        hνopen _ (hs.inter hU_open) inter_subset_right]
    · rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ,
        hνopen U hU_open subset_rfl]
  intro E hE
  rw [← hext, Measure.restrict_apply hE, hν (E ∩ U) (hE.inter hU_open.measurableSet),
    subgradientImage_inter_self]

end MongeAmpere
