/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Alexandrov.DiscreteCells
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Discrete Alexandrov solutions

For distinct nodes `x i ∈ U` and finite weights `a i`, there are heights `h` with
`|alexCell U x h j| = a j` (maximize `∑ h` under `|cell j| ≤ a j`; Figalli, Theorem 2.12).
The envelope is then a convex solution with Alexandrov measure `∑ a j δ_{x j}` and zero
boundary values.
-/

@[expose] public section

namespace MongeAmpere

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

variable {n N : ℕ} {U : Set (Space n)} {x : Fin N → Space n} {h : Fin N → ℝ}

/-- Slopes of the cell with a uniform margin in every constraint. -/
def alexCellStrict (U : Set (Space n)) (x : Fin N → Space n) (h : Fin N → ℝ) (j : Fin N) :
    Set (Space n) :=
  {p | ∃ η > 0, (∀ z ∈ U, ⟪p, z⟫_ℝ + η ≤ h j + ⟪p, x j⟫_ℝ) ∧
    ∀ i, i ≠ j → h i + ⟪p, x i⟫_ℝ + η ≤ h j + ⟪p, x j⟫_ℝ}

theorem isClosed_alexCell (j : Fin N) : IsClosed (alexCell U x h j) := by
  have heq : alexCell U x h j = (⋂ z ∈ U, {p : Space n | ⟪p, z⟫_ℝ ≤ h j + ⟪p, x j⟫_ℝ}) ∩
      ⋂ i, {p : Space n | h i + ⟪p, x i⟫_ℝ ≤ h j + ⟪p, x j⟫_ℝ} := by
    ext p
    simp only [alexCell, mem_inter_iff, mem_iInter]; rfl
  rw [heq]
  refine (isClosed_biInter fun z _ ↦ isClosed_le ?_ ?_).inter (isClosed_iInter fun i ↦
    isClosed_le ?_ ?_)
  · exact continuous_id.inner continuous_const
  · exact continuous_const.add (continuous_id.inner continuous_const)
  · exact continuous_const.add (continuous_id.inner continuous_const)
  · exact continuous_const.add (continuous_id.inner continuous_const)

theorem alexCell_mono_self {h' h'' : Fin N → ℝ} {j : Fin N} (hne : ∀ i, i ≠ j → h' i = h'' i)
    (hj : h' j ≤ h'' j) : alexCell U x h' j ⊆ alexCell U x h'' j := by
  rintro p ⟨h1, h2⟩
  refine ⟨fun z hz ↦ (h1 z hz).trans (by linarith only [hj]), fun i ↦ ?_⟩
  by_cases hij : i = j
  · rw [hij]
  · rw [← hne i hij]
    exact (h2 i).trans (by linarith only [hj])

theorem alexCell_single_subset {j i : Fin N} (hij : i ≠ j) {t : ℝ} (ht : 0 ≤ t) :
    alexCell U x (h + Pi.single (M := fun _ : Fin N ↦ ℝ) j t) i ⊆ alexCell U x h i := by
  rintro p ⟨h1, h2⟩
  have hi : (h + Pi.single (M := fun _ : Fin N ↦ ℝ) j t) i = h i := by
    simp only [Pi.add_apply, Pi.single_eq_of_ne hij, add_zero]
  refine ⟨fun z hz ↦ by simpa only [hi] using h1 z hz, fun k ↦ ?_⟩
  have := h2 k
  rw [hi] at this
  have hk : h k ≤ (h + Pi.single (M := fun _ : Fin N ↦ ℝ) j t) k := by
    simp only [Pi.add_apply]
    by_cases hkj : k = j
    · subst hkj
      simp only [Pi.single_eq_same]
      linarith only [ht]
    · simp only [Pi.single_eq_of_ne hkj, add_zero, le_refl]
  linarith only [this, hk]

section Domain

variable [NeZero n] (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_bdd : Bornology.IsBounded U)
  (hxU : ∀ i, x i ∈ U)

include hU_open hU_conv hU_bdd hxU

omit hU_conv hU_bdd [NeZero n] in
theorem volume_alexCell_ne_top (j : Fin N) : volume (alexCell U x h j) ≠ ∞ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open (x j) (hxU j)
  refine ne_top_of_le_ne_top (measure_closedBall_lt_top (x := (0 : Space n))
    (r := 2 * |h j| / r)).ne (measure_mono fun p hp ↦ ?_)
  have := half_mul_norm_le_of_forall_inner_sub_le hr hball (p := p) (c := h j) fun z hz ↦ by
    have := hp.1 z hz
    rw [inner_sub_right]
    linarith only [this]
  rw [mem_closedBall, dist_zero_right, le_div_iff₀ hr]
  have := le_abs_self (h j)
  nlinarith only [this, ‹r / 2 * ‖p‖ ≤ h j›]

omit hU_conv hU_bdd in
theorem volume_alexCell_zero (j : Fin N) : volume (alexCell U x 0 j) = 0 := by
  refine measure_mono_null (fun p hp ↦ ?_) (measure_singleton (0 : Space n))
  refine eq_zero_of_forall_inner_sub_nonpos hU_open (hxU j) fun z hz ↦ ?_
  have := hp.1 z hz
  simp only [Pi.zero_apply, zero_add] at this
  rw [inner_sub_right]
  linarith only [this]

omit [NeZero n] hU_open hU_conv hU_bdd in
theorem alexCell_inter_subset (hx : Function.Injective x) {i j : Fin N} (hij : i ≠ j) :
    alexCell U x h i ∩ alexCell U x h j ⊆ multiSlopes U (alexEnvelope U x h) := by
  rintro p ⟨hpi, hpj⟩
  exact ⟨x i, hxU i, x j, hxU j, hx.ne hij,
    (alexEnvelope_node_eq_and_support hxU hpi).2, (alexEnvelope_node_eq_and_support hxU hpj).2⟩

open scoped Classical in
/-- The Alexandrov measure of the envelope: the cells of the nodes in `E`. -/
theorem volume_subgradientImage_alexEnvelope (hx : Function.Injective x) (E : Set (Space n)) :
    volume (subgradientImage U (alexEnvelope U x h) E) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ x j ∈ E), volume (alexCell U x h j) := by
  classical
  set s := Finset.univ.filter (fun j ↦ x j ∈ E)
  set S := ⋃ j ∈ s, alexCell U x h j
  have hnull := volume_multiSlopes_eq_zero hU_open (convexOn_alexEnvelope hU_conv (x := x) (h := h))
  have h1 : S ⊆ subgradientImage U (alexEnvelope U x h) E := by
    intro p hp
    simp only [S, mem_iUnion] at hp
    obtain ⟨j, hj, hpj⟩ := hp
    have hjE : x j ∈ E := (Finset.mem_filter.mp hj).2
    exact ⟨x j, ⟨hjE, hxU j⟩, (alexEnvelope_node_eq_and_support hxU hpj).2⟩
  have h2 : subgradientImage U (alexEnvelope U x h) E ⊆
      S ∪ multiSlopes U (alexEnvelope U x h) := by
    rintro p ⟨x₀, ⟨hx₀E, hx₀U⟩, hs⟩
    rcases support_alexEnvelope_cases hU_open hU_conv hU_bdd hxU hx₀U hs with
      ⟨j, hpj, hsj⟩ | hm
    · by_cases hxj : x j = x₀
      · left
        simp only [S, mem_iUnion]
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj ▸ hx₀E⟩, hpj⟩
      · right
        exact ⟨x₀, hx₀U, x j, hxU j, Ne.symm hxj, hs, hsj⟩
    · exact Or.inr hm
  have heq : volume (subgradientImage U (alexEnvelope U x h) E) = volume S := by
    refine le_antisymm ?_ (measure_mono h1)
    calc _ ≤ volume (S ∪ multiSlopes U (alexEnvelope U x h)) := measure_mono h2
      _ ≤ volume S + volume (multiSlopes U (alexEnvelope U x h)) := measure_union_le _ _
      _ = volume S := by rw [hnull, add_zero]
  rw [heq]
  refine measure_biUnion_finset₀ (fun i _ j _ hij ↦ ?_)
    (fun j _ ↦ (isClosed_alexCell j).measurableSet.nullMeasurableSet)
  exact measure_mono_null (alexCell_inter_subset hxU hx hij) hnull

/-- Off a null set, the cell is the strict cell. -/
theorem volume_alexCell_diff_strict (hx : Function.Injective x) (j : Fin N) :
    volume (alexCell U x h j \ alexCellStrict U x h j) = 0 := by
  have hnull := volume_multiSlopes_eq_zero hU_open (convexOn_alexEnvelope hU_conv (x := x) (h := h))
  refine measure_mono_null (t := multiSlopes U (alexEnvelope U x h) ∪ {0})
    (fun p hp ↦ ?_) (measure_union_null hnull (measure_singleton _))
  obtain ⟨hp, hns⟩ := hp
  have hcompact : IsCompact (closure U) := hU_bdd.isCompact_closure
  obtain ⟨y, hy, hymax⟩ := hcompact.exists_isMaxOn ⟨x j, subset_closure (hxU j)⟩
    (continuous_const.inner continuous_id).continuousOn (f := fun z : Space n ↦ ⟪p, z⟫_ℝ)
  have hycl : ⟪p, y⟫_ℝ ≤ h j + ⟪p, x j⟫_ℝ := by
    have hcl : IsClosed {z : Space n | ⟪p, z⟫_ℝ ≤ h j + ⟪p, x j⟫_ℝ} :=
      isClosed_le (continuous_const.inner continuous_id) continuous_const
    exact hcl.closure_subset_iff.mpr (fun z hz ↦ hp.1 z hz) hy
  by_cases hg0 : ⟪p, y⟫_ℝ < h j + ⟪p, x j⟫_ℝ
  · by_cases hgi : ∀ i, i ≠ j → h i + ⟪p, x i⟫_ℝ < h j + ⟪p, x j⟫_ℝ
    · exfalso
      obtain ⟨ε, hε, hεle⟩ := exists_pos_le_of_finite
        (fun i : {i // i ≠ j} ↦ h j + ⟪p, x j⟫_ℝ - (h i + ⟪p, x i⟫_ℝ))
        (fun i ↦ sub_pos.mpr (hgi i i.2))
      refine hns ⟨min ε (h j + ⟪p, x j⟫_ℝ - ⟪p, y⟫_ℝ), lt_min hε (sub_pos.mpr hg0),
        fun z hz ↦ ?_, fun i hi ↦ ?_⟩
      · have h1 : ⟪p, z⟫_ℝ ≤ ⟪p, y⟫_ℝ := hymax (subset_closure hz)
        have h2 := min_le_right ε (h j + ⟪p, x j⟫_ℝ - ⟪p, y⟫_ℝ)
        linarith only [h1, h2]
      · have h1 := hεle ⟨i, hi⟩
        have h2 := min_le_left ε (h j + ⟪p, x j⟫_ℝ - ⟪p, y⟫_ℝ)
        simp only at h1
        linarith only [h1, h2]
    · push Not at hgi
      obtain ⟨i, hij, hle⟩ := hgi
      have heqi : h i + ⟪p, x i⟫_ℝ = h j + ⟪p, x j⟫_ℝ := le_antisymm (hp.2 i) hle
      have hpi : p ∈ alexCell U x h i :=
        ⟨fun z hz ↦ heqi ▸ hp.1 z hz, fun k ↦ heqi ▸ hp.2 k⟩
      exact Or.inl (alexCell_inter_subset hxU hx hij ⟨hpi, hp⟩)
  · have heq : ⟪p, y⟫_ℝ = h j + ⟪p, x j⟫_ℝ := le_antisymm hycl (not_lt.mp hg0)
    obtain ⟨hnode, hsupp⟩ := alexEnvelope_node_eq_and_support hxU hp
    by_cases hyx : y = x j
    · right
      rw [hyx] at heq
      have hj0 : h j = 0 := by linarith only [heq]
      refine eq_zero_of_forall_inner_sub_nonpos hU_open (hxU j) fun z hz ↦ ?_
      have := hp.1 z hz
      rw [inner_sub_right]
      linarith only [this, hj0]
    · left
      refine mem_multiSlopes_of_midpoint hU_open hU_conv (convexOn_closure_alexEnvelope hU_conv)
        (fun z hz ↦ alexEnvelope_nonpos hz) (hxU j) hy hyx hsupp ?_
      rw [hnode, inner_sub_right]
      linarith only [heq]

/-- Lower semicontinuity of the cell volume in the heights. -/
theorem volume_alexCell_le_of_tendsto (hx : Function.Injective x) {H : ℕ → Fin N → ℝ}
    (hH : Tendsto H atTop (𝓝 h)) {a : ℝ≥0∞} (j : Fin N)
    (hle : ∀ m, volume (alexCell U x (H m) j) ≤ a) : volume (alexCell U x h j) ≤ a := by
  set G : ℕ → Set (Space n) := fun N ↦ ⋂ m, ⋂ (_ : N ≤ m), alexCell U x (H m) j
  have hGmono : Monotone G := by
    intro N₁ N₂ hN p hp
    simp only [G, mem_iInter] at hp ⊢
    exact fun m hm ↦ hp m (hN.trans hm)
  have hstrict : alexCellStrict U x h j ⊆ ⋃ N, G N := by
    rintro p ⟨η, hη, h1, h2⟩
    have hev : ∀ᶠ m in atTop, ∀ i, H m i ∈ ball (h i) (η / 2) := by
      refine eventually_all.mpr fun i ↦ ?_
      exact (tendsto_pi_nhds.mp hH i).eventually (ball_mem_nhds _ (half_pos hη))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    refine mem_iUnion.mpr ⟨N₀, ?_⟩
    simp only [G, mem_iInter]
    intro m hm
    have hb := hN₀ m hm
    have hbi (i : Fin N) : |H m i - h i| < η / 2 := by
      have := hb i
      rwa [mem_ball, Real.dist_eq] at this
    have hj := abs_lt.mp (hbi j)
    refine ⟨fun z hz ↦ ?_, fun i ↦ ?_⟩
    · have := h1 z hz
      linarith only [this, hj.1, hη]
    · by_cases hij : i = j
      · rw [hij]
      · have := h2 i hij
        have hi := abs_lt.mp (hbi i)
        linarith only [this, hi.2, hj.1]
  have hdiff := volume_alexCell_diff_strict hU_open hU_conv hU_bdd hxU hx (h := h) j
  calc volume (alexCell U x h j)
      ≤ volume (alexCellStrict U x h j ∪ (alexCell U x h j \ alexCellStrict U x h j)) :=
        measure_mono fun p hp ↦ by
          by_cases hps : p ∈ alexCellStrict U x h j
          · exact Or.inl hps
          · exact Or.inr ⟨hp, hps⟩
    _ ≤ volume (alexCellStrict U x h j) +
        volume (alexCell U x h j \ alexCellStrict U x h j) := measure_union_le _ _
    _ = volume (alexCellStrict U x h j) := by rw [hdiff, add_zero]
    _ ≤ volume (⋃ N, G N) := measure_mono hstrict
    _ = ⨆ N, volume (G N) := hGmono.measure_iUnion
    _ ≤ a := iSup_le fun N ↦ (measure_mono fun p hp ↦ by
          simp only [G, mem_iInter] at hp
          exact hp N le_rfl).trans (hle N)

omit hU_conv hU_bdd [NeZero n] in
/-- Upper semicontinuity of the own cell when its height increases. -/
theorem exists_volume_alexCell_single_lt {a : ℝ≥0∞} (j : Fin N)
    (hlt : volume (alexCell U x h j) < a) :
    ∃ t > 0, volume (alexCell U x (h + Pi.single (M := fun _ : Fin N ↦ ℝ) j t) j) < a := by
  set A : ℕ → Set (Space n) := fun m ↦
    alexCell U x (h + Pi.single (M := fun _ : Fin N ↦ ℝ) j (1 / ((m : ℝ) + 1))) j
  have hne (t : ℝ) (i : Fin N) (hi : i ≠ j) :
      (h + Pi.single (M := fun _ : Fin N ↦ ℝ) j t) i = h i := by
    simp only [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]
  have hjj (t : ℝ) : (h + Pi.single (M := fun _ : Fin N ↦ ℝ) j t) j = h j + t := by
    simp only [Pi.add_apply, Pi.single_eq_same]
  have hanti : Antitone A := by
    intro m₁ m₂ hm
    refine alexCell_mono_self (fun i hi ↦ by rw [hne _ i hi, hne _ i hi]) ?_
    rw [hjj, hjj]
    gcongr
  have hinter : (⋂ m, A m) ⊆ alexCell U x h j := by
    intro p hp
    simp only [A, mem_iInter] at hp
    have hlim : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine ⟨fun z hz ↦ ?_, fun i ↦ ?_⟩
    · have hl2 : Tendsto (fun m : ℕ ↦ h j + 1 / ((m : ℝ) + 1) + ⟪p, x j⟫_ℝ) atTop
          (𝓝 (h j + ⟪p, x j⟫_ℝ)) := by
        simpa only [add_zero] using
          ((tendsto_const_nhds (x := h j)).add hlim).add (tendsto_const_nhds (x := ⟪p, x j⟫_ℝ))
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds hl2 fun m ↦ ?_
      have := (hp m).1 z hz
      rwa [hjj] at this
    · by_cases hij : i = j
      · rw [hij]
      · have hl2 : Tendsto (fun m : ℕ ↦ h j + 1 / ((m : ℝ) + 1) + ⟪p, x j⟫_ℝ) atTop
            (𝓝 (h j + ⟪p, x j⟫_ℝ)) := by
          simpa only [add_zero] using
            ((tendsto_const_nhds (x := h j)).add hlim).add (tendsto_const_nhds (x := ⟪p, x j⟫_ℝ))
        refine le_of_tendsto_of_tendsto' tendsto_const_nhds hl2 fun m ↦ ?_
        have := (hp m).2 i
        rwa [hjj, hne _ i hij] at this
  have hlim := tendsto_measure_iInter_atTop (μ := volume)
    (fun m ↦ (isClosed_alexCell j).measurableSet.nullMeasurableSet) hanti
    ⟨0, volume_alexCell_ne_top hU_open hxU j⟩
  have hlt' : volume (⋂ m, A m) < a := (measure_mono hinter).trans_lt hlt
  obtain ⟨m, hm⟩ := ((tendsto_order.1 hlim).2 a hlt').exists
  exact ⟨1 / ((m : ℝ) + 1), by positivity, hm⟩

omit hU_open hU_conv in
/-- Heights obeying the cell constraints are bounded above. -/
theorem exists_height_bound {a : Fin N → ℝ≥0∞} (ha : ∀ j, a j ≠ ∞) :
    ∃ Hmax : ℝ, 0 ≤ Hmax ∧ ∀ h : Fin N → ℝ, (∀ j, volume (alexCell U x h j) ≤ a j) →
      ∀ j, h j ≤ Hmax := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hU_bdd
  set D := max C 1
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_right _ _)
  set A := ∑ j, a j
  have hA : A ≠ ∞ := ENNReal.sum_ne_top.mpr fun j _ ↦ ha j
  set ω := (volume (ball (0 : Space n) 1)).toReal
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne
  set R₀ := A.toReal / ω + 1
  have hR₀ : 1 ≤ R₀ := by
    have : 0 ≤ A.toReal / ω := div_nonneg ENNReal.toReal_nonneg hω.le
    linarith only [this]
  refine ⟨D * R₀, by positivity, fun h hh j₀ ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have : Nonempty (Fin N) := ⟨j₀⟩
  obtain ⟨jm, hjm⟩ := Finite.exists_max h
  have hH : D * R₀ < h jm := hcon.trans_le (hjm j₀)
  have hball : ball (0 : Space n) R₀ ⊆ ⋃ i, alexCell U x h i := by
    intro p hp
    rw [mem_ball, dist_zero_right] at hp
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i ↦ h i + ⟪p, x i⟫_ℝ
    refine mem_iUnion.mpr ⟨i₀, fun z hz ↦ ?_, hi₀⟩
    have h1 : ⟪p, z - x jm⟫_ℝ ≤ ‖p‖ * ‖z - x jm‖ := real_inner_le_norm _ _
    have h2 : ‖z - x jm‖ ≤ D := by
      rw [← dist_eq_norm]
      exact (hC hz (hxU jm)).trans (le_max_left _ _)
    have h3 : ‖p‖ * ‖z - x jm‖ ≤ R₀ * D :=
      mul_le_mul hp.le h2 (norm_nonneg _) (by linarith only [hR₀])
    have h4 := hi₀ jm
    rw [inner_sub_right] at h1
    nlinarith only [h1, h3, h4, hH]
  have hvol : volume (ball (0 : Space n) R₀) ≤ A :=
    (measure_mono hball).trans ((measure_iUnion_fintype_le _ _).trans
      (Finset.sum_le_sum fun j _ ↦ hh j))
  rw [Measure.addHaar_ball _ _ (by linarith only [hR₀]), finrank_euclideanSpace,
    Fintype.card_fin] at hvol
  have hreal := ENNReal.toReal_mono hA hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  have hpow : R₀ ≤ R₀ ^ n := le_self_pow₀ hR₀ (NeZero.ne n)
  have hkey : (A.toReal / ω + 1) * ω ≤ A.toReal := by
    calc (A.toReal / ω + 1) * ω = R₀ * ω := rfl
      _ ≤ R₀ ^ n * ω := mul_le_mul_of_nonneg_right hpow hω.le
      _ ≤ A.toReal := hreal
  rw [add_mul, div_mul_cancel₀ _ hω.ne', one_mul] at hkey
  linarith only [hkey, hω]

/-- Heights with prescribed cell volumes. -/
theorem exists_heights (hx : Function.Injective x) {a : Fin N → ℝ≥0∞} (ha : ∀ j, a j ≠ ∞) :
    ∃ h : Fin N → ℝ, ∀ j, volume (alexCell U x h j) = a j := by
  obtain ⟨Hmax, hHmax, hbound⟩ := exists_height_bound hU_bdd hxU ha
  set K : Set (Fin N → ℝ) :=
    {h | h ∈ Set.pi univ (fun _ ↦ Icc 0 Hmax) ∧ ∀ j, volume (alexCell U x h j) ≤ a j}
  have hKc : IsCompact K := by
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset ?_
      fun h hh ↦ hh.1
    refine IsSeqClosed.isClosed fun H h hHK hlim ↦ ⟨?_, fun j ↦ ?_⟩
    · exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).mem_of_tendsto hlim
        (Eventually.of_forall fun m ↦ (hHK m).1)
    · exact volume_alexCell_le_of_tendsto hU_open hU_conv hU_bdd hxU hx hlim j
        fun m ↦ (hHK m).2 j
  have h0K : (0 : Fin N → ℝ) ∈ K := by
    refine ⟨fun j _ ↦ ⟨le_rfl, hHmax⟩, fun j ↦ ?_⟩
    rw [volume_alexCell_zero hU_open hxU j]
    exact zero_le
  obtain ⟨hs, hsK, hmax⟩ := hKc.exists_isMaxOn (f := fun h : Fin N → ℝ ↦ ∑ i, h i) ⟨0, h0K⟩
    (continuous_finsetSum _ fun i _ ↦ continuous_apply i).continuousOn
  refine ⟨hs, fun j ↦ le_antisymm (hsK.2 j) ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht, htlt⟩ := exists_volume_alexCell_single_lt hU_open hxU j hlt
  set h' := hs + Pi.single (M := fun _ : Fin N ↦ ℝ) j t
  have hcells : ∀ i, volume (alexCell U x h' i) ≤ a i := by
    intro i
    by_cases hij : i = j
    · rw [hij]
      exact htlt.le
    · exact (measure_mono (alexCell_single_subset hij ht.le)).trans (hsK.2 i)
  have hh'K : h' ∈ K := by
    refine ⟨fun i _ ↦ ⟨?_, hbound h' hcells i⟩, hcells⟩
    have h1 := (hsK.1 i (mem_univ i)).1
    have h2 : 0 ≤ Pi.single (M := fun _ ↦ ℝ) j t i := by
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same]
        exact ht.le
      · simp only [Pi.single_eq_of_ne hij, le_refl]
    simp only [h', Pi.add_apply]
    linarith only [h1, h2]
  have hle : ∑ i, h' i ≤ ∑ i, hs i := hmax hh'K
  have hsum : ∑ i, h' i = ∑ i, hs i + t := by
    simp only [h', Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.mem_univ, ite_true]
  linarith only [hle, hsum, ht]

open scoped Classical in
/-- **Discrete Alexandrov solutions** (Figalli, Theorem 2.12). -/
theorem exists_discrete_alexandrov_solution (hx : Function.Injective x) {a : Fin N → ℝ≥0∞}
    (ha : ∀ j, a j ≠ ∞) :
    ∃ u : Space n → ℝ, ContinuousOn u (closure U) ∧ ConvexOn ℝ U u ∧
      (∀ y ∈ frontier U, u y = 0) ∧ (∀ z ∈ closure U, u z ≤ 0) ∧
      ∀ E : Set (Space n), volume (subgradientImage U u E) =
        ∑ j ∈ Finset.univ.filter (fun j ↦ x j ∈ E), a j := by
  obtain ⟨h, hh⟩ := exists_heights hU_open hU_conv hU_bdd hxU hx ha
  refine ⟨alexEnvelope U x h, continuousOn_alexEnvelope hU_open hU_conv hxU,
    convexOn_alexEnvelope hU_conv, fun y hy ↦ alexEnvelope_frontier hU_open hU_conv hxU hy,
    fun z hz ↦ alexEnvelope_nonpos hz, fun E ↦ ?_⟩
  rw [volume_subgradientImage_alexEnvelope hU_open hU_conv hU_bdd hxU hx E]
  exact Finset.sum_congr rfl fun j _ ↦ hh j

end Domain

end MongeAmpere
