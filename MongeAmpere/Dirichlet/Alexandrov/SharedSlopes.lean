/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.AlexandrovMeasure.Basic
public import MongeAmpere.AlexandrovMeasure.CompactConjugate
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Subgradient images: shared slopes, closedness and limits

Tools for the Alexandrov Dirichlet problem (F8c):

* slopes supporting a convex function at two distinct points form a null set
  (`volume_multiSlopes_eq_zero`, via Rademacher for compact conjugates);
* subgradient images of compact sets are closed and pass to uniform limits;
* the subgradient image of a compact set under a uniformly bounded family is uniformly bounded.
-/

@[expose] public section

namespace MongeAmpere

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology Uniformity

variable {n : ℕ} {U : Set (Space n)} {v : Space n → ℝ}

/-- Slopes supporting `v` (relative to `U`) at two distinct points of `U`. -/
def multiSlopes (U : Set (Space n)) (v : Space n → ℝ) : Set (Space n) :=
  {p | ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ (∀ z ∈ U, v x + ⟪p, z - x⟫_ℝ ≤ v z) ∧
    ∀ z ∈ U, v y + ⟪p, z - y⟫_ℝ ≤ v z}

theorem exists_compact_exhaustion_of_isOpen_alex (hU : IsOpen U) :
    ∃ K : ℕ → Set (Space n), Monotone K ∧ (∀ i, IsCompact (K i)) ∧
      (∀ i, K i ⊆ U) ∧ (∀ x ∈ U, ∃ i, x ∈ K i) := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let C := CompactExhaustion.choice U
  refine ⟨fun i ↦ Subtype.val '' C i, fun i j hij ↦ image_mono (C.subset hij),
    fun i ↦ (C.isCompact i).image continuous_subtype_val, ?_, ?_⟩
  · rintro i _ ⟨x, _, rfl⟩
    exact x.property
  · intro x hx
    obtain ⟨i, hi⟩ := C.exists_mem ⟨x, hx⟩
    exact ⟨i, ⟨x, hx⟩, hi, rfl⟩

/-- Slopes shared by two distinct contact points form a null set. -/
theorem volume_multiSlopes_eq_zero (hU : IsOpen U) (hv : ConvexOn ℝ U v) :
    volume (multiSlopes U v) = 0 := by
  obtain ⟨K, hmono, hcompact, hsub, hcover⟩ := exists_compact_exhaustion_of_isOpen_alex hU
  have hcont (i : ℕ) : ContinuousOn v (K i) := (hv.continuousOn hU).mono (hsub i)
  have hsubset : multiSlopes U v ⊆
      ⋃ i, {p | (K i).Nonempty ∧ ¬ DifferentiableAt ℝ (compactConjugate (K i) v) p} := by
    rintro p ⟨x, hx, y, hy, hxy, hsx, hsy⟩
    obtain ⟨i, hxi⟩ := hcover x hx
    obtain ⟨j, hyj⟩ := hcover y hy
    have hxk : x ∈ K (max i j) := hmono (le_max_left i j) hxi
    have hyk : y ∈ K (max i j) := hmono (le_max_right i j) hyj
    refine mem_iUnion.mpr ⟨max i j, ⟨x, hxk⟩, fun hd ↦ hxy ?_⟩
    have hgx := eq_gradient_compactConjugate_of_isMaxOn (hcompact _) (hcont _)
      hxk (isMaxOn_of_support (hsub _) hsx) hd
    have hgy := eq_gradient_compactConjugate_of_isMaxOn (hcompact _) (hcont _)
      hyk (isMaxOn_of_support (hsub _) hsy) hd
    exact hgx.trans hgy.symm
  refine measure_mono_null hsubset (measure_iUnion_null fun i ↦ ?_)
  by_cases hi : (K i).Nonempty
  · have hae := ae_differentiableAt_compactConjugate (hcompact i) hi (hcont i)
    rw [ae_iff] at hae
    refine measure_mono_null (fun p hp ↦ ?_) hae
    exact hp.2
  · exact measure_mono_null (fun p hp ↦ (hi hp.1).elim) measure_empty

/-- A slope which supports at one point and is not shared lies outside `multiSlopes`:
if `v - ⟪p, ·⟫` takes its minimal value at another point, `p` is shared. -/
theorem mem_multiSlopes_of_eq {x y p : Space n} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (hs : ∀ z ∈ U, v x + ⟪p, z - x⟫_ℝ ≤ v z) (heq : v y = v x + ⟪p, y - x⟫_ℝ) :
    p ∈ multiSlopes U v := by
  refine ⟨x, hx, y, hy, hxy, hs, fun z hz ↦ ?_⟩
  have h1 := hs z hz
  have h2 : ⟪p, z - y⟫_ℝ = ⟪p, z - x⟫_ℝ - ⟪p, y - x⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    abel
  rw [heq, h2]
  linarith only [h1]

/-- Reindexing a uniformly convergent sequence along a sequence tending to infinity. -/
theorem tendstoUniformlyOn_comp_atTop {F : ℕ → Space n → ℝ} {w : Space n → ℝ}
    {s : Set (Space n)} (hF : TendstoUniformlyOn F w atTop s) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : TendstoUniformlyOn (fun k ↦ F (φ k)) w atTop s :=
  fun u hu ↦ hφ.eventually (hF u hu)

/-- Supporting slopes over a compact set pass to uniform limits. -/
theorem mem_subgradientImage_of_tendsto {F : ℕ → Space n → ℝ} {w : Space n → ℝ}
    {K : Set (Space n)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hF : TendstoUniformlyOn F w atTop U) (hw : ContinuousOn w U)
    {p : Space n} {q : ℕ → Space n} (hq : Tendsto q atTop (𝓝 p))
    (hmem : ∀ k, q k ∈ subgradientImage U (F k) K) : p ∈ subgradientImage U w K := by
  choose x hx hsupp using hmem
  obtain ⟨x₀, hx₀K, φ, hφ, hlim⟩ := hK.tendsto_subseq fun k ↦ (hx k).1
  have hx₀U : x₀ ∈ U := hKU hx₀K
  refine ⟨x₀, ⟨hx₀K, hx₀U⟩, fun z hz ↦ ?_⟩
  have hFφ := tendstoUniformlyOn_comp_atTop hF hφ.tendsto_atTop
  have hwithin : Tendsto (x ∘ φ) atTop (𝓝[U] x₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun k ↦ (hx (φ k)).2⟩
  have hval : Tendsto (fun k ↦ F (φ k) ((x ∘ φ) k)) atTop (𝓝 (w x₀)) :=
    hFφ.tendsto_comp (hw x₀ hx₀U) hwithin
  have hinner : Tendsto (fun k ↦ ⟪q (φ k), z - x (φ k)⟫_ℝ) atTop (𝓝 ⟪p, z - x₀⟫_ℝ) :=
    (hq.comp hφ.tendsto_atTop).inner (tendsto_const_nhds.sub hlim)
  have hright : Tendsto (fun k ↦ F (φ k) z) atTop (𝓝 (w z)) := hFφ.tendsto_at hz
  exact le_of_tendsto_of_tendsto' (hval.add hinner) hright fun k ↦ hsupp (φ k) z hz

theorem tendstoUniformlyOn_const_self (w : Space n → ℝ) (s : Set (Space n)) :
    TendstoUniformlyOn (fun _ : ℕ ↦ w) w atTop s :=
  fun _ hu ↦ Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hu

/-- The subgradient image of a compact subset of the domain is closed. -/
theorem isClosed_subgradientImage {K : Set (Space n)} (hK : IsCompact K) (hKU : K ⊆ U)
    (hv : ContinuousOn v U) : IsClosed (subgradientImage U v K) := by
  refine IsSeqClosed.isClosed fun q p hq hlim ↦ ?_
  exact mem_subgradientImage_of_tendsto hK hKU (tendstoUniformlyOn_const_self v U) hv hlim hq

/-- Slopes over a compact subset of an open domain are bounded in terms of a bound on the
function. -/
theorem exists_subgradientImage_subset_closedBall {K : Set (Space n)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (M : ℝ) :
    ∃ R : ℝ, ∀ u : Space n → ℝ, (∀ z ∈ U, |u z| ≤ M) →
      subgradientImage U u K ⊆ closedBall 0 R := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun u _ ↦ by simp⟩
  obtain ⟨r, hr, hthick⟩ := hK.exists_cthickening_subset_open hU hKU
  refine ⟨(M + M) / r, fun u hu ↦ ?_⟩
  rintro p ⟨x, ⟨hxK, hxU⟩, hp⟩
  have hball : closedBall x r ⊆ U :=
    (Metric.closedBall_subset_cthickening hxK r).trans hthick
  rw [mem_closedBall, dist_zero_right]
  refine norm_support_le_div_of_closedBall hr ?_ hball (fun z hz ↦ ?_) hp
  · have h1 := (abs_nonneg (u x)).trans (hu x hxU)
    linarith only [h1]
  · have h1 := abs_le.mp (hu z (hball hz))
    have h2 := abs_le.mp (hu x hxU)
    linarith only [h1.2, h2.1]

end MongeAmpere
