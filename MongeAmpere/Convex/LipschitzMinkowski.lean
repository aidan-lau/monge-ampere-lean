/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sequences

/-!
# Standard convexity facts: interior Lipschitz bound and Minkowski–Carathéodory

Facts F2 (`F:lip`) and F5 (`F:mink`).

## Main results

* `MongeAmpere.norm_le_div_of_forall_inner_le`, `MongeAmpere.norm_le_div_of_lt_infDist_compl`
  (`F:lip`, first half): a subgradient `p` of `u` at `x` has `‖p‖ ≤ M / s` when the
  oscillation of `u` on `U` is at most `M` and `x` is at distance more than `s` from the
  complement of `U`.
* `MongeAmpere.sub_le_div_mul_dist_of_convexOn`, `MongeAmpere.lipschitzOnWith_of_ball_subset`,
  `MongeAmpere.lipschitzOnWith_setOf_lt_infDist_compl` (`F:lip`, second half): a convex
  function with oscillation at most `M` on `U` is `M / s`-Lipschitz on
  `{x | s < infDist x Uᶜ}`.
* `MongeAmpere.convexHull_extremePoints_eq_of_isCompact` (`F:mink`, Minkowski): a compact convex
  set in a finite-dimensional real inner product space is the convex hull of its extreme
  points.
* `MongeAmpere.exists_pos_convex_combination_extremePoints`,
  `MongeAmpere.minkowski_caratheodory` (`F:mink`, Carathéodory): every point of such a set is
  a convex combination, with positive weights, of at most `dim + 1` extreme points.

The subgradient condition `p ∈ ∂u(x)` is written out as `∀ y ∈ U, u x + ⟪p, y - x⟫_ℝ ≤ u y`,
which is the body of `MongeAmpere.IsSupportingAt U u x p`. The distance to the complement,
`dist(x, ℝⁿ ∖ U)`, is `Metric.infDist x Uᶜ`, and `osc_U u ≤ M` is
`∀ y ∈ U, ∀ z ∈ U, u y - u z ≤ M`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### `F:lip` -/

/-- If `a * s' ≤ c` for all `s' ∈ (0, s)` then `a * s ≤ c`. -/
private theorem mul_le_of_forall_lt {a c s : ℝ} (hs : 0 < s)
    (h : ∀ s', 0 < s' → s' < s → a * s' ≤ c) : a * s ≤ c := by
  have ht : Tendsto (fun s' : ℝ => a * s') (𝓝[<] s) (𝓝 (a * s)) :=
    ((continuous_const.mul continuous_id).tendsto s).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT hs] with s' hs' using h s' hs'.1 hs'.2

/-- A point at distance more than `s` from the complement of `U` has `ball x s ⊆ U`. -/
theorem ball_subset_of_lt_infDist_compl {α : Type*} [PseudoMetricSpace α] {U : Set α} {x : α}
    {s : ℝ} (hx : s < infDist x Uᶜ) : ball x s ⊆ U := by
  intro y hy
  by_contra hyU
  have h1 : infDist x Uᶜ ≤ dist x y := infDist_le_dist_of_mem hyU
  rw [mem_ball, dist_comm] at hy
  linarith

/-- **Interior gradient bound** (`F:lip`, first half; ball form). If the oscillation of `u` on
`U` is at most `M`, `ball x s ⊆ U`, and `p` is a subgradient of `u` at `x` on `U`, then
`‖p‖ ≤ M / s`. Convexity of `u` is not needed for this half. -/
theorem norm_le_div_of_forall_inner_le {U : Set E} {u : E → ℝ} {M s : ℝ} {x p : E}
    (hs : 0 < s) (hball : ball x s ⊆ U) (hosc : ∀ y ∈ U, ∀ z ∈ U, u y - u z ≤ M)
    (hp : ∀ y ∈ U, u x + ⟪p, y - x⟫_ℝ ≤ u y) : ‖p‖ ≤ M / s := by
  have hxU : x ∈ U := hball (mem_ball_self hs)
  rw [le_div_iff₀ hs]
  rcases eq_or_ne p 0 with rfl | hp0
  · have := hosc x hxU x hxU
    simpa using this
  have hnp : 0 < ‖p‖ := norm_pos_iff.2 hp0
  refine mul_le_of_forall_lt hs fun s' hs'0 hs's => ?_
  have hz : x + (s' / ‖p‖) • p ∈ U := by
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (div_nonneg hs'0.le hnp.le), div_mul_cancel₀ _ hnp.ne']
    exact hs's
  have h1 := hp _ hz
  have h2 := hosc _ hz x hxU
  have h3 : ⟪p, x + (s' / ‖p‖) • p - x⟫_ℝ = ‖p‖ * s' := by
    rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  linarith

/-- **Interior gradient bound** (`F:lip`, first half; source form). If `osc_U u ≤ M`,
`dist(x, ℝⁿ ∖ U) > s > 0`, and `p ∈ ∂u(x)`, then `|p| ≤ M / s`. -/
theorem norm_le_div_of_lt_infDist_compl {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {M s : ℝ} {x p : EuclideanSpace ℝ (Fin n)}
    (hs : 0 < s) (hx : s < infDist x Uᶜ) (hosc : ∀ y ∈ U, ∀ z ∈ U, u y - u z ≤ M)
    (hp : ∀ y ∈ U, u x + ⟪p, y - x⟫_ℝ ≤ u y) : ‖p‖ ≤ M / s :=
  norm_le_div_of_forall_inner_le hs (ball_subset_of_lt_infDist_compl hx) hosc hp

/-- **One-sided interior Lipschitz bound** (`F:lip`, second half). If `u` is convex on `U` with
oscillation at most `M`, `ball x s ⊆ U` and `y ∈ U`, then `u x - u y ≤ M / s * dist x y`. -/
theorem sub_le_div_mul_dist_of_convexOn {U : Set E} {u : E → ℝ} {M s : ℝ} {x y : E}
    (hu : ConvexOn ℝ U u) (hs : 0 < s) (hosc : ∀ y ∈ U, ∀ z ∈ U, u y - u z ≤ M)
    (hx : ball x s ⊆ U) (hy : y ∈ U) : u x - u y ≤ M / s * dist x y := by
  have hxU : x ∈ U := hx (mem_ball_self hs)
  rw [div_mul_eq_mul_div, le_div_iff₀ hs]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hd : 0 < dist x y := dist_pos.2 hxy
  refine mul_le_of_forall_lt hs fun s' hs'0 hs's => ?_
  set c : ℝ := s' / dist x y with hc
  have hc0 : 0 < c := div_pos hs'0 hd
  have hz : x + c • (x - y) ∈ U := by
    refine hx ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc0.le,
      ← dist_eq_norm, hc, div_mul_cancel₀ _ hd.ne']
    exact hs's
  have hcomb : (c / (1 + c)) • y + (1 / (1 + c)) • (x + c • (x - y)) = x := by
    have h1c : (1 + c) ≠ 0 := by positivity
    match_scalars <;> field_simp
    ring
  have hconv : u ((c / (1 + c)) • y + (1 / (1 + c)) • (x + c • (x - y))) ≤
      (c / (1 + c)) • u y + (1 / (1 + c)) • u (x + c • (x - y)) :=
    hu.2 hy hz (by positivity) (by positivity) (by field_simp; ring)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconv
  have h2 := hosc _ hz x hxU
  have h3 : (1 + c) * u x ≤ c * u y + u (x + c • (x - y)) := by
    have h1c : (0 : ℝ) < 1 + c := by positivity
    have := mul_le_mul_of_nonneg_left hconv h1c.le
    have e : (1 + c) * (c / (1 + c) * u y + 1 / (1 + c) * u (x + c • (x - y))) =
        c * u y + u (x + c • (x - y)) := by
      field_simp
    linarith
  have h4 : c * (u x - u y) ≤ M := by linarith
  have h5 : c * (u x - u y) * dist x y = (u x - u y) * s' := by
    rw [hc]; field_simp
  calc (u x - u y) * s' = c * (u x - u y) * dist x y := h5.symm
    _ ≤ M * dist x y := mul_le_mul_of_nonneg_right h4 hd.le

/-- **Interior Lipschitz bound** (`F:lip`, second half; ball form). If `u` is convex on `U`
with oscillation at most `M` and every point of `A` has `ball x s ⊆ U`, then `u` is
`M / s`-Lipschitz on `A`. -/
theorem lipschitzOnWith_of_ball_subset {U A : Set E} {u : E → ℝ} {M s : ℝ}
    (hu : ConvexOn ℝ U u) (hs : 0 < s) (hosc : ∀ y ∈ U, ∀ z ∈ U, u y - u z ≤ M)
    (hA : ∀ x ∈ A, ball x s ⊆ U) : LipschitzOnWith (M / s).toNNReal u A := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have hM : 0 ≤ M := by
    have := hosc x (hA x hx (mem_ball_self hs)) x (hA x hx (mem_ball_self hs))
    simpa using this
  rw [Real.coe_toNNReal _ (div_nonneg hM hs.le), Real.dist_eq, abs_sub_le_iff]
  refine ⟨sub_le_div_mul_dist_of_convexOn hu hs hosc (hA x hx) (hA y hy (mem_ball_self hs)), ?_⟩
  rw [dist_comm]
  exact sub_le_div_mul_dist_of_convexOn hu hs hosc (hA y hy) (hA x hx (mem_ball_self hs))

/-- **Interior Lipschitz bound** (`F:lip`, second half; source form). If `u` is convex on `U`
with `osc_U u ≤ M` and `s > 0`, then `u` is `M / s`-Lipschitz on
`{x : dist(x, ℝⁿ ∖ U) > s}`. -/
theorem lipschitzOnWith_setOf_lt_infDist_compl {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {M s : ℝ} (hu : ConvexOn ℝ U u) (hs : 0 < s)
    (hosc : ∀ y ∈ U, ∀ z ∈ U, u y - u z ≤ M) :
    LipschitzOnWith (M / s).toNNReal u {x | s < infDist x Uᶜ} :=
  lipschitzOnWith_of_ball_subset hu hs hosc fun _ hx => ball_subset_of_lt_infDist_compl hx

/-! ### `F:mink` -/

/-- A proper supporting hyperplane at a relative boundary point: if `b ∈ K`, `v` lies in the
direction space of `K`, and `b + ε • v ∉ K` for all `ε > 0`, then some nonzero `ν` in the
direction space of `K` has `⟪ν, y - b⟫ ≤ 0` on `K`. -/
private theorem exists_proper_support [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    (hc : Convex ℝ K) {b v : E} (hb : b ∈ K) (hv : v ∈ vectorSpan ℝ K)
    (hout : ∀ ε : ℝ, 0 < ε → b + ε • v ∉ K) :
    ∃ ν ∈ vectorSpan ℝ K, ν ≠ 0 ∧ ∀ y ∈ K, ⟪ν, y - b⟫_ℝ ≤ 0 := by
  have hpos : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  -- nearest points of `K` to the outside points `q j = b + (1 / (j + 1)) • v`
  have hproj : ∀ j : ℕ, ∃ p ∈ K, (∀ w ∈ K, ⟪b + (1 / ((j : ℝ) + 1)) • v - p, w - p⟫_ℝ ≤ 0) := by
    intro j
    obtain ⟨p, hpK, hp⟩ := exists_norm_eq_iInf_of_complete_convex ⟨b, hb⟩ hK.isComplete hc
      (b + (1 / ((j : ℝ) + 1)) • v)
    exact ⟨p, hpK, (norm_eq_iInf_iff_real_inner_le_zero hc hpK).1 hp⟩
  choose p hpK hp using hproj
  set q : ℕ → E := fun j => b + (1 / ((j : ℝ) + 1)) • v with hq
  have hqp : ∀ j, q j - p j ≠ 0 := fun j h => by
    have h' : q j = p j := sub_eq_zero.1 h
    refine hout _ (hpos j) ?_
    change q j ∈ K
    rw [h']
    exact hpK j
  -- `‖q j - p j‖ ≤ ‖q j - b‖`
  have hle : ∀ j, ‖q j - p j‖ ≤ ‖q j - b‖ := by
    intro j
    have h1 := hp j b hb
    have h2 : ‖q j - p j‖ ^ 2 = ⟪q j - p j, q j - b⟫_ℝ + ⟪q j - p j, b - p j⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel, real_inner_self_eq_norm_sq]
    have h3 : ⟪q j - p j, q j - b⟫_ℝ ≤ ‖q j - p j‖ * ‖q j - b‖ := real_inner_le_norm _ _
    have h4 : 0 < ‖q j - p j‖ := norm_pos_iff.2 (hqp j)
    have h5 : ‖q j - p j‖ * ‖q j - p j‖ ≤ ‖q j - p j‖ * ‖q j - b‖ := by nlinarith
    exact le_of_mul_le_mul_left h5 h4
  have hqb : Tendsto (fun j => q j - b) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => (1 / ((j : ℝ) + 1)) • v) atTop (𝓝 ((0 : ℝ) • v)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.smul_const v
    rw [zero_smul] at h1
    simpa [hq] using h1
  have hpb : Tendsto p atTop (𝓝 b) := by
    have h1 : Tendsto (fun j => q j - p j) atTop (𝓝 0) :=
      squeeze_zero_norm hle (tendsto_zero_iff_norm_tendsto_zero.1 hqb)
    have h2 : Tendsto (fun j => b + (q j - b) - (q j - p j)) atTop (𝓝 (b + 0 - 0)) :=
      (tendsto_const_nhds.add hqb).sub h1
    simpa using h2
  -- unit normals
  set ν : ℕ → E := fun j => ‖q j - p j‖⁻¹ • (q j - p j) with hν
  have hνs : ∀ j, ν j ∈ sphere (0 : E) 1 := fun j => by
    rw [mem_sphere_zero_iff_norm, hν, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hqp j))]
  have hνW : ∀ j, ν j ∈ vectorSpan ℝ K := fun j => by
    refine Submodule.smul_mem _ _ ?_
    have e : q j - p j = (b - p j) + (1 / ((j : ℝ) + 1)) • v := by rw [hq]; module
    rw [e]
    exact Submodule.add_mem _ (vsub_mem_vectorSpan ℝ hb (hpK j)) (Submodule.smul_mem _ _ hv)
  have hνK : ∀ j, ∀ y ∈ K, ⟪ν j, y - p j⟫_ℝ ≤ 0 := fun j y hy => by
    rw [hν, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) (hp j y hy)
  obtain ⟨ν₀, hν₀, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hνs
  refine ⟨ν₀, ?_, ?_, fun y hy => ?_⟩
  · exact (vectorSpan ℝ K).isClosed_of_finiteDimensional.mem_of_tendsto hlim
      (Eventually.of_forall fun j => hνW (φ j))
  · intro h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hν₀
    exact zero_ne_one hν₀
  · have h1 : Tendsto (fun j => ⟪ν (φ j), y - p (φ j)⟫_ℝ) atTop (𝓝 ⟪ν₀, y - b⟫_ℝ) :=
      hlim.inner (tendsto_const_nhds.sub (hpb.comp hφ.tendsto_atTop))
    exact le_of_tendsto h1 (Eventually.of_forall fun j => hνK (φ j) y hy)

/-- Minkowski's theorem, by strong induction on the dimension of the direction space. -/
private theorem subset_convexHull_extremePoints_aux [FiniteDimensional ℝ E] :
    ∀ (d : ℕ) (K : Set E), IsCompact K → Convex ℝ K →
      Module.finrank ℝ (vectorSpan ℝ K) = d → K ⊆ convexHull ℝ (K.extremePoints ℝ) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K hK hc hd x hx
  obtain ⟨e, he⟩ := hK.extremePoints_nonempty ⟨x, hx⟩
  have heK : e ∈ K := he.1
  rcases eq_or_ne x e with rfl | hxe
  · exact subset_convexHull ℝ _ he
  set v : E := x - e with hv
  have hv0 : v ≠ 0 := sub_ne_zero.2 hxe
  have hvW : v ∈ vectorSpan ℝ K := vsub_mem_vectorSpan ℝ hx heK
  -- the exit parameter of the ray from `e` through `x`
  set T : Set ℝ := {t | e + t • v ∈ K} with hT
  have hTc : IsClosed T := hK.isClosed.preimage (by fun_prop)
  have h1T : (1 : ℝ) ∈ T := by simp [hT, hv, hx]
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  have hTb : BddAbove T := by
    refine ⟨(C + ‖e‖) / ‖v‖, fun t ht => ?_⟩
    rw [le_div_iff₀ (norm_pos_iff.2 hv0)]
    have h1 : ‖t • v‖ ≤ ‖e + t • v‖ + ‖e‖ := by
      have := norm_sub_le (e + t • v) e
      rwa [add_sub_cancel_left] at this
    rw [norm_smul, Real.norm_eq_abs] at h1
    have h2 := hC _ ht
    have h3 : t * ‖v‖ ≤ |t| * ‖v‖ := mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg v)
    linarith
  set t₁ : ℝ := sSup T with ht₁
  have ht₁T : t₁ ∈ T := hTc.csSup_mem ⟨1, h1T⟩ hTb
  have h1t₁ : 1 ≤ t₁ := le_csSup hTb h1T
  set b : E := e + t₁ • v with hb
  have hbK : b ∈ K := ht₁T
  have hout : ∀ ε : ℝ, 0 < ε → b + ε • v ∉ K := by
    intro ε hε hmem
    have : t₁ + ε ∈ T := by
      change e + (t₁ + ε) • v ∈ K
      rwa [add_smul, ← add_assoc]
    linarith [le_csSup hTb this]
  obtain ⟨ν, hνW, hν0, hνK⟩ := exists_proper_support hK hc hbK hvW hout
  -- the exposed face of `K` in direction `ν`
  set F : Set E := {y ∈ K | ∀ z ∈ K, innerSL ℝ ν z ≤ innerSL ℝ ν y} with hF
  have hexp : IsExposed ℝ K F := fun _ => ⟨innerSL ℝ ν, rfl⟩
  have hbF : b ∈ F := by
    refine ⟨hbK, fun z hz => ?_⟩
    have := hνK z hz
    rw [inner_sub_right] at this
    simpa [innerSL_apply_apply] using this
  have hFle : vectorSpan ℝ F ≤ LinearMap.ker (innerSL ℝ ν : E →L[ℝ] ℝ).toLinearMap := by
    rw [vectorSpan_def]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, z, hz, rfl⟩
    have h1 := hy.2 z hz.1
    have h2 := hz.2 y hy.1
    simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, vsub_eq_sub,
      map_sub]
    linarith
  have hνF : ν ∉ vectorSpan ℝ F := fun h => by
    have := hFle h
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
      inner_self_eq_zero] at this
    exact hν0 this
  have hlt : vectorSpan ℝ F < vectorSpan ℝ K :=
    lt_of_le_of_ne (vectorSpan_mono ℝ hexp.subset) fun h => hνF (h ▸ hνW)
  have hfin : Module.finrank ℝ (vectorSpan ℝ F) < d :=
    hd ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hbhull : b ∈ convexHull ℝ (K.extremePoints ℝ) :=
    convexHull_mono hexp.isExtreme.extremePoints_subset_extremePoints
      (ih _ hfin F (hexp.isCompact hK) (hexp.convex hc) rfl hbF)
  have ht₁0 : t₁ ≠ 0 := by positivity
  have hseg : x ∈ segment ℝ e b := by
    refine ⟨1 - t₁⁻¹, t₁⁻¹, ?_, by positivity, by ring, ?_⟩
    · rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1t₁
    · rw [hb, smul_add, smul_smul, inv_mul_cancel₀ ht₁0, one_smul, hv]
      module
  exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ he) hbhull hseg

/-- **Minkowski's theorem** (`F:mink`). A compact convex set in a finite-dimensional real
inner product space is the convex hull of its extreme points. -/
theorem convexHull_extremePoints_eq_of_isCompact [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsCompact K) (hc : Convex ℝ K) : convexHull ℝ (K.extremePoints ℝ) = K :=
  (convexHull_min extremePoints_subset hc).antisymm
    (subset_convexHull_extremePoints_aux _ K hK hc rfl)

/-- **Minkowski–Carathéodory** (`F:mink`). Every point of a compact convex set `K` in a
finite-dimensional real inner product space is a convex combination, with positive weights, of
at most `finrank ℝ E + 1` extreme points of `K`. -/
theorem exists_pos_convex_combination_extremePoints [FiniteDimensional ℝ E] {K : Set E}
    (hK : IsCompact K) (hc : Convex ℝ K) {x : E} (hx : x ∈ K) :
    ∃ (m : ℕ) (θ : Fin m → ℝ) (p : Fin m → E), m ≤ Module.finrank ℝ E + 1 ∧
      (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1 ∧ (∀ i, p i ∈ K.extremePoints ℝ) ∧
      ∑ i, θ i • p i = x := by
  rw [← convexHull_extremePoints_eq_of_isCompact hK hc] at hx
  obtain ⟨ι, _, z, w, hz, hai, hw0, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hx
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, w ∘ e.symm, z ∘ e.symm, ?_, fun i => hw0 _, ?_,
    fun i => hz (mem_range_self _), ?_⟩
  · exact hai.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  · rw [← hw1]
    exact Equiv.sum_comp e.symm w
  · rw [← hsum]
    exact Equiv.sum_comp e.symm fun i => w i • z i

/-- **Minkowski–Carathéodory in `ℝⁿ`** (`F:mink`). A compact convex `K ⊆ ℝⁿ` is the convex hull
of its extreme points, and every point of `K` is a convex combination, with positive weights,
of at most `n + 1` extreme points. -/
theorem minkowski_caratheodory {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hc : Convex ℝ K) :
    convexHull ℝ (K.extremePoints ℝ) = K ∧
      ∀ x ∈ K, ∃ (m : ℕ) (θ : Fin m → ℝ) (p : Fin m → EuclideanSpace ℝ (Fin n)), m ≤ n + 1 ∧
        (∀ i, 0 < θ i) ∧ ∑ i, θ i = 1 ∧ (∀ i, p i ∈ K.extremePoints ℝ) ∧
        ∑ i, θ i • p i = x := by
  refine ⟨convexHull_extremePoints_eq_of_isCompact hK hc, fun x hx => ?_⟩
  simpa only [finrank_euclideanSpace_fin] using
    exists_pos_convex_combination_extremePoints hK hc hx

end MongeAmpere

end
