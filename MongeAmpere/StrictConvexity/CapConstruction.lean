/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import MongeAmpere.Convex.ConvexGeometry
public import MongeAmpere.Convex.ExposedPointsDense

/-!
# The cap construction in the proof of Theorem 1

Steps 1-3 (the geometric part) of the proof of Theorem 1 (`thm:1`). The data are an open convex set
`Ω` of a finite-dimensional real inner product space, a convex function `u ≥ 0` on `Ω` and an
extreme point `xbar` of the zero set `Z = {x ∈ Ω | u x = 0}`, which is assumed not to be a single
point. No viscosity or PDE notion occurs in this file.

## Main definitions

* `MongeAmpere.capHeight ν e s`: the affine function `y(x) = ⟪ν, x - e⟫ + s` of `thm1:step1`.
* `MongeAmpere.capSet Ω u ν e s ε`: the set `K_ε = {x ∈ Ω | u x ≤ ε y(x), 0 ≤ y(x)}` of
  `thm1:step2`.
* `MongeAmpere.IsCapData Ω u xbar r ν e s`: the output of Step 1 (radius, exposed point, unit
  normal and offset) in the form consumed by Step 2.

## Main results

* `MongeAmpere.convex_zeroSet`, `MongeAmpere.isClosed_inter_zeroSet`: `Z` is convex and closed
  in `Ω` (`thm:1#Z-convex-closed`; continuity of `u`, `thm:1#u-continuous`, is Mathlib's
  `ConvexOn.continuousOn`).
* `MongeAmpere.exists_isCapData`: Step 1 (`thm1:step1`).
* `MongeAmpere.convex_capSet`, `MongeAmpere.capSet_mono`, `MongeAmpere.iInter_capSet`,
  `MongeAmpere.IsCapData.exists_capSet_subset_ball`, `MongeAmpere.IsCapData.isCompact_capSet`,
  `MongeAmpere.IsCapData.mem_interior_capSet`, `MongeAmpere.IsCapData.exists_capHeight_le_add`:
  Step 2 (`thm1:step2`).
* `MongeAmpere.eq_of_mem_frontier_capSet`: `u = ε y` on `∂K_ε` (`thm1:step3#boundary-zero`).
* `MongeAmpere.exists_cap_data`: everything above packaged for the proof of Theorem 1.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The affine function `y(x) = ν · (x - E) + s` of `thm1:step1#halfspace`. -/
def capHeight (ν e : E) (s : ℝ) : E → ℝ := fun x => ⟪ν, x - e⟫_ℝ + s

/-- The set `K_ε = {x ∈ Ω : u(x) ≤ ε y(x), y(x) ≥ 0}` of `thm1:step2#Keps-def`. -/
def capSet (Ω : Set E) (u : E → ℝ) (ν e : E) (s ε : ℝ) : Set E :=
  {x ∈ Ω | u x ≤ ε * capHeight ν e s x ∧ 0 ≤ capHeight ν e s x}

variable {Ω : Set E} {u : E → ℝ} {ν e xbar : E} {s ε r : ℝ}

/-! ### The affine function `capHeight` -/

theorem capHeight_apply (ν e : E) (s : ℝ) (x : E) : capHeight ν e s x = ⟪ν, x - e⟫_ℝ + s := rfl

/-- `y(E) = s` (`thm1:step1#halfspace`). -/
@[simp]
theorem capHeight_self (ν e : E) (s : ℝ) : capHeight ν e s e = s := by
  simp [capHeight]

/-- `y` is continuous. -/
theorem continuous_capHeight (ν e : E) (s : ℝ) : Continuous (capHeight ν e s) := by
  unfold capHeight
  fun_prop

/-- `y` is affine: it commutes with convex combinations. -/
theorem capHeight_combo (ν e : E) (s : ℝ) (x y : E) {a b : ℝ} (hab : a + b = 1) :
    capHeight ν e s (a • x + b • y) = a * capHeight ν e s x + b * capHeight ν e s y := by
  have h : a • x + b • y - e = a • (x - e) + b • (y - e) := by
    calc a • x + b • y - e = a • x + b • y - (a • e + b • e) := by
          rw [← add_smul, hab, one_smul]
      _ = a • (x - e) + b • (y - e) := by
          simp only [smul_sub]
          abel
  simp only [capHeight, h, inner_add_right, inner_smul_right]
  linear_combination (-s) * hab

/-- The value of `y` along a ray from `E`. -/
theorem capHeight_add_smul (ν e : E) (s t : ℝ) (x : E) :
    capHeight ν e s (e + t • (x - e)) = t * ⟪ν, x - e⟫_ℝ + s := by
  simp [capHeight, inner_smul_right]

/-- For a unit normal, `y(x) ≤ |x - E| + s`. -/
theorem capHeight_le_dist_add (hν : ‖ν‖ = 1) (e : E) (s : ℝ) (x : E) :
    capHeight ν e s x ≤ dist x e + s := by
  have h := real_inner_le_norm ν (x - e)
  rw [hν, one_mul, ← dist_eq_norm] at h
  simpa [capHeight] using h

/-! ### The sets `K_ε` -/

theorem mem_capSet {x : E} :
    x ∈ capSet Ω u ν e s ε ↔ x ∈ Ω ∧ u x ≤ ε * capHeight ν e s x ∧ 0 ≤ capHeight ν e s x :=
  Iff.rfl

/-- `K_ε` is convex (`thm1:step2#Keps-convex-contains-E`): `u ≤ ε y` is a convex condition,
because `u` is convex and `y` is affine. -/
theorem convex_capSet (hu : ConvexOn ℝ Ω u) : Convex ℝ (capSet Ω u ν e s ε) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hu.1 hx.1 hy.1 ha hb hab, ?_, ?_⟩
  · rw [capHeight_combo ν e s x y hab]
    calc u (a • x + b • y) ≤ a • u x + b • u y := hu.2 hx.1 hy.1 ha hb hab
      _ = a * u x + b * u y := by simp only [smul_eq_mul]
      _ ≤ a * (ε * capHeight ν e s x) + b * (ε * capHeight ν e s y) :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
      _ = ε * (a * capHeight ν e s x + b * capHeight ν e s y) := by ring
  · rw [capHeight_combo ν e s x y hab]
    exact add_nonneg (mul_nonneg ha hx.2.2) (mul_nonneg hb hy.2.2)

/-- The sets `K_ε` decrease as `ε` decreases (`thm1:step2#nested`). -/
theorem capSet_mono {ε ε' : ℝ} (h : ε ≤ ε') : capSet Ω u ν e s ε ⊆ capSet Ω u ν e s ε' :=
  fun _ hx => ⟨hx.1, hx.2.1.trans (mul_le_mul_of_nonneg_right h hx.2.2), hx.2.2⟩

/-- For `u ≥ 0`, the set `K_0` is `Z ∩ {y ≥ 0}` (`thm1:step1#K0-compact`). -/
theorem capSet_zero (hu0 : ∀ x ∈ Ω, 0 ≤ u x) :
    capSet Ω u ν e s 0 = {x ∈ Ω | u x = 0 ∧ 0 ≤ capHeight ν e s x} := by
  ext x
  constructor
  · rintro ⟨hx, h1, h2⟩
    exact ⟨hx, le_antisymm (by simpa using h1) (hu0 x hx), h2⟩
  · rintro ⟨hx, h1, h2⟩
    exact ⟨hx, by simp [h1], h2⟩

/-- `⋂_ε K_ε = K_0` (`thm1:step2#nested`), the intersection being over any interval
`(0, ε₀)`. -/
theorem iInter_capSet {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ⋂ ε ∈ Ioo (0 : ℝ) ε₀, capSet Ω u ν e s ε = capSet Ω u ν e s 0 := by
  ext x
  simp only [mem_iInter]
  constructor
  · intro h
    have hx := h (ε₀ / 2) ⟨by positivity, by linarith⟩
    refine ⟨hx.1, ?_, hx.2.2⟩
    rw [zero_mul]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hc : 0 < capHeight ν e s x + 1 := by linarith [hx.2.2]
    have hpos : 0 < min (ε₀ / 2) (δ / (capHeight ν e s x + 1)) := lt_min (by positivity)
      (div_pos hδ hc)
    have hx' := h _ ⟨hpos, (min_le_left _ _).trans_lt (by linarith)⟩
    have h1 : min (ε₀ / 2) (δ / (capHeight ν e s x + 1)) * capHeight ν e s x
        ≤ δ / (capHeight ν e s x + 1) * capHeight ν e s x :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hx.2.2
    have h2 : δ / (capHeight ν e s x + 1) * capHeight ν e s x ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc]
      nlinarith
    linarith [hx'.2.1]
  · intro h ε hε
    exact capSet_mono hε.1.le h

/-- The zero-height point of `Z` lies in every `K_ε` (`thm1:step2#y-range`). -/
theorem mem_capSet_of_capHeight_eq_zero {z : E} (hz : z ∈ Ω) (huz : u z = 0)
    (hyz : capHeight ν e s z = 0) : z ∈ capSet Ω u ν e s ε :=
  ⟨hz, by rw [huz, hyz, mul_zero], hyz.ge⟩

/-! ### The zero set -/

/-- The zero set of a nonnegative convex function is convex (`thm:1#Z-convex-closed`). -/
theorem convex_zeroSet (hu : ConvexOn ℝ Ω u) (hu0 : ∀ x ∈ Ω, 0 ≤ u x) :
    Convex ℝ {x ∈ Ω | u x = 0} := by
  have h : {x ∈ Ω | u x = 0} = {x ∈ Ω | u x ≤ 0} := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.le⟩, fun hx => ⟨hx.1, le_antisymm hx.2 (hu0 x hx.1)⟩⟩
  rw [h]
  exact hu.convex_le 0

omit [InnerProductSpace ℝ E] in
/-- The zero set of a function continuous on `Ω` is closed in `Ω`, in the form: its
intersection with a closed subset of `Ω` is closed (`thm:1#Z-convex-closed`). -/
theorem isClosed_inter_zeroSet {B : Set E} (hB : IsClosed B) (hBΩ : B ⊆ Ω)
    (hcont : ContinuousOn u Ω) : IsClosed (B ∩ {x ∈ Ω | u x = 0}) := by
  have h : B ∩ {x ∈ Ω | u x = 0} = B ∩ u ⁻¹' {0} := by
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hBΩ hx.1, hx.2⟩⟩
  rw [h]
  exact (hcont.mono hBΩ).preimage_isClosed_of_isClosed hB isClosed_singleton

omit [InnerProductSpace ℝ E] in
/-- A function that is continuous and positive on a compact set (possibly empty) has a positive
lower bound there. This replaces the conventions `m = +∞`, `μ = +∞` of `thm1:step1#far-gap`
and `thm1:step2#eps-threshold` for empty sets. -/
theorem exists_pos_forall_le_of_isCompact {A : Set E} {f : E → ℝ} (hA : IsCompact A)
    (hf : ContinuousOn f A) (hpos : ∀ x ∈ A, 0 < f x) : ∃ μ > 0, ∀ x ∈ A, μ ≤ f x := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x, hx, hmin⟩ := hA.exists_isMinOn hne hf
    exact ⟨f x, hpos x hx, fun y hy => hmin hy⟩

/-! ### Open core and frontier of `K_ε` -/

/-- The set `{u < ε y, y > 0}` is open. -/
theorem isOpen_capSet_core (hΩo : IsOpen Ω) (hcont : ContinuousOn u Ω) :
    IsOpen {x ∈ Ω | u x < ε * capHeight ν e s x ∧ 0 < capHeight ν e s x} := by
  have h : {x ∈ Ω | u x < ε * capHeight ν e s x ∧ 0 < capHeight ν e s x} =
      (Ω ∩ (fun x => u x - ε * capHeight ν e s x) ⁻¹' Iio 0) ∩ capHeight ν e s ⁻¹' Ioi 0 := by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, sub_neg.2 hx.2.1⟩, hx.2.2⟩,
      fun hx => ⟨hx.1.1, sub_neg.1 hx.1.2, hx.2⟩⟩
  rw [h]
  exact ((hcont.sub (continuous_const.mul
    (continuous_capHeight ν e s)).continuousOn).isOpen_inter_preimage hΩo isOpen_Iio).inter
    (isOpen_Ioi.preimage (continuous_capHeight ν e s))

/-- The set `{u < ε y, y > 0}` lies in the interior of `K_ε` (`thm1:step2#interior-nonempty`,
`thm1:step3#boundary-zero`). -/
theorem capSet_core_subset_interior (hΩo : IsOpen Ω) (hcont : ContinuousOn u Ω) :
    {x ∈ Ω | u x < ε * capHeight ν e s x ∧ 0 < capHeight ν e s x} ⊆
      interior (capSet Ω u ν e s ε) :=
  interior_maximal (fun _ hx => ⟨hx.1, hx.2.1.le, hx.2.2.le⟩) (isOpen_capSet_core hΩo hcont)

/-- **`u = ε y` on `∂K_ε`** (`thm1:step3#boundary-zero`), for a closed `K_ε`: at a frontier
point either `y = 0`, where `0 ≤ u ≤ 0`, or `y > 0`, and then `u < ε y` would make the point
interior. -/
theorem eq_of_mem_frontier_capSet (hΩo : IsOpen Ω) (hcont : ContinuousOn u Ω)
    (hu0 : ∀ x ∈ Ω, 0 ≤ u x) (hcl : IsClosed (capSet Ω u ν e s ε)) {x : E}
    (hx : x ∈ frontier (capSet Ω u ν e s ε)) : u x = ε * capHeight ν e s x := by
  rw [hcl.frontier_eq] at hx
  obtain ⟨⟨hxΩ, h1, h2⟩, hni⟩ := hx
  rcases h2.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero] at h1 ⊢
    exact le_antisymm h1 (hu0 x hxΩ)
  · by_contra hne
    exact hni (capSet_core_subset_interior hΩo hcont ⟨hxΩ, lt_of_le_of_ne h1 hne, hpos⟩)

/-! ### Step 1 -/

/-- The output of Step 1 of the proof of Theorem 1 (`thm1:step1`): a radius `r` with
`closedBall xbar r ⊆ Ω`, a point `e` of the zero set within `r / 2` of `xbar`, a unit vector `ν`
and an offset `s > 0` such that the part of the zero set in the half space `{y ≥ 0}` lies within
`r / 2` of `xbar` and the zero set meets the hyperplane `{y = 0}`. -/
structure IsCapData (Ω : Set E) (u : E → ℝ) (xbar : E) (r : ℝ) (ν e : E) (s : ℝ) : Prop where
  /-- The radius is positive. -/
  r_pos : 0 < r
  /-- The closed ball of radius `r` about `xbar` lies in `Ω` (`thm1:step1#Zprime`). -/
  closedBall_subset : closedBall xbar r ⊆ Ω
  /-- `ν` is a unit vector (`thm1:step1#exposed-point`). -/
  norm_normal : ‖ν‖ = 1
  /-- `e ∈ Ω`. -/
  mem : e ∈ Ω
  /-- `u e = 0`. -/
  apply_eq_zero : u e = 0
  /-- `e` is within `r / 2` of `xbar` (`thm1:step1#exposed-point`). -/
  dist_lt : dist e xbar < r / 2
  /-- The offset is positive (`thm1:step1#halfspace`). -/
  s_pos : 0 < s
  /-- `K_0 = Z ∩ {y ≥ 0}` lies in the open ball of radius `r / 2` (`thm1:step1#K0-compact`). -/
  dist_lt_of_nonneg : ∀ x ∈ Ω, u x = 0 → 0 ≤ capHeight ν e s x → dist x xbar < r / 2
  /-- `Z ∩ {y = 0}` is nonempty (`thm1:step1#slice-nonempty`). -/
  exists_capHeight_eq_zero : ∃ z ∈ Ω, u z = 0 ∧ capHeight ν e s z = 0

variable [FiniteDimensional ℝ E]

/-- **Step 1 of the proof of Theorem 1** (`thm:1#contradiction-setup`, `thm1:step1#Zprime`,
`thm1:step1#Zprime-extreme-nontrivial`, `thm1:step1#exposed-point`, `thm1:step1#far-gap`,
`thm1:step1#halfspace`, `thm1:step1#K0-compact`, `thm1:step1#slice-nonempty`): near an extreme
point `xbar` of a zero set that is not a single point there is an exposed point `e` of
`Z ∩ closedBall xbar r` with unit normal `ν`, and an offset `s`, forming cap data. -/
theorem exists_isCapData (hΩo : IsOpen Ω) (hu : ConvexOn ℝ Ω u) (hu0 : ∀ x ∈ Ω, 0 ≤ u x)
    (hxbar : xbar ∈ {x ∈ Ω | u x = 0}.extremePoints ℝ) (hZ : ∀ x, {x ∈ Ω | u x = 0} ≠ {x}) :
    ∃ (r : ℝ) (ν e : E) (s : ℝ), IsCapData Ω u xbar r ν e s := by
  have hcont : ContinuousOn u Ω := hu.continuousOn hΩo
  have hZc : Convex ℝ {x ∈ Ω | u x = 0} := convex_zeroSet hu hu0
  have hxbarZ : xbar ∈ {x ∈ Ω | u x = 0} := hxbar.1
  -- the radius `r` and the compact convex set `Z' = Z ∩ closedBall xbar r`
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hΩo xbar hxbarZ.1
  obtain ⟨r, hr, hrρ⟩ : ∃ r : ℝ, 0 < r ∧ r < ρ := ⟨ρ / 2, by positivity, by linarith⟩
  have hcb : closedBall xbar r ⊆ Ω := (closedBall_subset_ball hrρ).trans hball
  have hZ'cl : IsClosed (closedBall xbar r ∩ {x ∈ Ω | u x = 0}) :=
    isClosed_inter_zeroSet isClosed_closedBall hcb hcont
  have hZ'cpt : IsCompact ({x ∈ Ω | u x = 0} ∩ closedBall xbar r) := by
    rw [inter_comm]
    exact (isCompact_closedBall xbar r).of_isClosed_subset hZ'cl inter_subset_left
  have hZ'cvx : Convex ℝ ({x ∈ Ω | u x = 0} ∩ closedBall xbar r) :=
    hZc.inter (convex_closedBall xbar r)
  have hxbarext : xbar ∈ ({x ∈ Ω | u x = 0} ∩ closedBall xbar r).extremePoints ℝ :=
    mem_extremePoints_inter hxbar (mem_closedBall_self hr.le)
  -- `Z'` has a point other than `xbar`
  obtain ⟨P, hPZ, hPne⟩ : ∃ P ∈ {x ∈ Ω | u x = 0}, P ≠ xbar := by
    by_contra h
    push Not at h
    exact hZ xbar (Set.eq_singleton_iff_unique_mem.2 ⟨hxbarZ, h⟩)
  have hZ'nt : ({x ∈ Ω | u x = 0} ∩ closedBall xbar r).Nontrivial := by
    have hd : 0 < dist P xbar := dist_pos.2 hPne
    have hmin : 0 < min r (dist P xbar) := lt_min hr hd
    obtain ⟨t, -, hmem, hdist⟩ := exists_add_smul_mem_dist_eq hZc hxbarZ hPZ
      (r := min r (dist P xbar)) (by simpa using hmin) (min_le_right _ _)
    refine ⟨_, ⟨hmem, ?_⟩, xbar, ⟨hxbarZ, mem_closedBall_self hr.le⟩, ?_⟩
    · rw [mem_closedBall, hdist]
      exact min_le_left _ _
    · intro h
      rw [h, dist_self] at hdist
      exact hmin.ne hdist
  -- the exposed point `e` with unit normal `ν`, and `z₁ ∈ Z' \ {e}`
  obtain ⟨e, he, ν, hde, hν1, hexp⟩ :=
    exists_exposed_unit_normal_near_extremePoint_of_nontrivial hZ'cpt hZ'cvx hZ'nt hxbarext
      (half_pos hr)
  obtain ⟨z₁, hz₁, hz₁e⟩ := hZ'nt.exists_ne e
  have hz₁neg : ⟪ν, z₁ - e⟫_ℝ < 0 := hexp z₁ hz₁ hz₁e
  -- the compact set `S` and the gap `m`
  have hScpt : IsCompact ((closedBall xbar r ∩ {x ∈ Ω | u x = 0}) ∩ {z | r / 2 ≤ dist z xbar}) :=
    (isCompact_closedBall xbar r).of_isClosed_subset
      (hZ'cl.inter (isClosed_le continuous_const (continuous_id.dist continuous_const)))
      (inter_subset_left.trans inter_subset_left)
  have hSpos : ∀ z ∈ (closedBall xbar r ∩ {x ∈ Ω | u x = 0}) ∩ {z | r / 2 ≤ dist z xbar},
      0 < -⟪ν, z - e⟫_ℝ := fun z hz => by
    have hze : z ≠ e := by
      rintro rfl
      exact absurd hde (not_lt.2 hz.2)
    exact neg_pos.2 (hexp z ⟨hz.1.2, hz.1.1⟩ hze)
  obtain ⟨m, hm, hmS⟩ := exists_pos_forall_le_of_isCompact hScpt
    (by fun_prop : Continuous fun z : E => -⟪ν, z - e⟫_ℝ).continuousOn hSpos
  have hfar : ∀ x ∈ {x ∈ Ω | u x = 0}, r / 2 ≤ dist x xbar → ⟪ν, x - e⟫_ℝ ≤ -m := by
    intro x hx hxd
    rcases le_or_gt (dist x xbar) r with hxr | hxr
    · linarith [hmS x ⟨⟨mem_closedBall.2 hxr, hx⟩, hxd⟩]
    · obtain ⟨t, ht, hmem, hdist⟩ := exists_add_smul_mem_dist_eq hZc he.1 hx (r := r)
        (by linarith) hxr.le
      have h1 := hmS _ ⟨⟨mem_closedBall.2 hdist.le, hmem⟩,
        show r / 2 ≤ dist (e + t • (x - e)) xbar by rw [hdist]; linarith⟩
      rw [add_sub_cancel_left, inner_smul_right] at h1
      by_contra hcon
      push Not at hcon
      have h2 : 0 < t * (⟪ν, x - e⟫_ℝ + m) := mul_pos ht.1 (by linarith)
      have h3 : 0 ≤ (1 - t) * m := mul_nonneg (by linarith [ht.2]) hm.le
      nlinarith
  -- the offset `s`
  have hminpos : 0 < min m (-⟪ν, z₁ - e⟫_ℝ) := lt_min hm (neg_pos.2 hz₁neg)
  obtain ⟨s, hs, hsm, hsz⟩ : ∃ s : ℝ, 0 < s ∧ s < m ∧ s < -⟪ν, z₁ - e⟫_ℝ :=
    ⟨min m (-⟪ν, z₁ - e⟫_ℝ) / 2, half_pos hminpos,
      (half_lt_self hminpos).trans_le (min_le_left _ _),
      (half_lt_self hminpos).trans_le (min_le_right _ _)⟩
  refine ⟨r, ν, e, s, hr, hcb, hν1, he.1.1, he.1.2, hde, hs, ?_, ?_⟩
  · intro x hxΩ hux hy
    by_contra hcon
    push Not at hcon
    have := hfar x ⟨hxΩ, hux⟩ hcon
    rw [capHeight_apply] at hy
    linarith
  · have ht0 : 0 ≤ s / (-⟪ν, z₁ - e⟫_ℝ) := (div_pos hs (by linarith)).le
    have ht1 : s / (-⟪ν, z₁ - e⟫_ℝ) ≤ 1 := (div_le_one (by linarith)).2 hsz.le
    have hmem := hZc.add_smul_sub_mem he.1 hz₁.1 ⟨ht0, ht1⟩
    refine ⟨_, hmem.1, hmem.2, ?_⟩
    rw [capHeight_add_smul]
    have hne : ⟪ν, z₁ - e⟫_ℝ ≠ 0 := hz₁neg.ne
    field_simp
    ring

/-! ### Step 2 -/

namespace IsCapData

omit [FiniteDimensional ℝ E] in
/-- On the closed ball, `y ≤ 2 r + s`; this explicit bound plays the role of
`Y = max y` in `thm1:step2#eps-threshold`. -/
theorem capHeight_le (h : IsCapData Ω u xbar r ν e s) {x : E} (hx : x ∈ closedBall xbar r) :
    capHeight ν e s x ≤ 2 * r + s := by
  have h1 := capHeight_le_dist_add h.norm_normal e s x
  have h2 := dist_triangle x xbar e
  have h3 := mem_closedBall.1 hx
  have h4 := h.dist_lt
  rw [dist_comm] at h4
  linarith [h.r_pos]

omit [FiniteDimensional ℝ E] in
/-- `E ∈ K_ε` (`thm1:step2#Keps-convex-contains-E`). -/
theorem self_mem_capSet (h : IsCapData Ω u xbar r ν e s) (hε : 0 ≤ ε) :
    e ∈ capSet Ω u ν e s ε := by
  refine ⟨h.mem, ?_, ?_⟩
  · rw [h.apply_eq_zero, capHeight_self]
    exact mul_nonneg hε h.s_pos.le
  · rw [capHeight_self]
    exact h.s_pos.le

omit [FiniteDimensional ℝ E] in
/-- `E` is an interior point of `K_ε` (`thm1:step2#interior-nonempty`). -/
theorem mem_interior_capSet (h : IsCapData Ω u xbar r ν e s) (hΩo : IsOpen Ω)
    (hcont : ContinuousOn u Ω) (hε : 0 < ε) : e ∈ interior (capSet Ω u ν e s ε) := by
  refine capSet_core_subset_interior hΩo hcont ⟨h.mem, ?_, ?_⟩
  · rw [h.apply_eq_zero, capHeight_self]
    exact mul_pos hε h.s_pos
  · rw [capHeight_self]
    exact h.s_pos

omit [FiniteDimensional ℝ E] in
/-- `K_ε` contains a point with `y = 0` (`thm1:step2#y-range`). -/
theorem exists_mem_capSet_capHeight_eq_zero (h : IsCapData Ω u xbar r ν e s) (ε : ℝ) :
    ∃ x ∈ capSet Ω u ν e s ε, capHeight ν e s x = 0 := by
  obtain ⟨z, hz, huz, hyz⟩ := h.exists_capHeight_eq_zero
  exact ⟨z, mem_capSet_of_capHeight_eq_zero hz huz hyz, hyz⟩

/-- **The threshold `ε₀`** (`thm1:step2#eps-threshold`, `thm1:step2#Keps-compact`): for small
`ε > 0` the set `K_ε` misses the sphere `∂U` and hence lies in the open ball
`U = ball xbar r`. -/
theorem exists_capSet_subset_ball (h : IsCapData Ω u xbar r ν e s) (hcont : ContinuousOn u Ω)
    (hu : ConvexOn ℝ Ω u) (hu0 : ∀ x ∈ Ω, 0 ≤ u x) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, capSet Ω u ν e s ε ⊆ ball xbar r := by
  have hsph : sphere xbar r ⊆ closedBall xbar r := sphere_subset_closedBall
  have hAcpt : IsCompact (sphere xbar r ∩ capHeight ν e s ⁻¹' Ici 0) :=
    (isCompact_sphere xbar r).inter_right (isClosed_Ici.preimage (continuous_capHeight ν e s))
  have hApos : ∀ x ∈ sphere xbar r ∩ capHeight ν e s ⁻¹' Ici 0, 0 < u x := fun x hx => by
    have hxΩ : x ∈ Ω := h.closedBall_subset (hsph hx.1)
    refine lt_of_le_of_ne (hu0 x hxΩ) fun h0 => ?_
    have h1 := h.dist_lt_of_nonneg x hxΩ h0.symm hx.2
    rw [mem_sphere.1 hx.1] at h1
    linarith [h.r_pos]
  obtain ⟨μ, hμ, hμA⟩ := exists_pos_forall_le_of_isCompact hAcpt
    (hcont.mono (inter_subset_left.trans (hsph.trans h.closedBall_subset))) hApos
  have hY : 0 < 2 * r + s := by linarith [h.r_pos, h.s_pos]
  refine ⟨μ / (2 * r + s), div_pos hμ hY, fun ε hε x hx => ?_⟩
  by_contra hcon
  rw [mem_ball, not_lt] at hcon
  obtain ⟨t, -, hmem, hd⟩ := exists_add_smul_mem_dist_eq (convex_capSet hu)
    (h.self_mem_capSet hε.1.le) hx (r := r) (by linarith [h.dist_lt, h.r_pos]) hcon
  have hzs : e + t • (x - e) ∈ sphere xbar r := mem_sphere.2 hd
  have h1 := hμA _ ⟨hzs, hmem.2.2⟩
  have h2 : ε * capHeight ν e s (e + t • (x - e)) ≤ ε * (2 * r + s) :=
    mul_le_mul_of_nonneg_left (h.capHeight_le (hsph hzs)) hε.1.le
  have h3 : ε * (2 * r + s) < μ := (lt_div_iff₀ hY).1 hε.2
  linarith [hmem.2.1]

omit [FiniteDimensional ℝ E] in
/-- A `K_ε` inside the closed ball is closed (`thm1:step2#Keps-compact`). -/
theorem isClosed_capSet (h : IsCapData Ω u xbar r ν e s) (hcont : ContinuousOn u Ω)
    (hsub : capSet Ω u ν e s ε ⊆ closedBall xbar r) : IsClosed (capSet Ω u ν e s ε) := by
  have heq : capSet Ω u ν e s ε =
      (closedBall xbar r ∩ (fun x => u x - ε * capHeight ν e s x) ⁻¹' Iic 0) ∩
        capHeight ν e s ⁻¹' Ici 0 := by
    ext x
    exact ⟨fun hx => ⟨⟨hsub hx, sub_nonpos.2 hx.2.1⟩, hx.2.2⟩,
      fun hx => ⟨h.closedBall_subset hx.1.1, sub_nonpos.1 hx.1.2, hx.2⟩⟩
  rw [heq]
  exact (((hcont.mono h.closedBall_subset).sub (continuous_const.mul
    (continuous_capHeight ν e s)).continuousOn).preimage_isClosed_of_isClosed
    isClosed_closedBall isClosed_Iic).inter (isClosed_Ici.preimage (continuous_capHeight ν e s))

/-- A `K_ε` inside the closed ball is compact (`thm1:step2#Keps-compact`). -/
theorem isCompact_capSet (h : IsCapData Ω u xbar r ν e s) (hcont : ContinuousOn u Ω)
    (hsub : capSet Ω u ν e s ε ⊆ closedBall xbar r) : IsCompact (capSet Ω u ν e s ε) :=
  (isCompact_closedBall xbar r).of_isClosed_subset (h.isClosed_capSet hcont hsub) hsub

/-- **The maximum `y₀` of `y` over `K_0`** (`thm1:step1#y0-X0`): it is attained at a point
`X₀` of the zero set, it is at least `s > 0`, and it bounds `y` on the whole zero set. -/
theorem exists_max (h : IsCapData Ω u xbar r ν e s) (hcont : ContinuousOn u Ω) :
    ∃ X₀ ∈ Ω, u X₀ = 0 ∧ s ≤ capHeight ν e s X₀ ∧
      ∀ x ∈ Ω, u x = 0 → capHeight ν e s x ≤ capHeight ν e s X₀ := by
  have hcpt : IsCompact ((closedBall xbar r ∩ {x ∈ Ω | u x = 0}) ∩ capHeight ν e s ⁻¹' Ici 0) :=
    (isCompact_closedBall xbar r).of_isClosed_subset
      ((isClosed_inter_zeroSet isClosed_closedBall h.closedBall_subset hcont).inter
        (isClosed_Ici.preimage (continuous_capHeight ν e s)))
      (inter_subset_left.trans inter_subset_left)
  have hmemK : ∀ x ∈ Ω, u x = 0 → 0 ≤ capHeight ν e s x →
      x ∈ (closedBall xbar r ∩ {x ∈ Ω | u x = 0}) ∩ capHeight ν e s ⁻¹' Ici 0 :=
    fun x hx hux hy => ⟨⟨mem_closedBall.2
      (by linarith [h.dist_lt_of_nonneg x hx hux hy, h.r_pos]), hx, hux⟩, hy⟩
  have heK := hmemK e h.mem h.apply_eq_zero (by rw [capHeight_self]; exact h.s_pos.le)
  obtain ⟨X₀, hX₀, hmax⟩ := hcpt.exists_isMaxOn ⟨e, heK⟩ (continuous_capHeight ν e s).continuousOn
  have hs : s ≤ capHeight ν e s X₀ := by
    have := hmax heK
    simpa using this
  refine ⟨X₀, hX₀.1.2.1, hX₀.1.2.2, hs, fun x hx hux => ?_⟩
  rcases le_or_gt 0 (capHeight ν e s x) with hy | hy
  · exact hmax (hmemK x hx hux hy)
  · linarith [h.s_pos]

/-- **`y₀^ε → y₀` as `ε ↓ 0`** (`thm1:step2#ymax-convergence`), in `ε`-`δ` form. If `y ≤ y₀` on
the zero set and the `K_ε`, `0 < ε < ε₀`, lie in the closed ball, then for every `δ > 0` the
function `y` is at most `y₀ + δ` on `K_ε` for all small `ε`. Compactness enters through the
positive minimum of `u` on the compact set `closedBall xbar r ∩ {y ≥ y₀ + δ}`, which misses the
zero set. -/
theorem exists_capHeight_le_add (h : IsCapData Ω u xbar r ν e s) (hcont : ContinuousOn u Ω)
    (hu0 : ∀ x ∈ Ω, 0 ≤ u x) {y₀ : ℝ} (hy₀ : ∀ x ∈ Ω, u x = 0 → capHeight ν e s x ≤ y₀)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hsub : ∀ ε ∈ Ioo (0 : ℝ) ε₀, capSet Ω u ν e s ε ⊆ closedBall xbar r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₁ ∈ Ioc (0 : ℝ) ε₀, ∀ ε ∈ Ioo (0 : ℝ) ε₁, ∀ x ∈ capSet Ω u ν e s ε,
      capHeight ν e s x ≤ y₀ + δ := by
  have hAcpt : IsCompact (closedBall xbar r ∩ capHeight ν e s ⁻¹' Ici (y₀ + δ)) :=
    (isCompact_closedBall xbar r).inter_right
      (isClosed_Ici.preimage (continuous_capHeight ν e s))
  have hApos : ∀ x ∈ closedBall xbar r ∩ capHeight ν e s ⁻¹' Ici (y₀ + δ), 0 < u x :=
    fun x hx => by
      have hxΩ : x ∈ Ω := h.closedBall_subset hx.1
      refine lt_of_le_of_ne (hu0 x hxΩ) fun h0 => ?_
      have h1 := hy₀ x hxΩ h0.symm
      have h2 : y₀ + δ ≤ capHeight ν e s x := hx.2
      linarith
  obtain ⟨μ, hμ, hμA⟩ := exists_pos_forall_le_of_isCompact hAcpt
    (hcont.mono (inter_subset_left.trans h.closedBall_subset)) hApos
  have hY : 0 < 2 * r + s := by linarith [h.r_pos, h.s_pos]
  refine ⟨min ε₀ (μ / (2 * r + s)), ⟨lt_min hε₀ (div_pos hμ hY), min_le_left _ _⟩,
    fun ε hε x hx => ?_⟩
  have hxB : x ∈ closedBall xbar r := hsub ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ hx
  by_contra hcon
  push Not at hcon
  have h1 := hμA x ⟨hxB, hcon.le⟩
  have h2 : ε * capHeight ν e s x ≤ ε * (2 * r + s) :=
    mul_le_mul_of_nonneg_left (h.capHeight_le hxB) hε.1.le
  have h3 : ε * (2 * r + s) < μ := (lt_div_iff₀ hY).1 (hε.2.trans_le (min_le_right _ _))
  linarith [hx.2.1]

end IsCapData

/-! ### The packaged statement -/

/-- **Steps 1-3 of the proof of Theorem 1, geometric part** (`thm1:step1`, `thm1:step2`,
`thm1:step3#boundary-zero`). Near an extreme point `xbar` of the zero set `Z` of a nonnegative
convex function `u` on an open convex set `Ω`, `Z` not being a single point, there are a unit
vector `ν`, a point `e`, an offset `s > 0`, a point `X₀ ∈ Z` at which `y = capHeight ν e s`
attains its maximum `y₀ > 0` over `Z`, and a threshold `ε₀ > 0` such that for `0 < ε < ε₀`
the set `K_ε = capSet Ω u ν e s ε` is compact and convex with nonempty interior, contains a
point with `y = 0`, and has `u = ε y` on its frontier; moreover `max_{K_ε} y → y₀` as
`ε ↓ 0`. -/
theorem exists_cap_data (hΩo : IsOpen Ω) (_hΩc : Convex ℝ Ω) (hu : ConvexOn ℝ Ω u)
    (hu0 : ∀ x ∈ Ω, 0 ≤ u x) {xbar : E} (hxbar : xbar ∈ {x ∈ Ω | u x = 0}.extremePoints ℝ)
    (hZ : ∀ x, {x ∈ Ω | u x = 0} ≠ {x}) :
    ∃ (ν e X₀ : E) (s y₀ ε₀ : ℝ), ‖ν‖ = 1 ∧ 0 < s ∧ 0 < y₀ ∧ 0 < ε₀ ∧
      X₀ ∈ Ω ∧ u X₀ = 0 ∧ capHeight ν e s X₀ = y₀ ∧
      (∀ x ∈ Ω, u x = 0 → capHeight ν e s x ≤ y₀) ∧
      (∀ ε ∈ Set.Ioo 0 ε₀,
          IsCompact (capSet Ω u ν e s ε) ∧ Convex ℝ (capSet Ω u ν e s ε) ∧
          (interior (capSet Ω u ν e s ε)).Nonempty ∧
          (∃ x ∈ capSet Ω u ν e s ε, capHeight ν e s x = 0) ∧
          (∀ x ∈ frontier (capSet Ω u ν e s ε), u x = ε * capHeight ν e s x)) ∧
      (∀ δ > 0, ∃ ε₁ ∈ Set.Ioc 0 ε₀, ∀ ε ∈ Set.Ioo 0 ε₁, ∀ x ∈ capSet Ω u ν e s ε,
        capHeight ν e s x ≤ y₀ + δ) := by
  have hcont : ContinuousOn u Ω := hu.continuousOn hΩo
  obtain ⟨r, ν, e, s, h⟩ := exists_isCapData hΩo hu hu0 hxbar hZ
  obtain ⟨X₀, hX₀Ω, huX₀, hsX₀, hmax⟩ := h.exists_max hcont
  obtain ⟨ε₀, hε₀, hsub⟩ := h.exists_capSet_subset_ball hcont hu hu0
  have hsub' : ∀ ε ∈ Ioo (0 : ℝ) ε₀, capSet Ω u ν e s ε ⊆ closedBall xbar r :=
    fun ε hε => (hsub ε hε).trans ball_subset_closedBall
  refine ⟨ν, e, X₀, s, capHeight ν e s X₀, ε₀, h.norm_normal, h.s_pos,
    h.s_pos.trans_le hsX₀, hε₀, hX₀Ω, huX₀, rfl, hmax, fun ε hε => ?_, fun δ hδ => ?_⟩
  · exact ⟨h.isCompact_capSet hcont (hsub' ε hε), convex_capSet hu,
      ⟨e, h.mem_interior_capSet hΩo hcont hε.1⟩, h.exists_mem_capSet_capHeight_eq_zero ε,
      fun x hx => eq_of_mem_frontier_capSet hΩo hcont hu0
        (h.isClosed_capSet hcont (hsub' ε hε)) hx⟩
  · exact h.exists_capHeight_le_add hcont hu0 hmax hε₀ hsub' hδ

end MongeAmpere

end
