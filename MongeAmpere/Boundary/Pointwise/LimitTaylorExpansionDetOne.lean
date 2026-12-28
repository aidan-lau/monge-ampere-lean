/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.QuadraticCorrection
public import MongeAmpere.Boundary.Pointwise.HalfDomainC2Beta
public import MongeAmpere.Boundary.Geometry.HolderTaylorExpansion

/-!
# Savin's Lemma 7.5: Taylor expansion at the origin of the limit

Source: Savin, JAMS 2013 (arXiv 1101.5436), proof of Lemma 7.5, p. 31: "From Pogorelov estimate
in half-domain (Theorem 6.4) there exists `c₀` universal such that
`|u∞ - l∞ - P∞| ≤ c₀⁻¹|x|³` in `B⁺_{c₀}`, `l∞ = γ∞ x_n`, `P∞(x') = p∞(x')`, `det D²P∞ = 1`".

Here for `det D²v = 1` (`core_taylor`); the normalization `f ↦ 1` is in
`Boundary/Pointwise/LimitTaylorExpansion.lean`.

* `exists_lim_of_lip`: a Lipschitz function on `U` has a limit at a point of `closure U`;
* `smul_mem_of_closure`: `t x ∈ U` for `x ∈ U`, `t ∈ (0, 1]`, if `0 ∈ closure U`;
* `poly_zero`: `|a t + b t²| ≤ c t³` for small `t > 0` forces `a = b = 0`;
* `taylor_at_zero`: second-order Taylor expansion at the boundary point `0` from a Lipschitz
  Hessian on `U`;
* `core_taylor`: `exists_halfDomain_c2_lipschitz_bound` ⇒ `|v - γ x_n - ⟪A x, x⟫/2| ≤ c⁻¹ |x|³` near
  `0`, with `⟪A x', x'⟫ = ⟪Q x', x'⟫` on the face, `det A = 1`, `c Id ≤ A`, `‖A‖, |γ| ≤ c⁻¹`.

The face identification uses only Def. 2.5: the point `(z, q(z))` lies in the data graph, and
the data graph lies above the affine function `y ↦ ⟪Q z, y'⟫ - q(z)` (tangent plane of `q` at a
small face point `z`, which is `≤ 1/2` on `B_{1/k}`).
-/

public section

open Set Metric Filter Topology InnerProductSpace
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryExpansion

open MongeAmpere MongeAmpere.BoundaryViscosity MongeAmpere.HalfDomainViscosity

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-! ### Generic lemmas -/

/-- A function that is `K`-Lipschitz on `U` has a limit `L` at `0 ∈ closure U`, and
`‖f x - L‖ ≤ K ‖x‖` on `U`. -/
theorem exists_lim_of_lip {G : Type*} [NormedAddCommGroup G] [CompleteSpace G]
    {U : Set F} {f : F → G} {K : ℝ} (h0 : (0 : F) ∈ closure U)
    (hf : ∀ x ∈ U, ∀ y ∈ U, ‖f x - f y‖ ≤ K * ‖x - y‖) :
    ∃ L : G, Tendsto f (𝓝[U] 0) (𝓝 L) ∧ ∀ x ∈ U, ‖f x - L‖ ≤ K * ‖x‖ := by
  have : (𝓝[U] (0 : F)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h0
  have hc : Cauchy (map f (𝓝[U] (0 : F))) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    set δ := ε / (2 * (|K| + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    refine ⟨f '' (U ∩ ball 0 δ), mem_map.2 (mem_of_superset
      (inter_mem_nhdsWithin U (ball_mem_nhds 0 hδ0)) (subset_preimage_image f _)), ?_⟩
    rintro _ ⟨x, ⟨hxU, hxb⟩, rfl⟩ _ ⟨y, ⟨hyU, hyb⟩, rfl⟩
    rw [dist_eq_norm]
    have h1 := hf x hxU y hyU
    rw [mem_ball_zero_iff] at hxb hyb
    have h2 : ‖x - y‖ < 2 * δ := (norm_sub_le x y).trans_lt (by linarith)
    have h3 : K * ‖x - y‖ ≤ |K| * ‖x - y‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)
    have h4 : |K| * ‖x - y‖ ≤ |K| * (2 * δ) := mul_le_mul_of_nonneg_left h2.le (abs_nonneg K)
    have h5 : |K| * (2 * δ) < ε := by
      have e1 : |K| * (2 * δ) = ε * (|K| / (|K| + 1)) := by
        rw [hδ]; field_simp
      rw [e1]
      calc ε * (|K| / (|K| + 1)) < ε * 1 :=
            mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).2 (by linarith)) hε
        _ = ε := mul_one ε
    linarith
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.1 hc
  refine ⟨L, hL, fun x hx => ?_⟩
  have h1 : Tendsto (fun y => ‖f x - f y‖) (𝓝[U] 0) (𝓝 ‖f x - L‖) :=
    (tendsto_const_nhds.sub hL).norm
  have h2 : Tendsto (fun y : F => K * ‖x - y‖) (𝓝[U] 0) (𝓝 (K * ‖x - 0‖)) :=
    ((continuous_const.mul (continuous_const.sub continuous_id).norm).tendsto 0).mono_left
      nhdsWithin_le_nhds
  rw [sub_zero] at h2
  exact le_of_tendsto_of_tendsto h1 h2 (eventually_nhdsWithin_of_forall fun y hy => hf x hx y hy)

/-- `t x ∈ U` for `x ∈ U` and `0 < t ≤ 1`, when `U` is open convex and `0 ∈ closure U`. -/
theorem smul_mem_of_closure {U : Set F} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (h0 : (0 : F) ∈ closure U) {x : F} (hx : x ∈ U) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t • x ∈ U := by
  rcases ht1.lt_or_eq with ht1 | rfl
  · have h := hUc.openSegment_closure_interior_subset_interior h0 (by rwa [hUo.interior_eq])
    rw [hUo.interior_eq] at h
    exact h ⟨1 - t, t, by linarith, ht0, by ring, by simp⟩
  · simpa using hx

/-- `|a t + b t²| ≤ c t³` for all small `t > 0` forces `a = 0`, `b = 0`. -/
theorem poly_zero {a b c t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ t, 0 < t → t < t₀ → |a * t + b * t ^ 2| ≤ c * t ^ 3) : a = 0 ∧ b = 0 := by
  have hct : ∀ t, 0 < t → t ≤ 1 → c * t ^ 3 ≤ |c| * t ^ 2 := fun t ht ht1 => by
    have h1 : t ^ 3 ≤ t ^ 2 := by nlinarith [pow_pos ht 2]
    have h2 := le_abs_self c
    nlinarith [abs_nonneg c, pow_pos ht 2, pow_pos ht 3]
  -- `a = 0`
  have key : ∀ t, 0 < t → t < t₀ → t ≤ 1 → |a| ≤ (|b| + |c|) * t := by
    intro t ht ht' ht1
    obtain ⟨h1, h2⟩ := abs_le.1 (h t ht ht')
    have h3 := hct t ht ht1
    have hb1 := le_abs_self b
    have hb2 := neg_abs_le b
    have ht2 := pow_pos ht 2
    rw [abs_le]
    constructor
    · have : -a * t ≤ (|b| + |c|) * t * t := by nlinarith
      nlinarith
    · have : a * t ≤ (|b| + |c|) * t * t := by nlinarith
      nlinarith
  have ha : a = 0 := by
    by_contra ha
    have hpos : 0 < |a| := abs_pos.2 ha
    set M := |b| + |c| + 1 with hM
    have hM0 : 0 < M := by positivity
    set t := min (t₀ / 2) (min 1 (|a| / (2 * M))) with ht
    have ht0 : 0 < t := lt_min (by positivity) (lt_min one_pos (by positivity))
    have htt : t < t₀ := (min_le_left _ _).trans_lt (by linarith)
    have ht1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hta : t ≤ |a| / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 := key t ht0 htt ht1
    have h2 : (|b| + |c|) * t ≤ M * t := by nlinarith
    have h3 : M * t ≤ |a| / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).1 hta
      linarith
    linarith
  refine ⟨ha, ?_⟩
  subst ha
  have key2 : ∀ t, 0 < t → t < t₀ → t ≤ 1 → |b| ≤ |c| * t := by
    intro t ht ht' ht1
    have h1 := h t ht ht'
    rw [zero_mul, zero_add, abs_mul, abs_of_pos (pow_pos ht 2)] at h1
    have h3 : c * t ^ 3 ≤ |c| * t ^ 3 :=
      mul_le_mul_of_nonneg_right (le_abs_self c) (pow_pos ht 3).le
    have ht2 := pow_pos ht 2
    have : |b| * t ^ 2 ≤ (|c| * t) * t ^ 2 := by
      calc |b| * t ^ 2 ≤ |c| * t ^ 3 := h1.trans h3
        _ = (|c| * t) * t ^ 2 := by ring
    exact le_of_mul_le_mul_right this ht2
  by_contra hb
  have hpos : 0 < |b| := abs_pos.2 hb
  set t := min (t₀ / 2) (min 1 (|b| / (2 * (|c| + 1)))) with ht
  have ht0 : 0 < t := lt_min (by positivity) (lt_min one_pos (by positivity))
  have htt : t < t₀ := (min_le_left _ _).trans_lt (by linarith)
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hta : t ≤ |b| / (2 * (|c| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have h1 := key2 t ht0 htt ht1
  have h3 : (|c| + 1) * t ≤ |b| / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|c| + 1))).1 hta
    linarith
  nlinarith [abs_nonneg c]

/-! ### Taylor expansion at a boundary point -/

/-- **Second-order Taylor expansion at `0 ∈ ∂U`.** If on an open convex `U` with `0 ∈ closure U`
the function `v` has gradient and Hessian, `|v|, ‖∇v‖, ‖D²v‖ ≤ K` and `D²v` is `K`-Lipschitz, then
`v`, `∇v`, `D²v` have limits `v₀, g₀, A₀` at `0` and
`|v x - v₀ - ⟪g₀, x⟫ - ⟪A₀ x, x⟫/2| ≤ K/2 |x|³` on `U`. -/
theorem taylor_at_zero {U : Set F} {v : F → ℝ} {K : ℝ} (hK : 0 ≤ K) (hUo : IsOpen U)
    (hUc : Convex ℝ U) (h0 : (0 : F) ∈ closure U)
    (hg : ∀ x ∈ U, HasGradientAt v (gradient v x) x)
    (hh : ∀ x ∈ U, HasFDerivAt (gradient v) (hessian v x) x)
    (hb : ∀ x ∈ U, |v x| ≤ K ∧ ‖gradient v x‖ ≤ K ∧ ‖hessian v x‖ ≤ K)
    (hL : ∀ x ∈ U, ∀ y ∈ U, ‖hessian v x - hessian v y‖ ≤ K * ‖x - y‖) :
    ∃ v₀ : ℝ, ∃ g₀ : F, ∃ A₀ : F →L[ℝ] F,
      Tendsto v (𝓝[U] 0) (𝓝 v₀) ∧ Tendsto (gradient v) (𝓝[U] 0) (𝓝 g₀) ∧
      Tendsto (hessian v) (𝓝[U] 0) (𝓝 A₀) ∧ ContDiffOn ℝ 2 v U ∧
      ∀ x ∈ U, |v x - v₀ - ⟪g₀, x⟫ - ⟪A₀ x, x⟫ / 2| ≤ K / 2 * ‖x‖ ^ 3 := by
  obtain ⟨-, hC2, hbd⟩ := BoundaryPointwise.hasC2AlphaBound_of_hessian (β := 1) hUo hg hh hL hb
    (fun x hx y hy => by rw [Real.rpow_one, dist_eq_norm]; exact hL x hx y hy)
  -- Lipschitz bounds
  have hvL : ∀ x ∈ U, ∀ y ∈ U, ‖v x - v y‖ ≤ K * ‖x - y‖ := fun x hx y hy =>
    hUc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f' := fun z => toDual ℝ F (gradient v z))
      (fun z hz => ((hasGradientAt_iff_hasFDerivAt.1 (hg z hz)).hasFDerivWithinAt))
      (fun z hz => by rw [LinearIsometryEquiv.norm_map]; exact (hb z hz).2.1) hy hx
  have hGL : ∀ x ∈ U, ∀ y ∈ U, ‖gradient v x - gradient v y‖ ≤ K * ‖x - y‖ := fun x hx y hy =>
    hUc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hh z hz).hasFDerivWithinAt) (fun z hz => (hb z hz).2.2) hy hx
  obtain ⟨v₀, hv₀, -⟩ := exists_lim_of_lip h0 hvL
  obtain ⟨g₀, hg₀, -⟩ := exists_lim_of_lip h0 hGL
  obtain ⟨A₀, hA₀, -⟩ := exists_lim_of_lip h0 hL
  refine ⟨v₀, g₀, A₀, hv₀, hg₀, hA₀, hC2, fun x hx => ?_⟩
  -- Hölder bound for the second derivative
  have hhol : HolderOnWith K.toNNReal 1 (fderiv ℝ (fderiv ℝ v)) U := by
    refine LipschitzOnWith.holderOnWith (LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_)
    have := (hbd y hy z hz).2.2.2
    rw [Real.rpow_one] at this
    rw [dist_eq_norm, Real.coe_toNNReal _ hK]
    exact this
  -- the expansion from `t x` to `x`
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      |v x - v (t • x) - ⟪gradient v (t • x), (1 - t) • x⟫ -
        ⟪hessian v (t • x) ((1 - t) • x), (1 - t) • x⟫ / 2| ≤ K / 2 * ‖x‖ ^ 3 := by
    rintro t ⟨ht0, ht1⟩
    have htx : t • x ∈ U := smul_mem_of_closure hUo hUc h0 hx ht0 ht1.le
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, t • x + s • ((1 - t) • x) ∈ U := by
      rintro s ⟨hs0, hs1⟩
      rw [smul_smul, ← add_smul]
      exact smul_mem_of_closure hUo hUc h0 hx (by nlinarith) (by nlinarith)
    have hT := MongeAmpere.BoundaryGeometry.abs_taylor_two_le_of_holderOnWith hUo hC2 hhol hseg
    have e1 : t • x + (1 - t) • x = x := by rw [← add_smul]; simp
    rw [e1, (hasGradientAt_iff_hasFDerivAt.1 (hg _ htx)).fderiv, toDual_apply_apply,
      ← hessian_inner] at hT
    refine hT.trans ?_
    have e2 : ‖(1 - t) • x‖ ^ ((2 : ℝ) + ((1 : NNReal) : ℝ)) = ‖(1 - t) • x‖ ^ 3 := by
      rw [NNReal.coe_one, show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e2, norm_smul, Real.norm_of_nonneg (by linarith)]
    have h3 : ((1 - t) * ‖x‖) ^ 3 ≤ ‖x‖ ^ 3 :=
      pow_le_pow_left₀ (by nlinarith [norm_nonneg x]) (by nlinarith [norm_nonneg x]) 3
    rw [Real.coe_toNNReal _ hK]
    nlinarith
  -- pass to the limit `t → 0⁺`
  have htU : Tendsto (fun t : ℝ => t • x) (𝓝[>] 0) (𝓝[U] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 ((0 : ℝ) • x)) :=
        (continuous_id.smul continuous_const).tendsto 0
      rw [zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      exact smul_mem_of_closure hUo hUc h0 hx ht.1 ht.2.le
  have hz : Tendsto (fun t : ℝ => (1 - t) • x) (𝓝[>] 0) (𝓝 x) := by
    have : Tendsto (fun t : ℝ => (1 - t) • x) (𝓝 0) (𝓝 (((1 : ℝ) - 0) • x)) :=
      (by fun_prop : Continuous fun t : ℝ => (1 - t) • x).tendsto 0
    rw [sub_zero, one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun t : ℝ => hessian v (t • x) ((1 - t) • x)) (𝓝[>] 0) (𝓝 (A₀ x)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (A₀, x)).comp
      ((hA₀.comp htU).prodMk_nhds hz)
  have hlim : Tendsto (fun t : ℝ => |v x - v (t • x) - ⟪gradient v (t • x), (1 - t) • x⟫ -
      ⟪hessian v (t • x) ((1 - t) • x), (1 - t) • x⟫ / 2|) (𝓝[>] 0)
      (𝓝 |v x - v₀ - ⟪g₀, x⟫ - ⟪A₀ x, x⟫ / 2|) :=
    ((((tendsto_const_nhds.sub (hv₀.comp htU)).sub ((hg₀.comp htU).inner hz)).sub
      ((h4.inner hz).div_const 2))).abs
  exact le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hbound t ht)

/-! ### Face points and the tangent plane of the face quadratic -/

/-- A face point `z` (`⟪z, e⟫ = 0`, `‖z‖ < r`) of a set containing `B_r ∩ {x_n > 0}` is in its
closure. -/
theorem face_mem_closure {e : F} (he : ‖e‖ = 1) {Ω : Set F} {r : ℝ}
    (hin : ∀ x : F, ‖x‖ < r → 0 < ⟪x, e⟫ → x ∈ Ω) {z : F} (hz : ⟪z, e⟫ = 0) (hzr : ‖z‖ < r) :
    z ∈ closure Ω := by
  have hlim : Tendsto (fun t : ℝ => z + t • e) (𝓝[>] 0) (𝓝 z) := by
    have : Continuous fun t : ℝ => z + t • e := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < r - ‖z‖ by linarith)] with t ht
  refine hin _ ?_ ?_
  · calc ‖z + t • e‖ ≤ ‖z‖ + ‖t • e‖ := norm_add_le _ _
      _ = ‖z‖ + t := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
      _ < r := by linarith [ht.2]
  · rw [inner_add_left, hz, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    simpa using ht.1

/-- Polarization on the face: `⟪Q u, w⟫ ≤ L₁ (‖u‖² + ‖w‖²)` for face vectors `u, w`, if
`0 ≤ L₀ |x|² ≤ ⟪Q x, x⟫/2 ≤ L₁ |x|²` on the face. -/
theorem inner_le_of_face {e : F} {Q : F →L[ℝ] F} {L0 L1 : ℝ}
    (hQ : ∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) (hL0 : 0 ≤ L0) (hL1 : 0 ≤ L1)
    (hlow : ∀ x, ⟪x, e⟫ = 0 → L0 * ‖x‖ ^ 2 ≤ ⟪Q x, x⟫ / 2)
    (hup : ∀ x, ⟪x, e⟫ = 0 → ⟪Q x, x⟫ / 2 ≤ L1 * ‖x‖ ^ 2) {u w : F} (hu : ⟪u, e⟫ = 0)
    (hw : ⟪w, e⟫ = 0) : ⟪Q u, w⟫ ≤ L1 * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
  have h1 := hup (u + w) (by rw [inner_add_left, hu, hw, add_zero])
  have h2 := hlow (u - w) (by rw [inner_sub_left, hu, hw, sub_zero])
  have s : ⟪Q w, u⟫ = ⟪Q u, w⟫ := by rw [hQ]; exact real_inner_comm _ _
  have e1 : ⟪Q (u + w), u + w⟫ = ⟪Q u, u⟫ + 2 * ⟪Q u, w⟫ + ⟪Q w, w⟫ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, s]; ring
  have e2 : ⟪Q (u - w), u - w⟫ = ⟪Q u, u⟫ - 2 * ⟪Q u, w⟫ + ⟪Q w, w⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, s]; ring
  rw [e1] at h1
  rw [e2] at h2
  have n1 := norm_add_sq_real u w
  have n2 := norm_sub_sq_real u w
  have n3 : 0 ≤ ‖u - w‖ ^ 2 := sq_nonneg _
  have n4 : 0 ≤ L0 * ‖u - w‖ ^ 2 := mul_nonneg hL0 n3
  nlinarith

/-! ### The core expansion (`det D²v = 1`) -/

/-- **Taylor expansion at `0` of a solution of [S] Thm 6.4** ([S] p. 31, `det D²v = 1`). -/
theorem core_taylor {k L0 L1 : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (hL0 : 0 < L0) (hL : L0 ≤ L1) :
    ∃ c > 0, ∀ (e : F) (Q : F →L[ℝ] F) (Ω : Set F) (v : F → ℝ),
      ‖e‖ = 1 → (∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) →
      (∀ x, ⟪x, e⟫ = 0 → L0 * ‖x‖ ^ 2 ≤ ⟪Q x, x⟫ / 2) →
      (∀ x, ⟪x, e⟫ = 0 → ⟪Q x, x⟫ / 2 ≤ L1 * ‖x‖ ^ 2) →
      IsOpen Ω → Convex ℝ Ω → (∀ x : F, ‖x‖ < k → 0 < ⟪x, e⟫ → x ∈ Ω) →
      (∀ x ∈ Ω, ‖x‖ < 1 / k) → (∀ x ∈ Ω, 0 < ⟪x, e⟫) → ConvexOn ℝ Ω v →
      DetHessianGE Ω v 1 → DetHessianLE Ω v 1 →
      HasBdryData Ω v (fun x => (savinDataQ (fun y => ⟪Q y, y⟫ / 2) e x : EReal)) →
      ∃ γ : ℝ, |γ| ≤ c⁻¹ ∧ ∃ A : F →L[ℝ] F, (∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) ∧ ‖A‖ ≤ c⁻¹ ∧
        (∀ z, c * ‖z‖ ^ 2 ≤ ⟪A z, z⟫) ∧ A.det = 1 ∧
        (∀ x, ⟪x, e⟫ = 0 → ⟪A x, x⟫ = ⟪Q x, x⟫) ∧
        ∀ x ∈ Ω, ‖x‖ < c → |v x - γ * ⟪x, e⟫ - ⟪A x, x⟫ / 2| ≤ c⁻¹ * ‖x‖ ^ 3 := by
  obtain ⟨c₀, hc₀, -, hT⟩ := exists_halfDomain_c2_lipschitz_bound (n := m + 1) hk hk1 hL0 hL
  refine ⟨c₀, hc₀, ?_⟩
  intro e Q Ω v he hQ hlow hup hΩo hΩc hin hout hpos hvc hge hle hbd
  have H := hT e Q Ω v he hQ hlow hup hΩo hΩc hin hout hpos hvc hge hle hbd
  have hL1 : 0 ≤ L1 := hL0.le.trans hL
  set U : Set F := Ω ∩ ball 0 c₀ with hU
  have hUo : IsOpen U := hΩo.inter isOpen_ball
  have hUc : Convex ℝ U := hΩc.inter (convex_ball 0 c₀)
  have hmemU : ∀ x ∈ U, x ∈ Ω ∧ ‖x‖ < c₀ := fun x hx => ⟨hx.1, mem_ball_zero_iff.1 hx.2⟩
  have hinU : ∀ x : F, ‖x‖ < min k c₀ → 0 < ⟪x, e⟫ → x ∈ U := fun x hx hxe =>
    ⟨hin x (hx.trans_le (min_le_left _ _)) hxe,
      mem_ball_zero_iff.2 (hx.trans_le (min_le_right _ _))⟩
  have hfaceU : ∀ z : F, ⟪z, e⟫ = 0 → ‖z‖ < min k c₀ → z ∈ closure U :=
    fun z hz hzr => face_mem_closure he hinU hz hzr
  have h0 : (0 : F) ∈ closure U :=
    hfaceU 0 (inner_zero_left _) (by rw [norm_zero]; exact lt_min hk hc₀)
  have HU := fun x (hx : x ∈ U) => H x (hmemU x hx).1 (hmemU x hx).2
  obtain ⟨v₀, g₀, A₀, -, hg₀, hA₀, hC2, hTay⟩ := taylor_at_zero (K := c₀⁻¹) (by positivity)
    hUo hUc h0 (fun x hx => (HU x hx).1) (fun x hx => (HU x hx).2.1)
    (fun x hx => ⟨(HU x hx).2.2.1, (HU x hx).2.2.2.1, (HU x hx).2.2.2.2.1⟩)
    (fun x hx y hy => (HU x hx).2.2.2.2.2.2 y (hmemU y hy).1 (hmemU y hy).2)
  have : (𝓝[U] (0 : F)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h0
  set K' := c₀⁻¹ / 2 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set T : F → ℝ := fun x => v₀ + ⟪g₀, x⟫ + ⟪A₀ x, x⟫ / 2 with hTdef
  have hTc : Continuous T :=
    (continuous_const.add (continuous_const.inner continuous_id)).add
      (((continuous_const.clm_apply continuous_id).inner continuous_id).div_const 2)
  have hTU : ∀ x ∈ U, |v x - T x| ≤ K' * ‖x‖ ^ 3 := fun x hx => by
    have h := hTay x hx
    have e : v x - T x = v x - v₀ - ⟪g₀, x⟫ - ⟪A₀ x, x⟫ / 2 := by simp only [hTdef]; ring
    rw [e]; exact h
  -- closed upper graph versus the Taylor polynomial
  have hcl_low : ∀ z : F, ∀ t : ℝ, (z, t) ∈ closure (upperGraph Ω v) → ‖z‖ < c₀ →
      T z - K' * ‖z‖ ^ 3 ≤ t := by
    intro z t hzt hz
    have hS : IsClosed ({p : F × ℝ | T p.1 - K' * ‖p.1‖ ^ 3 ≤ p.2} ∪ {p | c₀ ≤ ‖p.1‖}) :=
      (isClosed_le ((hTc.comp continuous_fst).sub
        (continuous_const.mul ((continuous_norm.comp continuous_fst).pow 3))) continuous_snd).union
        (isClosed_le continuous_const (continuous_norm.comp continuous_fst))
    have hsub : upperGraph Ω v ⊆
        {p : F × ℝ | T p.1 - K' * ‖p.1‖ ^ 3 ≤ p.2} ∪ {p | c₀ ≤ ‖p.1‖} := by
      rintro ⟨y, s⟩ ⟨hy, hys⟩
      by_cases hyc : ‖y‖ < c₀
      · left
        have h1 := (abs_le.1 (hTU y ⟨hy, mem_ball_zero_iff.2 hyc⟩)).1
        change T y - K' * ‖y‖ ^ 3 ≤ s
        have hys' : v y ≤ s := hys
        linarith
      · right; exact not_lt.1 hyc
    rcases closure_minimal hsub hS hzt with h | h
    · exact h
    · exact absurd hz (not_lt.2 h)
  have hcl_up : ∀ z ∈ closure U, (z, T z + K' * ‖z‖ ^ 3) ∈ closure (upperGraph Ω v) := by
    intro z hz
    refine map_mem_closure (f := fun y : F => (y, T y + K' * ‖y‖ ^ 3))
      (continuous_id.prodMk (hTc.add (continuous_const.mul (continuous_norm.pow 3)))) hz ?_
    intro y hy
    refine ⟨(hmemU y hy).1, ?_⟩
    have h1 := (abs_le.1 (hTU y hy)).2
    change v y ≤ T y + K' * ‖y‖ ^ 3
    linarith
  have hclΩ : ∀ y ∈ closure Ω, ‖y‖ ≤ 1 / k := fun y hy =>
    mem_closedBall_zero_iff.1 (closure_minimal
      (fun x hx => mem_closedBall_zero_iff.2 (hout x hx).le) isClosed_closedBall hy)
  -- the face values
  set q : F → ℝ := fun y => ⟪Q y, y⟫ / 2 with hq
  set a : ℝ := 2 * L1 + 1 with ha
  have ha0 : 0 < a := by positivity
  set r₁ : ℝ := min (min k c₀ / 2) (k / a ^ 2) with hr₁
  have hkc : 0 < min k c₀ := lt_min hk hc₀
  have hr₁0 : 0 < r₁ := lt_min (half_pos hkc) (by positivity)
  have hface : ∀ z : F, ⟪z, e⟫ = 0 → ‖z‖ < r₁ → |T z - q z| ≤ K' * ‖z‖ ^ 3 := by
    intro z hz hzr
    have hzr' : ‖z‖ < min k c₀ :=
      hzr.trans_le ((min_le_left _ _).trans (half_le_self hkc.le))
    have hzU := hfaceU z hz hzr'
    have hzc0 : ‖z‖ < c₀ := hzr'.trans_le (min_le_right _ _)
    have hzfr : z ∈ frontier Ω := by
      rw [hΩo.frontier_eq]
      refine ⟨closure_mono inter_subset_left hzU, fun hzΩ => ?_⟩
      have := hpos z hzΩ
      rw [hz] at this
      exact lt_irrefl _ this
    have hqz : q z = ⟪Q z, z⟫ / 2 := rfl
    have h1 : T z - K' * ‖z‖ ^ 3 ≤ q z := by
      have hd : (z, q z) ∈ dataGraph Ω (fun x => (savinDataQ q e x : EReal)) := by
        refine ⟨hzfr, ?_⟩
        change ((savinDataQ q e z : ℝ) : EReal) ≤ ((q z : ℝ) : EReal)
        rw [EReal.coe_le_coe_iff, savinDataQ, if_pos hz]
        exact min_le_right _ _
      have he' : (z, q z) ∈ envelopeGraph Ω (fun x => (savinDataQ q e x : EReal)) :=
        ⟨subset_closedConvexHull hd, mk_mem_prod hzfr (mem_univ _)⟩
      rw [← hbd] at he'
      exact hcl_low z (q z) he'.1 hzc0
    have h2 : q z ≤ T z + K' * ‖z‖ ^ 3 := by
      have hb : (z, T z + K' * ‖z‖ ^ 3) ∈ bdryGraph Ω v :=
        ⟨hcl_up z hzU, mk_mem_prod hzfr (mem_univ _)⟩
      rw [hbd] at hb
      set Hs : Set (F × ℝ) := {p | ⟪Q z, p.1⟫ - ⟪p.1, e⟫ * ⟪Q z, e⟫ - p.2 ≤ q z} with hHs
      have hHc : IsClosed Hs := isClosed_le (by fun_prop) continuous_const
      have hHv : Convex ℝ Hs := by
        refine convex_halfSpace_le ⟨fun p p' => ?_, fun c p => ?_⟩ _
        · simp only [Prod.fst_add, Prod.snd_add, inner_add_right, inner_add_left]; ring
        · simp only [Prod.smul_fst, Prod.smul_snd, real_inner_smul_right, real_inner_smul_left,
            smul_eq_mul]
          ring
      have hqz0 : 0 ≤ q z := le_trans (by positivity) (hlow z hz)
      have hDH : dataGraph Ω (fun x => (savinDataQ q e x : EReal)) ⊆ Hs := by
        rintro ⟨y, s⟩ ⟨hyfr, hys⟩
        have hys' : savinDataQ q e y ≤ s := EReal.coe_le_coe_iff.1 hys
        have hy1 : ‖y‖ ≤ 1 / k := hclΩ y (frontier_subset_closure hyfr)
        -- the tangent plane is below `1/2`
        have hℓ : ⟪Q z, y⟫ - ⟪y, e⟫ * ⟪Q z, e⟫ ≤ 1 / 2 := by
          set y' := tanPart e y with hy'
          have hy'e : ⟪y', e⟫ = 0 := inner_tanPart he y
          have hy'n : ‖y'‖ ≤ 1 / k := (norm_tanPart_le he y).trans hy1
          have e1 : ⟪Q z, y⟫ - ⟪y, e⟫ * ⟪Q z, e⟫ = ⟪Q z, y'⟫ := by
            rw [hy', tanPart, inner_sub_right, real_inner_smul_right]
          set τ : ℝ := a / k with hτ
          have hτ0 : 0 < τ := by positivity
          have e2 : ⟪Q z, y'⟫ = ⟪Q (τ • z), τ⁻¹ • y'⟫ := by
            rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
              mul_inv_cancel₀ hτ0.ne', one_mul]
          have hpol := inner_le_of_face hQ hL0.le hL1 hlow hup (u := τ • z) (w := τ⁻¹ • y')
            (by rw [real_inner_smul_left, hz, mul_zero])
            (by rw [real_inner_smul_left, hy'e, mul_zero])
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hτ0.le,
            Real.norm_of_nonneg (inv_nonneg.2 hτ0.le)] at hpol
          have hX : τ * ‖z‖ ≤ 1 / a := by
            have hz1 : ‖z‖ ≤ k / a ^ 2 := hzr.le.trans (min_le_right _ _)
            calc τ * ‖z‖ ≤ τ * (k / a ^ 2) := mul_le_mul_of_nonneg_left hz1 hτ0.le
              _ = 1 / a := by rw [hτ]; field_simp
          have hY : τ⁻¹ * ‖y'‖ ≤ 1 / a := by
            calc τ⁻¹ * ‖y'‖ ≤ τ⁻¹ * (1 / k) :=
                  mul_le_mul_of_nonneg_left hy'n (inv_nonneg.2 hτ0.le)
              _ = 1 / a := by rw [hτ]; field_simp
          have hX0 : 0 ≤ τ * ‖z‖ := by positivity
          have hY0 : 0 ≤ τ⁻¹ * ‖y'‖ := by positivity
          have hX2 : (τ * ‖z‖) ^ 2 ≤ (1 / a) ^ 2 := pow_le_pow_left₀ hX0 hX 2
          have hY2 : (τ⁻¹ * ‖y'‖) ^ 2 ≤ (1 / a) ^ 2 := pow_le_pow_left₀ hY0 hY 2
          have hfin : L1 * ((1 / a) ^ 2 + (1 / a) ^ 2) ≤ 1 / 2 := by
            rw [div_pow, one_pow, ← two_mul, ← mul_assoc, mul_div_assoc', div_le_div_iff₀
              (by positivity) (by norm_num)]
            nlinarith
          rw [e1, e2]
          calc _ ≤ L1 * ((τ * ‖z‖) ^ 2 + (τ⁻¹ * ‖y'‖) ^ 2) := hpol
            _ ≤ L1 * ((1 / a) ^ 2 + (1 / a) ^ 2) := by gcongr
            _ ≤ 1 / 2 := hfin
        change ⟪Q z, y⟫ - ⟪y, e⟫ * ⟪Q z, e⟫ - s ≤ q z
        unfold savinDataQ at hys'
        split_ifs at hys' with hye
        · have hle2 : ⟪Q z, y⟫ - ⟪y, e⟫ * ⟪Q z, e⟫ - q z ≤ q y := by
            have h3 := hlow (y - z) (by rw [inner_sub_left, hye, hz, sub_zero])
            have s1 : ⟪Q y, z⟫ = ⟪Q z, y⟫ := by rw [hQ]; exact real_inner_comm _ _
            have e3 : ⟪Q (y - z), y - z⟫ = ⟪Q y, y⟫ - 2 * ⟪Q z, y⟫ + ⟪Q z, z⟫ := by
              rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, s1]; ring
            rw [e3] at h3
            have : 0 ≤ L0 * ‖y - z‖ ^ 2 := by positivity
            have hqy : q y = ⟪Q y, y⟫ / 2 := rfl
            rw [hye, zero_mul, sub_zero, hqy, hqz]
            linarith
          have hle1 : ⟪Q z, y⟫ - ⟪y, e⟫ * ⟪Q z, e⟫ - q z ≤ 1 := by linarith
          have := le_min hle1 hle2
          linarith
        · linarith
      have hmem := closedConvexHull_min hDH hHv hHc hb.1
      have hmem' : ⟪Q z, z⟫ - ⟪z, e⟫ * ⟪Q z, e⟫ - (T z + K' * ‖z‖ ^ 3) ≤ q z := hmem
      rw [hz, zero_mul, sub_zero] at hmem'
      linarith
    rw [abs_le]
    constructor <;> linarith
  -- `v₀ = 0`
  have hv₀ : v₀ = 0 := by
    have h := hface 0 (inner_zero_left _) (by rw [norm_zero]; exact hr₁0)
    have e : T 0 - q 0 = v₀ := by simp [hTdef, hq]
    rw [e, norm_zero] at h
    have : |v₀| ≤ 0 := by simpa using h
    exact abs_nonpos_iff.1 this
  -- identification on the face
  have hid : ∀ z : F, ⟪z, e⟫ = 0 → ⟪g₀, z⟫ = 0 ∧ ⟪A₀ z, z⟫ = ⟪Q z, z⟫ := by
    intro z hz
    have hpoly : ∀ t, 0 < t → t < r₁ / (‖z‖ + 1) →
        |⟪g₀, z⟫ * t + (⟪A₀ z, z⟫ - ⟪Q z, z⟫) / 2 * t ^ 2| ≤ K' * ‖z‖ ^ 3 * t ^ 3 := by
      intro t ht htt
      have htz : ‖t • z‖ < r₁ := by
        rw [norm_smul, Real.norm_of_nonneg ht.le]
        rw [lt_div_iff₀ (by positivity)] at htt
        nlinarith [norm_nonneg z]
      have h := hface (t • z) (by rw [real_inner_smul_left, hz, mul_zero]) htz
      have e1 : T (t • z) - q (t • z) =
          ⟪g₀, z⟫ * t + (⟪A₀ z, z⟫ - ⟪Q z, z⟫) / 2 * t ^ 2 := by
        simp only [hTdef, hq, hv₀, map_smul, real_inner_smul_left, real_inner_smul_right]
        ring
      rw [e1, norm_smul, Real.norm_of_nonneg ht.le] at h
      calc _ ≤ K' * (t * ‖z‖) ^ 3 := h
        _ = K' * ‖z‖ ^ 3 * t ^ 3 := by ring
    have hp := poly_zero (by positivity) hpoly
    exact ⟨hp.1, by linarith [hp.2]⟩
  set γ := ⟪g₀, e⟫ with hγ
  have hgx : ∀ x : F, ⟪g₀, x⟫ = γ * ⟪x, e⟫ := fun x => by
    have h1 := (hid (tanPart e x) (inner_tanPart he x)).1
    have h2 : x = tanPart e x + ⟪x, e⟫ • e := by rw [tanPart]; abel
    conv_lhs => rw [h2]
    rw [inner_add_right, h1, real_inner_smul_right, hγ]
    ring
  have happ : ∀ u : F, Continuous fun A : F →L[ℝ] F => A u := fun u =>
    continuous_id.clm_apply continuous_const
  refine ⟨γ, ?_, A₀, ?_, ?_, ?_, ?_, fun x hx => (hid x hx).2, fun x hx hxc => ?_⟩
  · have hg : ‖g₀‖ ≤ c₀⁻¹ := le_of_tendsto hg₀.norm
      (eventually_nhdsWithin_of_forall fun x hx => (HU x hx).2.2.2.1)
    calc |γ| ≤ ‖g₀‖ * ‖e‖ := abs_real_inner_le_norm _ _
      _ ≤ c₀⁻¹ := by rw [he, mul_one]; exact hg
  · intro u w
    have h1 : Tendsto (fun y => ⟪hessian v y u, w⟫) (𝓝[U] 0) (𝓝 ⟪A₀ u, w⟫) :=
      (((happ u).tendsto A₀).comp hA₀).inner tendsto_const_nhds
    have h2 : Tendsto (fun y => ⟪u, hessian v y w⟫) (𝓝[U] 0) (𝓝 ⟪u, A₀ w⟫) :=
      tendsto_const_nhds.inner (((happ w).tendsto A₀).comp hA₀)
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hessian_inner_symm (hC2.contDiffAt (hUo.mem_nhds hy)) u w).symm
  · exact le_of_tendsto hA₀.norm
      (eventually_nhdsWithin_of_forall fun x hx => (HU x hx).2.2.2.2.1)
  · intro z
    have h1 : Tendsto (fun y => ⟪hessian v y z, z⟫) (𝓝[U] 0) (𝓝 ⟪A₀ z, z⟫) :=
      (((happ z).tendsto A₀).comp hA₀).inner tendsto_const_nhds
    exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall fun x hx => (HU x hx).2.2.2.2.2.1 z)
  · have hdet := BoundaryPointwise.det_hessian_eq_one_of_viscosity hΩo hUo inter_subset_left hC2
      hvc hge hle
    have h1 : Tendsto (fun y => (hessian v y).det) (𝓝[U] 0) (𝓝 A₀.det) :=
      ((continuous_clm_det (m := m)).tendsto A₀).comp hA₀
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hdet y hy).symm
  · have hxU : x ∈ U := ⟨hx, mem_ball_zero_iff.2 hxc⟩
    have h := hTU x hxU
    have e : v x - T x = v x - γ * ⟪x, e⟫ - ⟪A₀ x, x⟫ / 2 := by
      simp only [hTdef, hv₀, hgx]; ring
    rw [e] at h
    refine h.trans ?_
    have : K' ≤ c₀⁻¹ := by rw [hK']; linarith [inv_pos.2 hc₀]
    exact mul_le_mul_of_nonneg_right this (by positivity)

end MongeAmpere.BoundaryExpansion

end
