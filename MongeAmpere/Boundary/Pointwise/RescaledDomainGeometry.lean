/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.QuadraticCorrection

/-!
# Savin's Lemma 7.5: geometry of the class of Lemma 7.4 near the origin

Source: Savin, arXiv 1101.5436, Lemma 7.5 and its proof, pp. 31–32 ("by Theorem 2.6, `u_∞`
satisfies `B⁺_k ⊂ Ω_∞ ⊂ B⁺_{k⁻¹}`"). Here `w`, `D` satisfy `RescaledData` (a)–c) of Lemma 7.4) and
`0 ∈ closure D`.

* `frontier_inner_le`: on `∂D ∩ B_{min(1, k⁻¹)}`, `x_n ≤ 2σ|x|²` (from `|x_n - q(x')| ≤ σ|x|^{2+α}`
  and `‖q‖ ≤ σ`);
* `mem_of_inner_gt`: `{|x| < r₀, x_n > 4σr₀²} ⊆ D`, `r₀ = min(1, k⁻¹)`, `σ < 1/8` (connectedness of
  the region and a scaling argument using `0 ∈ closure D`);
* `exists_frontier_below`: the vertical segment below a point of `D` meets `∂D`;
* `secD` (the section `{w < 1}`): open, convex, in `B_{k⁻¹}`, contains `B⁺_κ ∩ {x_n > 4σr₀²}`
  (`κ = min(k, k⁻¹)`) and the ball `B_{κ/4}(κ e/2)`;
* `w_le_face`, `w_le_of_ball`: upper bounds for `w` by convexity.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryExpansion.Compactness

open MongeAmpere

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-! ### Segments leaving an open set -/

/-- A segment from `y ∈ K` (`K` open) to `z ∉ K` meets `∂K` at `y + t (z - y)`, `0 < t ≤ 1`,
with `y + s (z - y) ∈ K` for `0 ≤ s < t`. -/
theorem exists_frontier_on_segment {K : Set F} (hK : IsOpen K) {y z : F} (hy : y ∈ K)
    (hz : z ∉ K) : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ y + t • (z - y) ∈ frontier K := by
  set γ : ℝ → F := fun t => y + t • (z - y) with hγ
  have hγc : Continuous γ := by fun_prop
  set T : Set ℝ := Icc 0 1 ∩ γ ⁻¹' Kᶜ with hT
  have hTc : IsCompact T :=
    isCompact_Icc.inter_right (hK.isClosed_compl.preimage hγc)
  have h1 : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, by simpa [hγ] using hz⟩
  obtain ⟨t, ⟨⟨ht0, ht1⟩, htK⟩, htmin⟩ := hTc.exists_isLeast ⟨1, h1⟩
  have htpos : 0 < t := by
    rcases ht0.eq_or_lt with h | h
    · exfalso; apply htK; rw [← h]; simpa [hγ] using hy
    · exact h
  have hcl : γ t ∈ closure K := by
    refine mem_closure_of_tendsto ((hγc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
    filter_upwards [Ioo_mem_nhdsLT htpos] with s hs
    by_contra hsK
    have := htmin ⟨⟨hs.1.le, (hs.2.trans_le ht1).le⟩, hsK⟩
    linarith [hs.2]
  exact ⟨t, htpos, ht1, hcl, by rw [hK.interior_eq]; exact htK⟩

/-- A preconnected... convex set meeting `K` and `Kᶜ` meets `∂K` (`K` open). -/
theorem frontier_meets_of_convex {K H : Set F} (hK : IsOpen K) (hH : Convex ℝ H) {y z : F}
    (hyH : y ∈ H) (hzH : z ∈ H) (hy : y ∈ K) (hz : z ∉ K) : (H ∩ frontier K).Nonempty := by
  obtain ⟨t, ht0, ht1, hfr⟩ := exists_frontier_on_segment hK hy hz
  refine ⟨_, ?_, hfr⟩
  have : y + t • (z - y) = (1 - t) • y + t • z := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [this]
  exact hH hyH hzH (by linarith) ht0.le (by ring)

/-! ### Elementary facts on `e` -/

theorem inner_self_e {e : F} (he : ‖e‖ = 1) : ⟪e, e⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, he]; norm_num

theorem norm_sq_split {e : F} (he : ‖e‖ = 1) (x : F) :
    ‖x‖ ^ 2 = ‖tanPart e x‖ ^ 2 + ⟪x, e⟫ ^ 2 := by
  have h1 : x = tanPart e x + ⟪x, e⟫ • e := by rw [tanPart]; abel
  have hte : ⟪tanPart e x, e⟫ = 0 := by
    rw [tanPart, inner_sub_left, real_inner_smul_left, inner_self_e he]; ring
  have h2 := norm_add_sq_real (tanPart e x) (⟪x, e⟫ • e)
  rw [real_inner_smul_right, hte, ← h1] at h2
  rw [h2, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem abs_inner_le {e : F} (he : ‖e‖ = 1) (x : F) : |⟪x, e⟫| ≤ ‖x‖ := by
  have := abs_real_inner_le_norm x e
  rwa [he, mul_one] at this

theorem tanPart_sub_smul {e : F} (he : ‖e‖ = 1) (x : F) (t : ℝ) :
    tanPart e (x - t • e) = tanPart e x := by
  simp only [tanPart, inner_sub_left, real_inner_smul_left, inner_self_e he, mul_one, sub_smul]
  abel

theorem tanPart_add_smul {e : F} (he : ‖e‖ = 1) (x : F) (t : ℝ) :
    tanPart e (x + t • e) = tanPart e x := by
  have := tanPart_sub_smul he x (-t)
  rwa [neg_smul, sub_neg_eq_add] at this

theorem inner_sub_smul_e {e : F} (he : ‖e‖ = 1) (x : F) (t : ℝ) :
    ⟪x - t • e, e⟫ = ⟪x, e⟫ - t := by
  rw [inner_sub_left, real_inner_smul_left, inner_self_e he, mul_one]

theorem inner_add_smul_e {e : F} (he : ‖e‖ = 1) (x : F) (t : ℝ) :
    ⟪x + t • e, e⟫ = ⟪x, e⟫ + t := by
  rw [inner_add_left, real_inner_smul_left, inner_self_e he, mul_one]

/-- `|q(x')| ≤ ‖q‖ |x|²`. -/
theorem abs_bilin_tanPart_le {e : F} (he : ‖e‖ = 1) (B : F →L[ℝ] F →L[ℝ] ℝ) (x : F) :
    |B (tanPart e x) (tanPart e x)| ≤ ‖B‖ * ‖x‖ ^ 2 := by
  have h1 := B.le_opNorm₂ (tanPart e x) (tanPart e x)
  rw [Real.norm_eq_abs] at h1
  have h2 := norm_tanPart_le he x
  refine h1.trans ?_
  rw [sq, ← mul_assoc]
  gcongr

theorem rpow_le_sq {x α : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hα : 0 ≤ α) : x ^ (2 + α) ≤ x ^ 2 := by
  rw [← Real.rpow_two]
  rcases hx0.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
  · exact Real.rpow_le_rpow_of_exponent_ge h hx1 (by linarith)

/-! ### The frontier near the origin is low -/

variable {k σ α f₀ lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin (m + 1))}
  {D : Set (EuclideanSpace ℝ (Fin (m + 1)))} {w g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {Bq Bp : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}

/-- `r₀ = min(1, k⁻¹)`. -/
@[expose] noncomputable def rad (k : ℝ) : ℝ := min 1 k⁻¹

/-- `κ = min(k, k⁻¹)`. -/
@[expose] noncomputable def kap (k : ℝ) : ℝ := min k k⁻¹

theorem rad_pos (hk : 0 < k) : 0 < rad k := lt_min one_pos (inv_pos.2 hk)

theorem rad_le_one (k : ℝ) : rad k ≤ 1 := min_le_left _ _

theorem rad_le_inv (k : ℝ) : rad k ≤ k⁻¹ := min_le_right _ _

theorem kap_pos (hk : 0 < k) : 0 < kap k := lt_min hk (inv_pos.2 hk)

theorem kap_le (k : ℝ) : kap k ≤ k := min_le_left _ _

theorem kap_le_inv (k : ℝ) : kap k ≤ k⁻¹ := min_le_right _ _

theorem kap_le_one (hk : 0 < k) : kap k ≤ 1 := by
  rcases le_total k 1 with h | h
  · exact (kap_le k).trans h
  · exact (kap_le_inv k).trans (inv_le_one_of_one_le₀ h)

theorem kap_le_rad (hk : 0 < k) : kap k ≤ rad k := le_min (kap_le_one hk) (kap_le_inv k)

theorem inv_le_inv_kap (hk : 0 < k) : k⁻¹ ≤ (kap k)⁻¹ :=
  inv_anti₀ (kap_pos hk) (kap_le k)

theorem frontier_inner_le (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) (hα : 0 ≤ α) {x : F}
    (hx : x ∈ frontier D) (hxr : ‖x‖ ≤ rad k) : ⟪x, e⟫ ≤ 2 * σ * ‖x‖ ^ 2 := by
  have h1 := R.bdry_q x hx (hxr.trans (rad_le_inv k))
  have h2 := abs_bilin_tanPart_le R.norm_e Bq x
  have h3 : ‖x‖ ^ (2 + α) ≤ ‖x‖ ^ 2 := rpow_le_sq (norm_nonneg _) (hxr.trans (rad_le_one k)) hα
  have h4 : ‖Bq‖ * ‖x‖ ^ 2 ≤ σ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right R.q_small (sq_nonneg _)
  have hσ : 0 ≤ σ := (norm_nonneg _).trans R.q_small
  have h5 : σ * ‖x‖ ^ (2 + α) ≤ σ * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left h3 hσ
  rw [abs_le] at h1 h2
  linarith

/-! ### The region above the frontier lies in `D` -/

/-- `H_r = {|x| < r, x_n > 4σr²}`. -/
@[expose] def upReg (e : F) (σ r : ℝ) : Set F := {x | ‖x‖ < r ∧ 4 * σ * r ^ 2 < ⟪x, e⟫}

theorem convex_upReg (e : F) (σ r : ℝ) : Convex ℝ (upReg e σ r) := by
  have h1 : Convex ℝ (ball (0 : F) r) := convex_ball 0 r
  have h2 : Convex ℝ {x : F | 4 * σ * r ^ 2 < ⟪x, e⟫} :=
    convex_halfSpace_gt ⟨fun x y => inner_add_left x y e, fun c x => real_inner_smul_left x e c⟩ _
  have : upReg e σ r = ball 0 r ∩ {x : F | 4 * σ * r ^ 2 < ⟪x, e⟫} := by
    ext x; simp [upReg, mem_ball, dist_zero_right]
  rw [this]; exact h1.inter h2

theorem upReg_frontier_empty (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) (hα : 0 ≤ α)
    {r : ℝ} (hr : 0 < r) (hrr : r ≤ rad k) (hσ : 0 < σ) : upReg e σ r ∩ frontier D = ∅ := by
  ext x
  simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
  intro ⟨hx1, hx2⟩ hfr
  have h := frontier_inner_le R hα hfr (hx1.le.trans hrr)
  have : ‖x‖ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hx1 (norm_nonneg _) two_ne_zero
  nlinarith

/-- `H_r ⊆ D` or `H_r ∩ D = ∅`. -/
theorem upReg_dichotomy (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) (hα : 0 ≤ α)
    {r : ℝ} (hr : 0 < r) (hrr : r ≤ rad k) (hσ : 0 < σ) :
    upReg e σ r ⊆ D ∨ ∀ x ∈ upReg e σ r, x ∉ D := by
  by_cases hsub : upReg e σ r ⊆ D
  · exact Or.inl hsub
  refine Or.inr fun y hyH hyD => ?_
  obtain ⟨z, hzH, hzD⟩ := Set.not_subset.1 hsub
  obtain ⟨p, hp⟩ := frontier_meets_of_convex R.isOpen (convex_upReg e σ r) hyH hzH hyD hzD
  have := upReg_frontier_empty R hα hr hrr hσ
  rw [this] at hp; exact hp

theorem mem_upReg_smul {e : F} (he : ‖e‖ = 1) {σ r t : ℝ} (hσ : 0 ≤ σ)
    (ht0 : 4 * σ * r ^ 2 < t) (htr : t < r) : t • e ∈ upReg e σ r := by
  have ht : 0 < t := lt_of_le_of_lt (by positivity) ht0
  refine ⟨?_, ?_⟩
  · rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht.le]; exact htr
  · rw [real_inner_smul_left, inner_self_e he, mul_one]; exact ht0

/-- If `H_r ∩ D = ∅` then `H_{r/2} ∩ D = ∅`. -/
theorem upReg_half (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) (hα : 0 ≤ α)
    {r : ℝ} (hr : 0 < r) (hrr : r ≤ rad k) (hσ : 0 < σ) (hσr : 8 * σ * r < 1)
    (h : ∀ x ∈ upReg e σ r, x ∉ D) : ∀ x ∈ upReg e σ (r / 2), x ∉ D := by
  rcases upReg_dichotomy R hα (half_pos hr) ((half_le_self hr.le).trans hrr) hσ with h1 | h1
  · exfalso
    set t : ℝ := (4 * σ * r ^ 2 + r / 2) / 2 with ht
    have hlt : 4 * σ * r ^ 2 < r / 2 := by nlinarith
    have hq : 4 * σ * (r / 2) ^ 2 ≤ 4 * σ * r ^ 2 := by nlinarith
    have hmem : t • e ∈ upReg e σ (r / 2) := mem_upReg_smul R.norm_e hσ.le (by linarith) (by linarith)
    have hmem' : t • e ∈ upReg e σ r := mem_upReg_smul R.norm_e hσ.le (by linarith) (by linarith)
    exact h _ hmem' (h1 hmem)
  · exact h1

/-- **The region `H_r` lies in `D`** for `r ≤ r₀ = min(1, k⁻¹)`, `8σr < 1`. -/
theorem upReg_subset (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) (hα : 0 ≤ α)
    (h0 : (0 : F) ∈ closure D) {r : ℝ} (hr : 0 < r) (hrr : r ≤ rad k) (hσ : 0 < σ)
    (hσr : 8 * σ * r < 1) : upReg e σ r ⊆ D := by
  rcases upReg_dichotomy R hα hr hrr hσ with h | h
  · exact h
  exfalso
  have hall : ∀ j : ℕ, ∀ x ∈ upReg e σ (r / 2 ^ j), x ∉ D := by
    intro j
    induction j with
    | zero => simpa using h
    | succ j ih =>
      have hrj : 0 < r / 2 ^ j := by positivity
      have hrj1 : r / 2 ^ j ≤ r := div_le_self hr.le (one_le_pow₀ (by norm_num))
      have := upReg_half R hα hrj (hrj1.trans hrr) hσ
        (lt_of_le_of_lt (by nlinarith) hσr) ih
      rwa [div_div, ← pow_succ] at this
  -- a point of `D`
  obtain ⟨z, hzD, -⟩ := Metric.mem_closure_iff.1 h0 1 one_pos
  have hzn : 0 < ⟪z, e⟫ := R.inner_pos z hzD
  have hz0 : 0 < ‖z‖ := lt_of_lt_of_le hzn ((le_abs_self _).trans (abs_inner_le R.norm_e z))
  -- a small scale
  set b : ℝ := min (2 * ‖z‖) (⟪z, e⟫ / (8 * σ * ‖z‖)) with hb
  have hb0 : 0 < b := lt_min (by positivity) (by positivity)
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < b / r by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  set ρ : ℝ := r / 2 ^ j with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρb : ρ < b := by
    have : ρ = r * (1 / 2) ^ j := by rw [hρ, one_div, inv_pow, div_eq_mul_inv]
    rw [this]
    rw [lt_div_iff₀ hr] at hj
    linarith
  have hρ1 : ρ < 2 * ‖z‖ := hρb.trans_le (min_le_left _ _)
  have hρ2 : ρ < ⟪z, e⟫ / (8 * σ * ‖z‖) := hρb.trans_le (min_le_right _ _)
  set t : ℝ := ρ / (2 * ‖z‖) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; exact hρ1.le
  have htz : t • z ∈ D := by
    have := (R.convex.combo_closure_interior_mem_interior h0 (R.isOpen.interior_eq.symm ▸ hzD)
      (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring))
    rwa [smul_zero, zero_add, R.isOpen.interior_eq] at this
  refine hall j (t • z) ⟨?_, ?_⟩ htz
  · rw [norm_smul, Real.norm_of_nonneg ht0.le, ht]
    have : ρ / (2 * ‖z‖) * ‖z‖ = ρ / 2 := by field_simp
    rw [this]; linarith
  · rw [real_inner_smul_left, ht]
    rw [lt_div_iff₀ (by positivity)] at hρ2
    have : ρ / (2 * ‖z‖) * ⟪z, e⟫ = ρ * ⟪z, e⟫ / (2 * ‖z‖) := by ring
    rw [this, lt_div_iff₀ (by positivity)]
    nlinarith

/-- **`{|x| < r₀, x_n > 4σr₀²} ⊆ D`**, `r₀ = min(1, k⁻¹)`, `σ < 1/8`. -/
theorem mem_of_inner_gt (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) (hα : 0 ≤ α)
    (h0 : (0 : F) ∈ closure D) (hσ : 0 < σ) (hσ8 : 8 * σ < 1) {x : F} (hx : ‖x‖ < rad k)
    (hxn : 4 * σ * rad k ^ 2 < ⟪x, e⟫) : x ∈ D :=
  upReg_subset R hα h0 (rad_pos R.k_pos) le_rfl hσ
    (by have := rad_le_one k; have := rad_pos R.k_pos; nlinarith) ⟨hx, hxn⟩

/-! ### The frontier point below a point of `D` -/

/-- Below `x ∈ D` there is a point `x - t e ∈ ∂D`, `0 < t ≤ x_n`, `|x - te| ≤ |x|`. -/
theorem exists_frontier_below (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) {x : F}
    (hx : x ∈ D) : ∃ t : ℝ, 0 < t ∧ t ≤ ⟪x, e⟫ ∧ x - t • e ∈ frontier D ∧
      ‖x - t • e‖ ≤ ‖x‖ := by
  have he := R.norm_e
  have hxn := R.inner_pos x hx
  have hz : x - ⟪x, e⟫ • e ∉ D := fun h => by
    have := R.inner_pos _ h
    rw [inner_sub_smul_e he] at this; linarith
  obtain ⟨s, hs0, hs1, hfr⟩ := exists_frontier_on_segment R.isOpen hx hz
  have hpt : x + s • (x - ⟪x, e⟫ • e - x) = x - (s * ⟪x, e⟫) • e := by
    rw [sub_sub_cancel_left, smul_neg, smul_smul]; abel
  rw [hpt] at hfr
  refine ⟨s * ⟪x, e⟫, by positivity, mul_le_of_le_one_left hxn.le hs1, hfr, ?_⟩
  have h1 := norm_sq_split he (x - (s * ⟪x, e⟫) • e)
  have h2 := norm_sq_split he x
  rw [tanPart_sub_smul he, inner_sub_smul_e he] at h1
  have h3 : (⟪x, e⟫ - s * ⟪x, e⟫) ^ 2 ≤ ⟪x, e⟫ ^ 2 := by
    have ha : 0 ≤ ⟪x, e⟫ - s * ⟪x, e⟫ := by nlinarith
    have hb : ⟪x, e⟫ - s * ⟪x, e⟫ ≤ ⟪x, e⟫ := by nlinarith
    exact pow_le_pow_left₀ ha hb 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)

/-! ### The section `{w < 1}` -/

/-- The section `S = {x ∈ D : w x < 1}`. -/
@[expose] def secD (D : Set F) (w : F → ℝ) : Set F := {x | x ∈ D ∧ w x < 1}

theorem isOpen_secD (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) : IsOpen (secD D w) := by
  have := (R.continuousOn.mono subset_closure).isOpen_inter_preimage R.isOpen
    (isOpen_Iio (a := (1 : ℝ)))
  convert this using 1
  ext x; simp [secD]

theorem convex_secD (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) : Convex ℝ (secD D w) :=
  (R.convexOn.subset subset_closure R.convex).convex_lt 1

theorem secD_subset (D : Set F) (w : F → ℝ) : secD D w ⊆ D := fun _ h => h.1

theorem norm_lt_of_mem_closure_secD (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) {x : F}
    (hx : x ∈ closure (secD D w)) : ‖x‖ ≤ k⁻¹ ∧ w x ≤ 1 ∧ x ∈ closure D := by
  have hxD : x ∈ closure D := closure_mono (secD_subset D w) hx
  have hK : IsClosed {y : F | y ∈ closure D ∧ ‖y‖ ≤ k⁻¹ ∧ w y ≤ 1} := by
    have h1 : IsClosed {y : F | y ∈ closure D ∧ w y ≤ 1} :=
      R.continuousOn.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
    have h2 : IsClosed {y : F | ‖y‖ ≤ k⁻¹} := isClosed_le continuous_norm continuous_const
    convert h1.inter h2 using 1
    ext y; simp only [mem_ofPred_eq, mem_inter_iff]; tauto
  have hsub : secD D w ⊆ {y : F | y ∈ closure D ∧ ‖y‖ ≤ k⁻¹ ∧ w y ≤ 1} := fun y hy =>
    ⟨subset_closure hy.1, (R.sec_outer y (subset_closure hy.1) hy.2).le, hy.2.le⟩
  have := closure_minimal hsub hK hx
  exact ⟨this.2.1, this.2.2, hxD⟩

theorem secD_subset_ball (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) :
    secD D w ⊆ ball 0 k⁻¹ := fun x hx => by
  rw [mem_ball, dist_zero_right]
  exact R.sec_outer x (subset_closure hx.1) hx.2

/-- Points of `B_k ∩ {x_n > 4σr₀²}` with `|x| < r₀` lie in the section. -/
theorem mem_secD (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) (hα : 0 ≤ α)
    (h0 : (0 : F) ∈ closure D) (hσ : 0 < σ) (hσ8 : 8 * σ < 1) {x : F} (hx : ‖x‖ < rad k)
    (hxk : ‖x‖ ≤ k) (hxn : 4 * σ * rad k ^ 2 < ⟪x, e⟫) : x ∈ secD D w := by
  have hxD := mem_of_inner_gt R hα h0 hσ hσ8 hx hxn
  exact ⟨hxD, R.sec_inner x (subset_closure hxD) hxk⟩

/-- `B⁺_κ ∩ {x_n > 4σr₀²}` lies in the section, `κ = min(k, k⁻¹)`. -/
theorem mem_secD_kap (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) (hα : 0 ≤ α)
    (h0 : (0 : F) ∈ closure D) (hσ : 0 < σ) (hσ8 : 8 * σ < 1) {x : F} (hx : ‖x‖ < kap k)
    (hxn : 4 * σ * rad k ^ 2 < ⟪x, e⟫) : x ∈ secD D w :=
  mem_secD R hα h0 hσ hσ8 (hx.trans_le (kap_le_rad R.k_pos)) (hx.le.trans (kap_le k)) hxn

/-- The ball `B_{κ/4}(κ e / 2)` lies in the section once `4σr₀² < κ/4`. -/
theorem ball_subset_secD (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) (hα : 0 ≤ α)
    (h0 : (0 : F) ∈ closure D) (hσ : 0 < σ) (hσ8 : 8 * σ < 1)
    (hσk : 4 * σ * rad k ^ 2 < kap k / 4) :
    ball ((kap k / 2) • e) (kap k / 4) ⊆ secD D w := by
  intro x hx
  have he := R.norm_e
  have hκ := kap_pos R.k_pos
  rw [mem_ball, dist_eq_norm] at hx
  have hce : ‖(kap k / 2) • e‖ = kap k / 2 := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
  refine mem_secD_kap R hα h0 hσ hσ8 ?_ ?_
  · have := norm_le_insert' x ((kap k / 2) • e)
    have := norm_sub_norm_le x ((kap k / 2) • e)
    linarith
  · have h1 := abs_inner_le he (x - (kap k / 2) • e)
    rw [inner_sub_left, real_inner_smul_left, inner_self_e he, mul_one, abs_le] at h1
    linarith

/-! ### Upper bounds by convexity -/

theorem w_le_combo (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) {y b : F}
    (hy : y ∈ closure D) (hb : b ∈ closure D) (hwb : w b ≤ 1) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : w (y + s • (b - y)) ≤ w y + s := by
  have hpt : y + s • (b - y) = (1 - s) • y + s • b := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [hpt]
  have h := R.convexOn.2 hy hb (by linarith : (0 : ℝ) ≤ 1 - s) hs0 (by ring)
  simp only [smul_eq_mul] at h
  have := R.nonneg y hy
  nlinarith

/-- **Interior upper bound**: if `w ≤ 1` on `B̄_ρ(x) ⊆ D̄` then `w x ≤ w y + |x - y|/ρ` for
`y ∈ D̄`. -/
theorem w_le_of_ball (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) {x y : F} {ρ : ℝ}
    (hρ : 0 < ρ) (hball : ∀ z, ‖z - x‖ ≤ ρ → z ∈ closure D ∧ w z ≤ 1) (hy : y ∈ closure D) :
    w x ≤ w y + ‖x - y‖ / ρ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  set d := ‖x - y‖ with hd_def
  set b : F := x + (ρ / d) • (x - y) with hb
  have hbx : ‖b - x‖ ≤ ρ := by
    rw [hb, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [div_mul_cancel₀ _ hd.ne']
  obtain ⟨hbD, hwb⟩ := hball b hbx
  set s : ℝ := d / (d + ρ) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; linarith
  have hpt : y + s • (b - y) = x := by
    have : b - y = ((d + ρ) / d) • (x - y) := by
      rw [hb, add_sub_right_comm]
      have : x - y + (ρ / d) • (x - y) = (1 + ρ / d) • (x - y) := by rw [add_smul, one_smul]
      rw [this]; congr 1; field_simp
    rw [this, smul_smul, hs, div_mul_div_cancel₀ (by positivity : d + ρ ≠ 0)]
    rw [div_self hd.ne', one_smul]; abel
  have h := w_le_combo R hy hbD hwb hs0 hs1
  rw [hpt] at h
  have : s ≤ d / ρ := div_le_div_of_nonneg_left hd.le hρ (by linarith)
  linarith

/-- **Upper bound near the face** ([S] p. 32): for `x ∈ D` with the point `x + τ₀ e` in
`B_{r₀} ∩ B̄_k` above the low frontier, `w x ≤ p(x') + σ|x|^{2+α} + x_n/τ₀`. -/
theorem w_le_face (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) (hα : 0 ≤ α)
    (h0 : (0 : F) ∈ closure D) (hσ : 0 < σ) (hσ8 : 8 * σ < 1) {x : F} (hx : x ∈ D) {τ : ℝ}
    (hτ : 4 * σ * rad k ^ 2 < τ) (hxτ : ‖x‖ + τ < rad k) (hxτk : ‖x‖ + τ ≤ k) :
    w x ≤ Bp (tanPart e x) (tanPart e x) + σ * ‖x‖ ^ (2 + α) + ⟪x, e⟫ / τ := by
  have he := R.norm_e
  have hτ0 : 0 < τ := lt_of_le_of_lt (by positivity) hτ
  obtain ⟨t, ht0, htx, hfr, hnorm⟩ := exists_frontier_below R hx
  set y := x - t • e with hy
  set b := x + τ • e with hb
  have hbn : ‖b‖ ≤ ‖x‖ + τ := by
    rw [hb]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg hτ0.le]
  have hbD : b ∈ D := by
    refine mem_of_inner_gt R hα h0 hσ hσ8 (hbn.trans_lt hxτ) ?_
    rw [hb, inner_add_smul_e he]; linarith [R.inner_pos x hx]
  have hwb : w b ≤ 1 := (R.sec_inner b (subset_closure hbD) (hbn.trans hxτk)).le
  set s : ℝ := t / (t + τ) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one (by positivity)]; linarith
  have hpt : y + s • (b - y) = x := by
    have : b - y = (t + τ) • e := by rw [hb, hy, add_smul]; abel
    rw [this, smul_smul, hs, div_mul_cancel₀ _ (by positivity : t + τ ≠ 0), hy]; abel
  have h := w_le_combo R (frontier_subset_closure hfr) (subset_closure hbD) hwb hs0 hs1
  rw [hpt] at h
  have hyr : ‖y‖ ≤ k⁻¹ := hnorm.trans ((by linarith [norm_nonneg x] : ‖x‖ ≤ rad k).trans
    (rad_le_inv k))
  have h2 := R.bdry_p y hfr hyr
  rw [hy, tanPart_sub_smul he] at h2
  have h3 : ‖x - t • e‖ ^ (2 + α) ≤ ‖x‖ ^ (2 + α) :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)
  have hst : s ≤ ⟪x, e⟫ / τ := by
    rw [hs]
    calc t / (t + τ) ≤ t / τ := div_le_div_of_nonneg_left ht0.le hτ0 (by linarith)
      _ ≤ ⟪x, e⟫ / τ := div_le_div_of_nonneg_right htx hτ0.le
  rw [abs_le] at h2
  nlinarith

end MongeAmpere.BoundaryExpansion.Compactness

end
