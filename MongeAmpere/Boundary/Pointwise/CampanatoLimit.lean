/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.ApproximationStatements

/-!
# The limit of the approximating polynomials in Savin's Theorem 7.1

Source: Savin, arXiv 1101.5436, p. 33 ("it suffices to show that `ũ` is approximated of order
`2 + α` by quadratic polynomials `l_m + P_m` in each ball of radius `r₀^m` ... and then `l̃ + P̃` is
obtained in the limit as `m → ∞` (see [C2], [CC])") and (7.12).

Savin's geometric bounds (7.12) on `l_{m+1} - l_m`, `P_{m+1} - P_m` are recovered here from the
approximation property alone (Campanato's argument): two consecutive approximations differ by
`≲ δ₀ r^{2+α}` on `Ω̃ ∩ B_r`, and `Ω̃ ∩ B_r` contains the ball `B_{r/4}(r e/2)`
(`ball_subset_dom`, from the boundary condition `x_n ≤ θ|x|²` on `∂Ω̃ ∩ B₁`), on which a
polynomial `γ x_n + ⟪B x, x⟫/2` controls its coefficients (`coeff_bound`).

* `ball_subset_dom`: `B_{r/4}(r e/2) ⊆ D` for `r ≤ 1`.
* `coeff_bound`: `‖B‖ ≤ 256 η/r²`, `|γ| ≤ 136 η/r`.
* `exists_scale`: the scale `r₀^j` of a point.
* `campanato_limit`: the limit `γ_∞ x_n + ⟪A_∞ x, x⟫/2` and `|W - l_∞ - P_∞| ≤ K δ |x|^{2+α}`.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryExpansion

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-- `θ|y|² < y_n` iff `y` lies in the ball of radius `1/(2θ)` centred at `e/(2θ)`. -/
theorem mem_ball_theta_iff {e : F} (he : ‖e‖ = 1) {θ : ℝ} (hθ : 0 < θ) (y : F) :
    y ∈ ball ((2 * θ)⁻¹ • e) (2 * θ)⁻¹ ↔ θ * ‖y‖ ^ 2 < ⟪y, e⟫ := by
  have hR : 0 < (2 * θ)⁻¹ := by positivity
  rw [mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hR.le, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg hR.le, he, mul_one]
  constructor
  · intro h
    have h1 : ‖y‖ ^ 2 < 2 * ((2 * θ)⁻¹ * ⟪y, e⟫) := by linarith
    have h2 : θ * ‖y‖ ^ 2 < θ * (2 * ((2 * θ)⁻¹ * ⟪y, e⟫)) := mul_lt_mul_of_pos_left h1 hθ
    have h3 : θ * (2 * ((2 * θ)⁻¹ * ⟪y, e⟫)) = ⟪y, e⟫ := by field_simp
    linarith
  · intro h
    have h3 : θ * (2 * ((2 * θ)⁻¹ * ⟪y, e⟫)) = ⟪y, e⟫ := by field_simp
    have h1 : ‖y‖ ^ 2 < 2 * ((2 * θ)⁻¹ * ⟪y, e⟫) := by
      by_contra hc
      have := mul_le_mul_of_nonneg_left (not_lt.1 hc) hθ.le
      linarith
    linarith

/-- **The fat ball.** If `D` is open, convex, `0 ∈ D̄`, and `x_n ≤ θ|x|²` on `∂D ∩ B₁`
(`0 < θ ≤ 1/4`), then `B_{r/4}(r e/2) ⊆ D` for `0 < r ≤ 1`. -/
theorem ball_subset_dom {e : F} (he : ‖e‖ = 1) {D : Set F} (hD : IsOpen D) (hcv : Convex ℝ D)
    (h0 : (0 : F) ∈ closure D) (hpos : ∀ x ∈ D, 0 < ⟪x, e⟫) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ : θ ≤ 1 / 4) (hfr : ∀ x ∈ frontier D, ‖x‖ < 1 → ⟪x, e⟫ ≤ θ * ‖x‖ ^ 2) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1) : ball ((r / 2) • e) (r / 4) ⊆ D := by
  set G := ball (0 : F) 1 ∩ ball ((2 * θ)⁻¹ • e) (2 * θ)⁻¹ with hG
  have hGc : Convex ℝ G := (convex_ball _ _).inter (convex_ball _ _)
  -- `G ⊆ D` by connectedness
  have hGD : G ⊆ D := by
    refine hGc.isPreconnected.subset_of_closure_inter_subset hD ?_ ?_
    · obtain ⟨z, hz⟩ := closure_nonempty_iff.1 ⟨0, h0⟩
      have hzn : 0 < ⟪z, e⟫ := hpos z hz
      set t : ℝ := min (1 / 2) (min (1 / (2 * (‖z‖ + 1))) (⟪z, e⟫ / (2 * (θ * ‖z‖ ^ 2 + 1))))
        with ht
      have ht0 : 0 < t := by positivity
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have htz : t • z ∈ D := by
        have hseg := hcv.openSegment_interior_closure_subset_interior
          (hD.interior_eq.symm ▸ hz) h0
        rw [hD.interior_eq] at hseg
        refine hseg ⟨t, 1 - t, ht0, by linarith, by ring, ?_⟩
        simp
      refine ⟨t • z, ⟨?_, ?_⟩, htz⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht0.le]
        have h1 : t ≤ 1 / (2 * (‖z‖ + 1)) := (min_le_right _ _).trans (min_le_left _ _)
        have h2 : t * (2 * (‖z‖ + 1)) ≤ 1 := by
          rwa [le_div_iff₀ (by positivity)] at h1
        nlinarith [norm_nonneg z]
      · rw [mem_ball_theta_iff he hθ0, norm_smul, Real.norm_of_nonneg ht0.le,
          real_inner_smul_left]
        have h1 : t ≤ ⟪z, e⟫ / (2 * (θ * ‖z‖ ^ 2 + 1)) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have h2 : t * (2 * (θ * ‖z‖ ^ 2 + 1)) ≤ ⟪z, e⟫ := by
          rwa [le_div_iff₀ (by positivity)] at h1
        have h3 : 0 ≤ θ * ‖z‖ ^ 2 := by positivity
        have h4 : t * (θ * ‖z‖ ^ 2) < ⟪z, e⟫ := by nlinarith
        calc θ * (t * ‖z‖) ^ 2 = t * (t * (θ * ‖z‖ ^ 2)) := by ring
          _ < t * ⟪z, e⟫ := mul_lt_mul_of_pos_left h4 ht0
    · rintro x ⟨hxc, hxG⟩
      by_contra hxD
      have hxf : x ∈ frontier D := by
        rw [frontier, hD.interior_eq]; exact ⟨hxc, hxD⟩
      have h1 := hfr x hxf (mem_ball_zero_iff.1 hxG.1)
      have h2 := (mem_ball_theta_iff he hθ0 x).1 hxG.2
      linarith
  intro y hy
  apply hGD
  rw [mem_ball, dist_eq_norm] at hy
  have hy1 : ‖y‖ < 3 * r / 4 := by
    have := norm_le_norm_add_norm_sub' y ((r / 2) • e)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he] at this
    linarith
  have hyn : r / 4 < ⟪y, e⟫ := by
    have h1 : ⟪y - (r / 2) • e, e⟫ ≥ -‖y - (r / 2) • e‖ := by
      have := abs_real_inner_le_norm (y - (r / 2) • e) e
      rw [he, mul_one] at this
      linarith [neg_abs_le ⟪y - (r / 2) • e, e⟫]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he] at h1
    linarith
  refine ⟨mem_ball_zero_iff.2 (by linarith), (mem_ball_theta_iff he hθ0 y).2 ?_⟩
  have h1 : ‖y‖ ^ 2 ≤ (3 * r / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy1.le 2
  have h2 : θ * ‖y‖ ^ 2 ≤ 1 / 4 * (3 * r / 4) ^ 2 :=
    mul_le_mul hθ h1 (sq_nonneg _) (by norm_num)
  nlinarith

/-! ### Coefficients of a quadratic polynomial bounded on a ball -/

theorem quad_second_diff (B : F →L[ℝ] F) (γ : ℝ) (e y v : F) (t : ℝ) :
    (γ * ⟪y + t • v, e⟫ + ⟪B (y + t • v), y + t • v⟫ / 2) +
      (γ * ⟪y - t • v, e⟫ + ⟪B (y - t • v), y - t • v⟫ / 2) -
      2 * (γ * ⟪y, e⟫ + ⟪B y, y⟫ / 2) = t ^ 2 * ⟪B v, v⟫ := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  ring

theorem quad_first_diff {B : F →L[ℝ] F} (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫) (γ : ℝ) {e : F}
    (he : ⟪e, e⟫ = 1) (y : F) (t : ℝ) :
    (γ * ⟪y + t • e, e⟫ + ⟪B (y + t • e), y + t • e⟫ / 2) -
      (γ * ⟪y - t • e, e⟫ + ⟪B (y - t • e), y - t • e⟫ / 2) = 2 * t * γ + 2 * t * ⟪B y, e⟫ := by
  have h1 : ⟪B e, y⟫ = ⟪B y, e⟫ := by rw [hB, real_inner_comm]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, h1, he]
  ring

/-- A self-adjoint `B` with `|⟪B v, v⟫| ≤ K |v|²` has `‖B‖ ≤ K`. -/
theorem opNorm_le_of_quad {B : F →L[ℝ] F} (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫) {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ v, |⟪B v, v⟫| ≤ K * ‖v‖ ^ 2) : ‖B‖ ≤ K := by
  have polar : ∀ v w : F, ⟪B v, w⟫ ≤ K * (‖v‖ ^ 2 + ‖w‖ ^ 2) / 2 := by
    intro v w
    have e1 : ⟪B (v + w), v + w⟫ - ⟪B (v - w), v - w⟫ = 4 * ⟪B v, w⟫ := by
      have h1 : ⟪B w, v⟫ = ⟪B v, w⟫ := by rw [hB, real_inner_comm]
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, h1]
      ring
    have h1 := (abs_le.1 (h (v + w))).2
    have h2 := (abs_le.1 (h (v - w))).1
    have p1 := norm_add_sq_real v w
    have p2 := norm_sub_sq_real v w
    nlinarith
  have hvw : ∀ v w : F, ⟪B v, w⟫ ≤ K * ‖v‖ * ‖w‖ := by
    intro v w
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
    set s := ‖w‖ / ‖v‖ with hs
    have hs0 : 0 < s := by positivity
    have h1 := polar (s • v) w
    rw [map_smul, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hs0.le] at h1
    have h2 : s * ⟪B v, w⟫ ≤ s * (K * ‖v‖ * ‖w‖) := by
      have e2 : (s * ‖v‖) ^ 2 = s * (‖v‖ * ‖w‖) := by
        rw [hs]; field_simp
      have e3 : ‖w‖ ^ 2 = s * (‖v‖ * ‖w‖) := by
        rw [hs]; field_simp
      rw [e2, e3] at h1
      linarith
    exact le_of_mul_le_mul_left h2 hs0
  refine ContinuousLinearMap.opNorm_le_bound B hK fun v => ?_
  have h1 := hvw v (B v)
  rw [real_inner_self_eq_norm_sq] at h1
  rcases eq_or_lt_of_le (norm_nonneg (B v)) with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

/-- **Coefficients from a bound on a ball.** If `|γ y_n + ⟪B y, y⟫/2| ≤ η` on `B_{r/4}(r e/2)`
(`B` self-adjoint) then `‖B‖ ≤ 256 η/r²` and `|γ| ≤ 136 η/r`. -/
theorem coeff_bound {e : F} (he : ‖e‖ = 1) {B : F →L[ℝ] F} (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫)
    {γ η r : ℝ} (hr : 0 < r)
    (h : ∀ y ∈ ball ((r / 2) • e) (r / 4), |γ * ⟪y, e⟫ + ⟪B y, y⟫ / 2| ≤ η) :
    ‖B‖ ≤ 256 * η / r ^ 2 ∧ |γ| ≤ 136 * η / r := by
  set y₀ : F := (r / 2) • e with hy₀
  have hc : y₀ ∈ ball y₀ (r / 4) := mem_ball_self (by positivity)
  have hη : 0 ≤ η := (abs_nonneg _).trans (h y₀ hc)
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hmem : ∀ v : F, ‖v‖ < r / 4 → y₀ + v ∈ ball y₀ (r / 4) ∧ y₀ - v ∈ ball y₀ (r / 4) := by
    intro v hv
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hv
    · rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hv
  have hBn : ‖B‖ ≤ 256 * η / r ^ 2 := by
    refine opNorm_le_of_quad hB (by positivity) fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
    set t := r / (8 * ‖v‖) with ht
    have ht0 : 0 < t := by positivity
    have htv : ‖t • v‖ = r / 8 := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le, ht]; field_simp
    obtain ⟨h1, h2⟩ := hmem (t • v) (by rw [htv]; linarith)
    have a1 := h _ h1
    have a2 := h _ h2
    have a0 := h y₀ hc
    have hd := quad_second_diff B γ e y₀ v t
    have hle : t ^ 2 * |⟪B v, v⟫| ≤ 4 * η := by
      rw [← abs_of_pos (pow_pos ht0 2), ← abs_mul, ← hd]
      calc _ ≤ |γ * ⟪y₀ + t • v, e⟫ + ⟪B (y₀ + t • v), y₀ + t • v⟫ / 2| +
            |γ * ⟪y₀ - t • v, e⟫ + ⟪B (y₀ - t • v), y₀ - t • v⟫ / 2| +
            2 * |γ * ⟪y₀, e⟫ + ⟪B y₀, y₀⟫ / 2| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_two]
            have := abs_add_le (γ * ⟪y₀ + t • v, e⟫ + ⟪B (y₀ + t • v), y₀ + t • v⟫ / 2)
              (γ * ⟪y₀ - t • v, e⟫ + ⟪B (y₀ - t • v), y₀ - t • v⟫ / 2)
            linarith
        _ ≤ 4 * η := by linarith
    have ht2 : t ^ 2 * (64 * ‖v‖ ^ 2) = r ^ 2 := by rw [ht]; field_simp; ring
    have key : r ^ 2 * |⟪B v, v⟫| ≤ r ^ 2 * (256 * η / r ^ 2 * ‖v‖ ^ 2) := by
      have e1 : r ^ 2 * (256 * η / r ^ 2 * ‖v‖ ^ 2) = 256 * η * ‖v‖ ^ 2 := by
        field_simp
      rw [e1, ← ht2]
      nlinarith [abs_nonneg ⟪B v, v⟫, sq_nonneg ‖v‖]
    exact le_of_mul_le_mul_left key (by positivity)
  refine ⟨hBn, ?_⟩
  set t := r / 8 with ht
  have ht0 : 0 < t := by positivity
  have hte : ‖t • e‖ = r / 8 := by rw [norm_smul, Real.norm_of_nonneg ht0.le, he, mul_one]
  obtain ⟨h1, h2⟩ := hmem (t • e) (by rw [hte]; linarith)
  have a1 := h _ h1
  have a2 := h _ h2
  have hd := quad_first_diff hB γ hee y₀ t
  have hy0n : ‖y₀‖ = r / 2 := by
    rw [hy₀, norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]
  have hBy : |⟪B y₀, e⟫| ≤ 256 * η / r ^ 2 * (r / 2) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he, mul_one]
    refine (B.le_opNorm y₀).trans ?_
    rw [hy0n]
    exact mul_le_mul_of_nonneg_right hBn (by positivity)
  have e1 : 256 * η / r ^ 2 * (r / 2) = 128 * η / r := by field_simp; ring
  rw [e1] at hBy
  have hg : 2 * t * |γ| ≤ 2 * η + 2 * t * |⟪B y₀, e⟫| := by
    have : 2 * t * γ = (γ * ⟪y₀ + t • e, e⟫ + ⟪B (y₀ + t • e), y₀ + t • e⟫ / 2) -
        (γ * ⟪y₀ - t • e, e⟫ + ⟪B (y₀ - t • e), y₀ - t • e⟫ / 2) - 2 * t * ⟪B y₀, e⟫ := by
      rw [hd]; ring
    have h3 : |2 * t * γ| ≤ η + η + |2 * t * ⟪B y₀, e⟫| := by
      rw [this]
      have b1 := abs_sub ((γ * ⟪y₀ + t • e, e⟫ + ⟪B (y₀ + t • e), y₀ + t • e⟫ / 2) -
        (γ * ⟪y₀ - t • e, e⟫ + ⟪B (y₀ - t • e), y₀ - t • e⟫ / 2)) (2 * t * ⟪B y₀, e⟫)
      have b2 := abs_sub (γ * ⟪y₀ + t • e, e⟫ + ⟪B (y₀ + t • e), y₀ + t • e⟫ / 2)
        (γ * ⟪y₀ - t • e, e⟫ + ⟪B (y₀ - t • e), y₀ - t • e⟫ / 2)
      linarith
    have h4 : |2 * t * γ| = 2 * t * |γ| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * t)]
    have h5 : |2 * t * ⟪B y₀, e⟫| = 2 * t * |⟪B y₀, e⟫| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * t)]
    rw [h4, h5] at h3
    linarith
  have hg2 : |γ| ≤ η / t + |⟪B y₀, e⟫| := by
    rw [div_add' _ _ _ ht0.ne', le_div_iff₀ ht0]
    nlinarith
  have e2 : η / t = 8 * η / r := by rw [ht]; field_simp
  rw [e2] at hg2
  have e3 : 8 * η / r + 128 * η / r = 136 * η / r := by ring
  linarith

/-- The scale of a point: `|x| < r₀^j ≤ |x|/r₀²`. -/
theorem exists_scale {r₀ t : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1) (ht : 0 < t) (ht1 : t < 1) :
    ∃ j : ℕ, t < r₀ ^ j ∧ r₀ ^ j * r₀ ^ 2 ≤ t := by
  obtain ⟨n, h1, h2⟩ := exists_nat_pow_near_of_lt_one ht ht1.le hr₀ hr₀1
  rcases n with _ | k
  · refine ⟨0, by simpa using ht1, ?_⟩
    simp only [pow_zero, one_mul, zero_add, pow_one] at h1 ⊢
    nlinarith
  · refine ⟨k, lt_of_le_of_lt h2 (pow_lt_pow_right_of_lt_one₀ hr₀ hr₀1 (by omega)), ?_⟩
    rw [← pow_add]
    exact h1.le

/-! ### The limit polynomial -/

theorem pow_rpow_comm' {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (j : ℕ) (α : ℝ) :
    (r₀ ^ j) ^ α = (r₀ ^ α) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hr₀, ← Real.rpow_mul hr₀,
    mul_comm]

theorem pow_rpow_two_add {r₀ : ℝ} (hr₀ : 0 < r₀) (j : ℕ) (α : ℝ) :
    (r₀ ^ j) ^ (2 + α) = (r₀ ^ j) ^ 2 * (r₀ ^ α) ^ j := by
  rw [Real.rpow_add (pow_pos hr₀ j), Real.rpow_two, pow_rpow_comm' hr₀.le]

/-- **Campanato's argument** ([S] p. 33, (7.12)): approximations at all scales `r₀^j` by
`γ_j x_n + ⟪A_j x, x⟫/2` with error `δ (r₀^j)^{2+α}` converge geometrically, and the limit
approximates `W` with error `K δ |x|^{2+α}` in `D ∩ B₁`; `K` depends only on `r₀`, `α`. -/
theorem campanato_limit {r₀ α : ℝ} (hr₀ : 0 < r₀) (hr₀1 : r₀ < 1) (hα : 0 < α) :
    ∃ K > 0, ∀ (e : F) (D : Set F) (W : F → ℝ) (δ B₀ θ : ℝ) (γ : ℕ → ℝ) (A : ℕ → F →L[ℝ] F),
      ‖e‖ = 1 → IsOpen D → Convex ℝ D → (0 : F) ∈ closure D → (∀ x ∈ D, 0 < ⟪x, e⟫) →
      0 < θ → θ ≤ 1 / 4 → (∀ x ∈ frontier D, ‖x‖ < 1 → ⟪x, e⟫ ≤ θ * ‖x‖ ^ 2) → 0 ≤ δ →
      (∀ j v w, ⟪A j v, w⟫ = ⟪v, A j w⟫) →
      (∀ j, ∀ x ∈ D, ‖x‖ < r₀ ^ j →
        |W x - γ j * ⟪x, e⟫ - ⟪A j x, x⟫ / 2| ≤ δ * (r₀ ^ j) ^ (2 + α)) →
      (∀ x ∈ D, ‖x‖ < 1 → |W x| ≤ B₀) →
      ∃ γ' : ℝ, ∃ A' : F →L[ℝ] F, (∀ v w, ⟪A' v, w⟫ = ⟪v, A' w⟫) ∧
        Tendsto A atTop (𝓝 A') ∧ ‖A'‖ ≤ K * (B₀ + δ) ∧ |γ'| ≤ K * (B₀ + δ) ∧
        ∀ x ∈ D, ‖x‖ < 1 → |W x - γ' * ⟪x, e⟫ - ⟪A' x, x⟫ / 2| ≤ K * δ * ‖x‖ ^ (2 + α) := by
  set q := r₀ ^ α with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos hr₀ α
  have hq1 : q < 1 := Real.rpow_lt_one hr₀.le hr₀1 hα
  set q' := r₀ * q with hq'
  have hq'0 : 0 < q' := mul_pos hr₀ hq0
  have hq'1 : q' < 1 := by
    have : r₀ * q < 1 * 1 := mul_lt_mul'' hr₀1 hq1 hr₀.le hq0.le
    linarith
  set K₁ := 512 / (r₀ ^ 2 * (1 - q)) with hK₁
  set K₂ := 272 / (r₀ * (1 - q')) with hK₂
  have hK₁0 : 0 < K₁ := by have : 0 < 1 - q := by linarith
                           positivity
  have hK₂0 : 0 < K₂ := by have : 0 < 1 - q' := by linarith
                           positivity
  set s := ((r₀ ^ 2) ^ (2 + α))⁻¹ with hs
  have hs1 : 1 ≤ s := by
    have h1 : (r₀ ^ 2) ^ (2 + α) ≤ 1 :=
      Real.rpow_le_one (by positivity) (pow_le_one₀ hr₀.le hr₀1.le) (by linarith)
    have h2 : 0 < (r₀ ^ 2) ^ (2 + α) := Real.rpow_pos_of_pos (by positivity) _
    rw [hs]; exact one_le_inv_iff₀.2 ⟨h2, h1⟩
  refine ⟨(256 + K₁ + K₂ + 1) * s, by positivity, ?_⟩
  intro e D W δ B₀ θ γ A he hD hcv h0 hpos hθ0 hθ hfr hδ hsym happ hW
  set K := (256 + K₁ + K₂ + 1) * s with hK
  have hρ : ∀ j : ℕ, 0 < r₀ ^ j := fun j => pow_pos hr₀ j
  have hρ1 : ∀ j : ℕ, r₀ ^ j ≤ 1 := fun j => pow_le_one₀ hr₀.le hr₀1.le
  have hball : ∀ j : ℕ, ball ((r₀ ^ j / 2) • e) (r₀ ^ j / 4) ⊆ D := fun j =>
    ball_subset_dom he hD hcv h0 hpos hθ0 hθ hfr (hρ j) (hρ1 j)
  have hnb : ∀ (r : ℝ), 0 < r → ∀ y ∈ ball ((r / 2) • e) (r / 4), ‖y‖ < r := by
    intro r hr y hy
    rw [mem_ball, dist_eq_norm] at hy
    have := norm_le_norm_add_norm_sub' y ((r / 2) • e)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he] at this
    linarith
  have hsub : ∀ (B B' : F →L[ℝ] F) (c c' : ℝ) (y : F), (c' * ⟪y, e⟫ + ⟪B' y, y⟫ / 2) -
      (c * ⟪y, e⟫ + ⟪B y, y⟫ / 2) = (c' - c) * ⟪y, e⟫ + ⟪(B' - B) y, y⟫ / 2 := by
    intro B B' c c' y
    rw [sub_apply, inner_sub_left]; ring
  have hsymd : ∀ j, ∀ v w, ⟪(A (j + 1) - A j) v, w⟫ = ⟪v, (A (j + 1) - A j) w⟫ := by
    intro j v w
    simp only [sub_apply, inner_sub_left, inner_sub_right, hsym]
  -- increments
  have hinc : ∀ j : ℕ, ‖A (j + 1) - A j‖ ≤ 512 * δ / r₀ ^ 2 * q ^ j ∧
      |γ (j + 1) - γ j| ≤ 272 * δ / r₀ * q' ^ j := by
    intro j
    have hb := coeff_bound he (hsymd j) (γ := γ (j + 1) - γ j)
      (η := 2 * δ * (r₀ ^ j) ^ (2 + α)) (hρ (j + 1)) (fun y hy => by
        have hyD := hball (j + 1) hy
        have hyn := hnb _ (hρ (j + 1)) y hy
        have hyj : ‖y‖ < r₀ ^ j :=
          hyn.trans_le (pow_le_pow_of_le_one hr₀.le hr₀1.le (Nat.le_succ j))
        have a1 := happ (j + 1) y hyD hyn
        have a2 := happ j y hyD hyj
        have hmono : (r₀ ^ (j + 1)) ^ (2 + α) ≤ (r₀ ^ j) ^ (2 + α) :=
          Real.rpow_le_rpow (hρ _).le (pow_le_pow_of_le_one hr₀.le hr₀1.le (Nat.le_succ j))
            (by linarith)
        rw [← hsub]
        have e1 : (γ (j + 1) * ⟪y, e⟫ + ⟪A (j + 1) y, y⟫ / 2) - (γ j * ⟪y, e⟫ + ⟪A j y, y⟫ / 2) =
            (W y - γ j * ⟪y, e⟫ - ⟪A j y, y⟫ / 2) -
              (W y - γ (j + 1) * ⟪y, e⟫ - ⟪A (j + 1) y, y⟫ / 2) := by ring
        rw [e1]
        refine (abs_sub _ _).trans ?_
        have : δ * (r₀ ^ (j + 1)) ^ (2 + α) ≤ δ * (r₀ ^ j) ^ (2 + α) :=
          mul_le_mul_of_nonneg_left hmono hδ
        linarith)
    have hsplit := pow_rpow_two_add hr₀ j α
    have hρj := hρ j
    rw [← hq] at hsplit
    have hps : r₀ ^ (j + 1) = r₀ ^ j * r₀ := pow_succ r₀ j
    have e2 : 256 * (2 * δ * (r₀ ^ j) ^ (2 + α)) / (r₀ ^ (j + 1)) ^ 2 =
        512 * δ / r₀ ^ 2 * q ^ j := by
      rw [hsplit, hps, mul_pow]; field_simp; ring
    have e3 : 136 * (2 * δ * (r₀ ^ j) ^ (2 + α)) / r₀ ^ (j + 1) = 272 * δ / r₀ * q' ^ j := by
      rw [hsplit, hps, hq', mul_pow]; field_simp; ring
    rw [e2] at hb
    rw [e3] at hb
    exact hb
  -- the limits
  have huA : ∀ j, dist (A j) (A (j + 1)) ≤ 512 * δ / r₀ ^ 2 * q ^ j := fun j => by
    rw [dist_eq_norm, norm_sub_rev]; exact (hinc j).1
  have huγ : ∀ j, dist (γ j) (γ (j + 1)) ≤ 272 * δ / r₀ * q' ^ j := fun j => by
    rw [Real.dist_eq, abs_sub_comm]; exact (hinc j).2
  obtain ⟨A', hA'⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric q (512 * δ / r₀ ^ 2) hq1 huA)
  obtain ⟨γ', hγ'⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric q' (272 * δ / r₀) hq'1 huγ)
  have htA : ∀ j, ‖A j - A'‖ ≤ K₁ * δ * q ^ j := fun j => by
    have := dist_le_of_le_geometric_of_tendsto q (512 * δ / r₀ ^ 2) hq1 huA hA' j
    rw [dist_eq_norm] at this
    refine this.trans (le_of_eq ?_)
    rw [hK₁]; field_simp
  have htγ : ∀ j, |γ j - γ'| ≤ K₂ * δ * q' ^ j := fun j => by
    have := dist_le_of_le_geometric_of_tendsto q' (272 * δ / r₀) hq'1 huγ hγ' j
    rw [Real.dist_eq] at this
    refine this.trans (le_of_eq ?_)
    rw [hK₂]; field_simp
  -- symmetry of the limit
  have hsymA : ∀ v w, ⟪A' v, w⟫ = ⟪v, A' w⟫ := by
    intro v w
    have h1 : Tendsto (fun j => A j v) atTop (𝓝 (A' v)) :=
      ((ContinuousLinearMap.apply ℝ F v).continuous.tendsto A').comp hA'
    have h2 : Tendsto (fun j => A j w) atTop (𝓝 (A' w)) :=
      ((ContinuousLinearMap.apply ℝ F w).continuous.tendsto A').comp hA'
    have l1 : Tendsto (fun j => ⟪A j v, w⟫) atTop (𝓝 ⟪A' v, w⟫) := h1.inner tendsto_const_nhds
    have l2 : Tendsto (fun j => ⟪v, A j w⟫) atTop (𝓝 ⟪v, A' w⟫) := tendsto_const_nhds.inner h2
    have l3 : (fun j => ⟪A j v, w⟫) = fun j => ⟪v, A j w⟫ := funext fun j => hsym j v w
    rw [l3] at l1
    exact tendsto_nhds_unique l1 l2
  -- the bound at scale `1`
  have hb0 := coeff_bound he (hsym 0) (γ := γ 0) (η := B₀ + δ) one_pos (fun y hy => by
    have hyD := hball 0 (by rw [pow_zero]; exact hy)
    have hyn := hnb 1 one_pos y hy
    have a1 := happ 0 y hyD (by simpa using hyn)
    have a2 := hW y hyD hyn
    simp only [pow_zero, Real.one_rpow, mul_one] at a1
    have e1 : γ 0 * ⟪y, e⟫ + ⟪A 0 y, y⟫ / 2 = W y - (W y - γ 0 * ⟪y, e⟫ - ⟪A 0 y, y⟫ / 2) := by
      ring
    rw [e1]
    refine (abs_sub _ _).trans ?_
    linarith)
  have hB0 : 0 ≤ B₀ := by
    have hc : ((1 : ℝ) / 2) • e ∈ ball (((1 : ℝ) / 2) • e) (1 / 4) := mem_ball_self (by norm_num)
    have hyD := hball 0 (by rw [pow_zero]; exact hc)
    have := hW _ hyD (hnb 1 one_pos _ hc)
    linarith [abs_nonneg (W (((1 : ℝ) / 2) • e))]
  have hBδ : 0 ≤ B₀ + δ := by linarith
  simp only [one_pow, div_one] at hb0
  refine ⟨γ', A', hsymA, hA', ?_, ?_, ?_⟩
  · have h1 := htA 0
    simp only [pow_zero, mul_one] at h1
    have h2 : ‖A'‖ ≤ ‖A 0‖ + ‖A 0 - A'‖ := by
      have := norm_sub_le (A 0) (A 0 - A')
      rwa [sub_sub_cancel] at this
    have h3 : K₁ * δ ≤ K₁ * (B₀ + δ) := by nlinarith
    have h4 : (256 + K₁) * (B₀ + δ) ≤ K * (B₀ + δ) := by
      refine mul_le_mul_of_nonneg_right ?_ hBδ
      rw [hK]; nlinarith
    nlinarith
  · have h1 := htγ 0
    simp only [pow_zero, mul_one] at h1
    have h2 : |γ'| ≤ |γ 0| + |γ 0 - γ'| := by
      have := abs_sub (γ 0) (γ 0 - γ')
      rwa [sub_sub_cancel] at this
    have h3 : K₂ * δ ≤ K₂ * (B₀ + δ) := by nlinarith
    have h4 : (136 + K₂) * (B₀ + δ) ≤ K * (B₀ + δ) := by
      refine mul_le_mul_of_nonneg_right ?_ hBδ
      rw [hK]; nlinarith
    nlinarith
  -- the pointwise bound
  intro x hx hx1
  have hx0 : 0 < ‖x‖ := by
    have := hpos x hx
    have h2 : ⟪x, e⟫ ≤ ‖x‖ := by
      have := real_inner_le_norm x e
      rwa [he, mul_one] at this
    linarith
  obtain ⟨j, hj1, hj2⟩ := exists_scale hr₀ hr₀1 hx0 hx1
  have a1 := happ j x hx hj1
  have hsplit := pow_rpow_two_add hr₀ j α
  have hxn : |⟪x, e⟫| ≤ ‖x‖ := by
    have := abs_real_inner_le_norm x e
    rwa [he, mul_one] at this
  have hAx : |⟪(A j - A') x, x⟫| ≤ ‖A j - A'‖ * ‖x‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := (A j - A').le_opNorm x
    calc ‖(A j - A') x‖ * ‖x‖ ≤ ‖A j - A'‖ * ‖x‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = ‖A j - A'‖ * ‖x‖ ^ 2 := by ring
  have e1 : W x - γ' * ⟪x, e⟫ - ⟪A' x, x⟫ / 2 = (W x - γ j * ⟪x, e⟫ - ⟪A j x, x⟫ / 2) +
      (γ j - γ') * ⟪x, e⟫ + ⟪(A j - A') x, x⟫ / 2 := by
    rw [sub_apply, inner_sub_left]; ring
  have hx2 : ‖x‖ ^ 2 ≤ (r₀ ^ j) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hj1.le 2
  have hqj : 0 ≤ q ^ j := pow_nonneg hq0.le j
  -- each term is `≲ δ (r₀^j)^{2+α}`
  have t2 : |(γ j - γ') * ⟪x, e⟫| ≤ K₂ * δ * ((r₀ ^ j) ^ 2 * q ^ j) := by
    rw [abs_mul]
    have hq'j : q' ^ j = r₀ ^ j * q ^ j := by rw [hq', mul_pow]
    calc |γ j - γ'| * |⟪x, e⟫| ≤ K₂ * δ * q' ^ j * ‖x‖ :=
          mul_le_mul (htγ j) hxn (abs_nonneg _) (by positivity)
      _ ≤ K₂ * δ * q' ^ j * r₀ ^ j := by
          refine mul_le_mul_of_nonneg_left hj1.le (by positivity)
      _ = K₂ * δ * ((r₀ ^ j) ^ 2 * q ^ j) := by rw [hq'j]; ring
  have t3 : |⟪(A j - A') x, x⟫ / 2| ≤ K₁ * δ * ((r₀ ^ j) ^ 2 * q ^ j) := by
    rw [abs_div, abs_two]
    have := mul_le_mul (htA j) hx2 (sq_nonneg _) (by positivity)
    have h0 : 0 ≤ K₁ * δ * q ^ j * (r₀ ^ j) ^ 2 := by positivity
    calc |⟪(A j - A') x, x⟫| / 2 ≤ K₁ * δ * q ^ j * (r₀ ^ j) ^ 2 := by linarith
      _ = K₁ * δ * ((r₀ ^ j) ^ 2 * q ^ j) := by ring
  have hfin : (r₀ ^ j) ^ (2 + α) ≤ s * ‖x‖ ^ (2 + α) := by
    have h1 : r₀ ^ j ≤ ‖x‖ / r₀ ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact hj2
    have h2 := Real.rpow_le_rpow (hρ j).le h1 (by linarith : (0 : ℝ) ≤ 2 + α)
    rw [Real.div_rpow (norm_nonneg _) (by positivity)] at h2
    rw [hs]
    calc (r₀ ^ j) ^ (2 + α) ≤ ‖x‖ ^ (2 + α) / (r₀ ^ 2) ^ (2 + α) := h2
      _ = ((r₀ ^ 2) ^ (2 + α))⁻¹ * ‖x‖ ^ (2 + α) := by rw [div_eq_inv_mul]
  rw [e1]
  have hP : 0 ≤ (r₀ ^ j) ^ (2 + α) := (Real.rpow_pos_of_pos (hρ j) _).le
  have hP2 : 0 ≤ ‖x‖ ^ (2 + α) := Real.rpow_nonneg (norm_nonneg _) _
  rw [← hsplit] at t2 t3
  have hsum : |W x - γ j * ⟪x, e⟫ - ⟪A j x, x⟫ / 2 + (γ j - γ') * ⟪x, e⟫ +
      ⟪(A j - A') x, x⟫ / 2| ≤ (1 + K₂ + K₁) * δ * (r₀ ^ j) ^ (2 + α) := by
    have b1 := abs_add_le (W x - γ j * ⟪x, e⟫ - ⟪A j x, x⟫ / 2 + (γ j - γ') * ⟪x, e⟫)
      (⟪(A j - A') x, x⟫ / 2)
    have b2 := abs_add_le (W x - γ j * ⟪x, e⟫ - ⟪A j x, x⟫ / 2) ((γ j - γ') * ⟪x, e⟫)
    nlinarith
  refine hsum.trans ?_
  have hc : (1 + K₂ + K₁) * δ ≤ (256 + K₁ + K₂ + 1) * δ := by nlinarith
  calc (1 + K₂ + K₁) * δ * (r₀ ^ j) ^ (2 + α) ≤ (256 + K₁ + K₂ + 1) * δ * (s * ‖x‖ ^ (2 + α)) :=
        mul_le_mul hc hfin hP (by positivity)
    _ = K * δ * ‖x‖ ^ (2 + α) := by rw [hK]; ring

end MongeAmpere.BoundaryExpansion

end
