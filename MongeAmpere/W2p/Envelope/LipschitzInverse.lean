/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Convex.ClosureConvexEnvelope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Lemma 5, Step 3: a Lipschitz inverse of the subdifferential

Step 3 of the proof of Lemma 5 (`w2p:lem5:step3`). For a compact convex `K` and `ψ` continuous on
`K` with `ψ - c|x|²` convex on `K` (`c > 0`), the maximizer `X(q)` of `q · x - ψ(x)` over `K` is
unique, `X` is `(2c)⁻¹`-Lipschitz and monotone, `X = ∇g` for the convex `C¹` function
`g(q) = max_K (q · x - ψ(x))`, the derivative `S(q) = DX(q)` is symmetric and positive semidefinite
wherever it exists, and `X(q) = x` whenever `x ∈ K` and `q` supports `ψ` at `x`.

The symmetry is obtained at every differentiability point of `X = ∇g` from Mathlib's
`second_derivative_symmetric` (this is the symmetric-derivative clause of (F4),
`ext:w2p:F:rademacher`; Rademacher's theorem itself is `LipschitzWith.ae_differentiableAt`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace NNReal

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The (chosen) maximizer `X(q)` of `y ↦ ⟪q, y⟫ - ψ(y)` over `K` (`w2p:lem5:step3`); `0` if
there is none. -/
noncomputable def maximizerOn (K : Set (E n)) (ψ : (E n) → ℝ) (q : E n) : E n :=
  open Classical in
  if h : ∃ x ∈ K, IsMaxOn (fun y => ⟪q, y⟫_ℝ - ψ y) K x then h.choose else 0

/-- The value `g(q) = max_{x ∈ K} (q · x - ψ(x))` (`w2p:lem5:step3`), at the chosen maximizer. -/
noncomputable def maxValueOn (K : Set (E n)) (ψ : (E n) → ℝ) (q : E n) : ℝ :=
  ⟪q, maximizerOn K ψ q⟫_ℝ - ψ (maximizerOn K ψ q)

section

variable {K : Set (E n)} {ψ : (E n) → ℝ}

theorem maximizerOn_spec (hK : IsCompact K) (hne : K.Nonempty) (hψ : ContinuousOn ψ K)
    (q : E n) :
    maximizerOn K ψ q ∈ K ∧ IsMaxOn (fun y => ⟪q, y⟫_ℝ - ψ y) K (maximizerOn K ψ q) := by
  have h : ∃ x ∈ K, IsMaxOn (fun y => ⟪q, y⟫_ℝ - ψ y) K x :=
    MongeAmpere.exists_isMaxOn_compactConjugate hK hne hψ q
  simp only [maximizerOn, dite_eq_left h]
  exact h.choose_spec

/-- Quadratic growth at a minimizer: if `G - c|·|²` is convex on the convex set `K` and `G` is
minimal on `K` at `x`, then `G(y) ≥ G(x) + c|y - x|²` on `K`. -/
theorem add_mul_norm_sq_le_of_isMinOn {G : (E n) → ℝ} {c : ℝ} (hc : 0 < c)
    (hG : ConvexOn ℝ K (fun y => G y - c * ‖y‖ ^ 2)) {x : E n} (hx : x ∈ K)
    (hmin : IsMinOn G K x) {y : E n} (hy : y ∈ K) :
    G x + c * ‖y - x‖ ^ 2 ≤ G y := by
  have hGxy : G x ≤ G y := hmin hy
  -- for `t ∈ (0, 1)`: `c (1 - t) |y - x|² ≤ G y - G x`
  have key : ∀ t : ℝ, 0 < t → t < 1 → c * (1 - t) * ‖y - x‖ ^ 2 ≤ G y - G x := by
    intro t ht0 ht1
    have hmem : (1 - t) • x + t • y ∈ K := hG.1 hx hy (by linarith) ht0.le (by ring)
    have hconv := hG.2 hx hy (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
    have hm := hmin hmem
    simp only [smul_eq_mul] at hconv
    have hid : ‖(1 - t) • x + t • y‖ ^ 2 =
        (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t * (1 - t) * ‖y - x‖ ^ 2 := by
      have h1 : (1 - t) • x + t • y = x + t • (y - x) := by
        simp only [smul_sub, sub_smul, one_smul]; abel
      rw [h1, @norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        inner_smul_right, @norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm x y]
      ring
    rw [hid] at hconv
    have : t * (c * (1 - t) * ‖y - x‖ ^ 2) ≤ t * (G y - G x) := by
      change G x ≤ G ((1 - t) • x + t • y) at hm
      nlinarith
    exact le_of_mul_le_mul_left this ht0
  by_contra hcon
  push Not at hcon
  set D := ‖y - x‖ ^ 2
  have hD : 0 < c * D := by nlinarith
  have hD0 : D ≠ 0 := by intro h; simp [h] at hD
  set δ := c * D - (G y - G x)
  have hδ : 0 < δ := by simp only [δ]; linarith
  set t := min (1 / 2) (δ / (2 * (c * D)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h := key t ht0 ht1
  have htle : t * (c * D) ≤ δ / 2 := by
    calc t * (c * D) ≤ δ / (2 * (c * D)) * (c * D) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le
      _ = δ / 2 := by field_simp
  have : c * (1 - t) * D = c * D - t * (c * D) := by ring
  linarith

variable {c : ℝ}

/-- `ψ(y) - q · y ≥ ψ(X(q)) - q · X(q) + c |y - X(q)|²` on `K` (`w2p:lem5:step3`). -/
theorem add_mul_norm_sq_le_maximizerOn (hK : IsCompact K) (hne : K.Nonempty)
    (hψ : ContinuousOn ψ K) (hc : 0 < c) (hconv : ConvexOn ℝ K (fun y => ψ y - c * ‖y‖ ^ 2))
    (q : E n) {y : E n} (hy : y ∈ K) :
    ψ (maximizerOn K ψ q) - ⟪q, maximizerOn K ψ q⟫_ℝ + c * ‖y - maximizerOn K ψ q‖ ^ 2 ≤
      ψ y - ⟪q, y⟫_ℝ := by
  obtain ⟨hX, hmax⟩ := maximizerOn_spec hK hne hψ q
  have hG : ConvexOn ℝ K (fun y => (ψ y - ⟪q, y⟫_ℝ) - c * ‖y‖ ^ 2) := by
    refine ⟨hconv.1, fun a ha b hb s t hs ht hst => ?_⟩
    have := hconv.2 ha hb hs ht hst
    simp only [smul_eq_mul, inner_add_right, inner_smul_right] at this ⊢
    nlinarith
  refine add_mul_norm_sq_le_of_isMinOn hc hG hX (fun z hz => ?_) hy
  have := hmax hz
  simp only [mem_ofPred_eq] at this ⊢
  linarith

/-- `(q₁ - q₂) · (X(q₁) - X(q₂)) ≥ 2c |X(q₁) - X(q₂)|²` (`w2p:lem5:step3`). -/
theorem two_mul_norm_sq_le_inner_maximizerOn (hK : IsCompact K) (hne : K.Nonempty)
    (hψ : ContinuousOn ψ K) (hc : 0 < c) (hconv : ConvexOn ℝ K (fun y => ψ y - c * ‖y‖ ^ 2))
    (q₁ q₂ : E n) :
    2 * c * ‖maximizerOn K ψ q₁ - maximizerOn K ψ q₂‖ ^ 2 ≤
      ⟪q₁ - q₂, maximizerOn K ψ q₁ - maximizerOn K ψ q₂⟫_ℝ := by
  have h1 := add_mul_norm_sq_le_maximizerOn hK hne hψ hc hconv q₁
    (maximizerOn_spec hK hne hψ q₂).1
  have h2 := add_mul_norm_sq_le_maximizerOn hK hne hψ hc hconv q₂
    (maximizerOn_spec hK hne hψ q₁).1
  rw [norm_sub_rev] at h1
  simp only [inner_sub_left, inner_sub_right] at h1 h2 ⊢
  linarith

/-- `X` is monotone (`w2p:lem5:step3`). -/
theorem inner_maximizerOn_sub_nonneg (hK : IsCompact K) (hne : K.Nonempty)
    (hψ : ContinuousOn ψ K) (hc : 0 < c) (hconv : ConvexOn ℝ K (fun y => ψ y - c * ‖y‖ ^ 2))
    (q₁ q₂ : E n) :
    0 ≤ ⟪maximizerOn K ψ q₁ - maximizerOn K ψ q₂, q₁ - q₂⟫_ℝ := by
  rw [real_inner_comm]
  exact (by positivity : (0 : ℝ) ≤ 2 * c * ‖maximizerOn K ψ q₁ - maximizerOn K ψ q₂‖ ^ 2).trans
    (two_mul_norm_sq_le_inner_maximizerOn hK hne hψ hc hconv q₁ q₂)

/-- `|X(q₁) - X(q₂)| ≤ (2c)⁻¹ |q₁ - q₂|` (`w2p:lem5:step3`). -/
theorem norm_maximizerOn_sub_le (hK : IsCompact K) (hne : K.Nonempty)
    (hψ : ContinuousOn ψ K) (hc : 0 < c) (hconv : ConvexOn ℝ K (fun y => ψ y - c * ‖y‖ ^ 2))
    (q₁ q₂ : E n) :
    ‖maximizerOn K ψ q₁ - maximizerOn K ψ q₂‖ ≤ (2 * c)⁻¹ * ‖q₁ - q₂‖ := by
  have h := two_mul_norm_sq_le_inner_maximizerOn hK hne hψ hc hconv q₁ q₂
  have hcs := real_inner_le_norm (q₁ - q₂) (maximizerOn K ψ q₁ - maximizerOn K ψ q₂)
  set a := ‖maximizerOn K ψ q₁ - maximizerOn K ψ q₂‖
  set b := ‖q₁ - q₂‖
  rw [le_inv_mul_iff₀ (by positivity)]
  rcases (norm_nonneg (maximizerOn K ψ q₁ - maximizerOn K ψ q₂)).lt_or_eq with ha | ha
  · nlinarith
  · have ha' : a = 0 := ha.symm
    rw [ha', mul_zero]; positivity

/-- `X` is `(2c)⁻¹`-Lipschitz (`w2p:lem5:step3`). -/
theorem lipschitzWith_maximizerOn (hK : IsCompact K) (hne : K.Nonempty)
    (hψ : ContinuousOn ψ K) (hc : 0 < c) (hconv : ConvexOn ℝ K (fun y => ψ y - c * ‖y‖ ^ 2)) :
    LipschitzWith (Real.toNNReal (2 * c)⁻¹) (maximizerOn K ψ) := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ => ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  exact norm_maximizerOn_sub_le hK hne hψ hc hconv q₁ q₂

/-- `X(q) = x` whenever `x ∈ K` maximizes `y ↦ q · y - ψ(y)` over `K` (`w2p:lem5:step3`). -/
theorem maximizerOn_eq_of_isMaxOn (hK : IsCompact K) (hne : K.Nonempty)
    (hψ : ContinuousOn ψ K) (hc : 0 < c) (hconv : ConvexOn ℝ K (fun y => ψ y - c * ‖y‖ ^ 2))
    {q x : E n} (hx : x ∈ K) (hmax : IsMaxOn (fun y => ⟪q, y⟫_ℝ - ψ y) K x) :
    maximizerOn K ψ q = x := by
  have h1 := add_mul_norm_sq_le_maximizerOn hK hne hψ hc hconv q hx
  have h2 := hmax (maximizerOn_spec hK hne hψ q).1
  simp only [mem_ofPred_eq] at h2
  have : c * ‖x - maximizerOn K ψ q‖ ^ 2 ≤ 0 := by linarith
  have h0 : ‖x - maximizerOn K ψ q‖ ^ 2 ≤ 0 := by
    by_contra h; push Not at h; nlinarith
  have : ‖x - maximizerOn K ψ q‖ = 0 := by nlinarith [norm_nonneg (x - maximizerOn K ψ q)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 this)).symm

/-- If `x ∈ K ⊆ Ω` and `q` supports `ψ` at `x` relative to `Ω`, then `X(q) = x`
(`w2p:lem5:step3`). -/
theorem maximizerOn_eq_of_isSupportingAt {Ω : Set (E n)} (hKΩ : K ⊆ Ω) (hK : IsCompact K)
    (hne : K.Nonempty) (hψ : ContinuousOn ψ K) (hc : 0 < c)
    (hconv : ConvexOn ℝ K (fun y => ψ y - c * ‖y‖ ^ 2)) {q x : E n} (hx : x ∈ K)
    (hq : IsSupportingAt Ω ψ x q) : maximizerOn K ψ q = x :=
  maximizerOn_eq_of_isMaxOn hK hne hψ hc hconv hx (MongeAmpere.isMaxOn_of_support hKΩ hq)

/-- `g` is differentiable with `∇g = X` (`w2p:lem5:step3`). -/
theorem hasFDerivAt_maxValueOn (hK : IsCompact K) (hne : K.Nonempty)
    (hψ : ContinuousOn ψ K) (hc : 0 < c) (hconv : ConvexOn ℝ K (fun y => ψ y - c * ‖y‖ ^ 2))
    (q : E n) :
    HasFDerivAt (maxValueOn K ψ)
      ((InnerProductSpace.toDual ℝ (E n)) (maximizerOn K ψ q)) q := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : E n => ‖h‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound (2 * c)⁻¹ (Eventually.of_forall fun h => ?_)
  set X := maximizerOn K ψ
  have hmax' := (maximizerOn_spec hK hne hψ (q + h)).2 (maximizerOn_spec hK hne hψ q).1
  have hmax := (maximizerOn_spec hK hne hψ q).2 (maximizerOn_spec hK hne hψ (q + h)).1
  simp only [mem_ofPred_eq] at hmax hmax'
  have hlip := norm_maximizerOn_sub_le hK hne hψ hc hconv (q + h) q
  rw [add_sub_cancel_left] at hlip
  have hcs := real_inner_le_norm h (X (q + h) - X q)
  simp only [maxValueOn, InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, norm_pow,
    abs_norm]
  have e : ⟪X q, h⟫_ℝ = ⟪h, maximizerOn K ψ q⟫_ℝ := real_inner_comm _ _
  rw [abs_le]
  constructor
  · have : 0 ≤ (2 * c)⁻¹ * ‖h‖ ^ 2 := by positivity
    simp only [inner_add_left] at hmax' ⊢
    linarith
  · simp only [inner_add_left, inner_sub_right] at hmax hcs ⊢
    have : ‖h‖ * ‖X (q + h) - X q‖ ≤ ‖h‖ * ((2 * c)⁻¹ * ‖h‖) :=
      mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
    nlinarith

/-- At every point where `X` is differentiable, `S = DX(q)` is symmetric (`w2p:lem5:step3`; the
symmetric-derivative clause of (F4) at `X = ∇g`). -/
theorem inner_fderiv_maximizerOn_symm (hK : IsCompact K) (hne : K.Nonempty)
    (hψ : ContinuousOn ψ K) (hc : 0 < c) (hconv : ConvexOn ℝ K (fun y => ψ y - c * ‖y‖ ^ 2))
    {q : E n} {S : (E n) →L[ℝ] E n} (hS : HasFDerivAt (maximizerOn K ψ) S q) (v w : E n) :
    ⟪S v, w⟫_ℝ = ⟪v, S w⟫_ℝ := by
  set T : (E n) →L[ℝ] StrongDual ℝ (E n) :=
    (InnerProductSpace.toDual ℝ (E n)).toContinuousLinearEquiv.toContinuousLinearMap
  have hf : ∀ y, HasFDerivAt (maxValueOn K ψ) (T (maximizerOn K ψ y)) y := fun y =>
    hasFDerivAt_maxValueOn hK hne hψ hc hconv y
  have hx : HasFDerivAt (fun y => T (maximizerOn K ψ y)) (T.comp S) q :=
    T.hasFDerivAt.comp q hS
  have := second_derivative_symmetric hf hx v w
  simp only [T, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, InnerProductSpace.toDual_apply_apply]
    at this
  rw [this, real_inner_comm]

/-- At every point where `X` is differentiable, `S = DX(q) ≥ 0` (`w2p:lem5:step3`, by
monotonicity). -/
theorem inner_fderiv_maximizerOn_self_nonneg (hK : IsCompact K) (hne : K.Nonempty)
    (hψ : ContinuousOn ψ K) (hc : 0 < c) (hconv : ConvexOn ℝ K (fun y => ψ y - c * ‖y‖ ^ 2))
    {q : E n} {S : (E n) →L[ℝ] E n} (hS : HasFDerivAt (maximizerOn K ψ) S q) (h : E n) :
    0 ≤ ⟪S h, h⟫_ℝ := by
  have hline : HasDerivAt (fun t : ℝ => q + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add q
  have hS' : HasFDerivAt (maximizerOn K ψ) S (q + (0 : ℝ) • h) := by simpa using hS
  have hd := hS'.comp_hasDerivAt (0 : ℝ) hline
  have hlim := hd.tendsto_slope_zero_right.inner (𝕜 := ℝ) (tendsto_const_nhds (x := h))
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply, zero_add, zero_smul, add_zero]
  rw [inner_smul_left, RCLike.conj_to_real]
  refine mul_nonneg (inv_nonneg.2 ht.le) ?_
  have := inner_maximizerOn_sub_nonneg hK hne hψ hc hconv (q + t • h) q
  rw [add_sub_cancel_left, inner_smul_right] at this
  exact nonneg_of_mul_nonneg_right (by linarith) ht

end

end MongeAmpere

end
