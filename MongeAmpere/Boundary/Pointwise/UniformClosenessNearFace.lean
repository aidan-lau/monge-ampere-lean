/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.RescaledLimit

/-!
# Savin's Lemma 7.5: closeness up to the face

Source: Savin, arXiv 1101.5436, proof of Lemma 7.5, p. 32: "`|u_∞ − l_∞ − P_∞| ≤ ¼ε₀μ₀²` in
`B⁺_{2μ₀}`, which together with `p_m → p_∞` implies that for all large `m`
`|u_m − l_∞ − P_∞| ≤ ½ε₀μ₀²` in `S₁(u_m) ∩ B⁺_{μ₀}`." Savin does not detail the passage to the
boundary. Here (`eventually_close`), for `T(x) = γ x_n + ⟪A x, x⟫/2` with
`|v − T| ≤ C|x|³` in `Ω ∩ B_c` and `A = Q_∞` on the face:

* lower bound: Hausdorff convergence of the closed upper graphs and the Taylor bound, extended to
  the closed upper graph of `v` (`taylor_closure`);
* upper bound inside (`x_n > τ`): Hausdorff convergence and the convexity bound `w_le_of_ball`;
* upper bound near the face (`x_n ≤ τ`): the convexity bound `w_le_face` along the vertical
  segment through `x`, `w ≤ p_j(x') + σ_j + x_n/τ₀`, and `T(x) ≥ p_∞(x') − 3C x_n`.
-/

public section

open Set Metric Filter Topology EMetric
open scoped RealInnerProductSpace ENNReal

namespace MongeAmpere.BoundaryExpansion.Compactness

open MongeAmpere MongeAmpere.BoundaryPointwise MongeAmpere.BoundaryViscosity

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-- The Taylor bound from below extends to the closed upper graph. -/
theorem taylor_closure {Ω : Set F} {v T : F → ℝ} (hT : Continuous T) {C c : ℝ}
    (h : ∀ x ∈ Ω, ‖x‖ < c → |v x - T x| ≤ C * ‖x‖ ^ 3) {y : F} {t : ℝ}
    (hy : (y, t) ∈ closure (upperGraph Ω v)) (hyc : ‖y‖ < c) : T y - C * ‖y‖ ^ 3 ≤ t := by
  obtain ⟨p, hp, hpt⟩ := mem_closure_iff_seq_limit.1 hy
  have h1 : Tendsto (fun i => (p i).1) atTop (𝓝 y) := (continuous_fst.tendsto _).comp hpt
  have h2 : Tendsto (fun i => (p i).2) atTop (𝓝 t) := (continuous_snd.tendsto _).comp hpt
  have hc : Continuous fun z : F => T z - C * ‖z‖ ^ 3 := by fun_prop
  refine le_of_tendsto_of_tendsto ((hc.tendsto y).comp h1) h2 ?_
  have hev : ∀ᶠ i in atTop, ‖(p i).1‖ < c :=
    ((continuous_norm.tendsto y).comp h1).eventually (gt_mem_nhds hyc)
  filter_upwards [hev] with i hi
  have hpi := hp i
  have h3 := h _ hpi.1 hi
  rw [abs_le] at h3
  simp only [Function.comp]
  linarith [hpi.2]

/-- Points of graphs that converge in the Hausdorff distance are close. -/
theorem eventually_near_graph {S : ℕ → Set F} {u : ℕ → F → ℝ} {Ω : Set F} {v : F → ℝ}
    (hG : GraphTendsto S u Ω v) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j in atTop,
      (∀ p ∈ closure (upperGraph (S j) (u j)), ∃ q ∈ closure (upperGraph Ω v),
        ‖p.1 - q.1‖ < d ∧ |p.2 - q.2| < d) ∧
      (∀ q ∈ closure (upperGraph Ω v), ∃ p ∈ closure (upperGraph (S j) (u j)),
        ‖p.1 - q.1‖ < d ∧ |p.2 - q.2| < d) := by
  have hlt : ∀ᶠ j in atTop, hausdorffEDist (closure (upperGraph (S j) (u j)))
      (closure (upperGraph Ω v)) < ENNReal.ofReal d :=
    hG.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hd))
  have conv : ∀ p q : F × ℝ, edist p q < ENNReal.ofReal d → ‖p.1 - q.1‖ < d ∧ |p.2 - q.2| < d := by
    intro p q hpq
    rw [edist_lt_ofReal, Prod.dist_eq, max_lt_iff] at hpq
    rw [← dist_eq_norm, ← Real.dist_eq]
    exact hpq
  filter_upwards [hlt] with j hj
  refine ⟨fun p hp => ?_, fun q hq => ?_⟩
  · obtain ⟨q, hq, hpq⟩ := exists_edist_lt_of_hausdorffEDist_lt hp hj
    exact ⟨q, hq, conv p q hpq⟩
  · rw [hausdorffEDist_comm] at hj
    obtain ⟨p, hp, hqp⟩ := exists_edist_lt_of_hausdorffEDist_lt hq hj
    refine ⟨p, hp, ?_⟩
    rw [edist_comm] at hqp
    exact conv p q hqp

/-- `|T x − T y| ≤ 2C|x − y|` on the unit ball, `T(x) = γ x_n + ⟪Ax, x⟫/2`. -/
theorem abs_T_sub_le {e : F} (he : ‖e‖ = 1) {A : F →L[ℝ] F} {γ C : ℝ} (hγ : |γ| ≤ C)
    (hA : ‖A‖ ≤ C) {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    |(γ * ⟪x, e⟫ + ⟪A x, x⟫ / 2) - (γ * ⟪y, e⟫ + ⟪A y, y⟫ / 2)| ≤ 2 * C * ‖x - y‖ := by
  have hC : 0 ≤ C := (abs_nonneg _).trans hγ
  have h1 : |γ * ⟪x, e⟫ - γ * ⟪y, e⟫| ≤ C * ‖x - y‖ := by
    rw [← mul_sub, ← inner_sub_left, abs_mul]
    exact mul_le_mul hγ (abs_inner_le he _) (abs_nonneg _) hC
  have h2 : ⟪A x, x⟫ - ⟪A y, y⟫ = ⟪A (x - y), x⟫ + ⟪A y, x - y⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring
  have h3 : |⟪A (x - y), x⟫| ≤ C * ‖x - y‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖A (x - y)‖ * ‖x‖ ≤ (‖A‖ * ‖x - y‖) * 1 :=
          mul_le_mul (A.le_opNorm _) hx (norm_nonneg _) (by positivity)
      _ ≤ C * ‖x - y‖ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  have h4 : |⟪A y, x - y⟫| ≤ C * ‖x - y‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖A y‖ * ‖x - y‖ ≤ (‖A‖ * 1) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_right ((A.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hy (norm_nonneg _))) (norm_nonneg _)
      _ ≤ C * ‖x - y‖ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  rw [abs_le] at h1 h3 h4 ⊢
  constructor <;> nlinarith

/-- `⟪A x, x⟫ ≥ ⟪Q x', x'⟫ − 3C x_n` for `|x| ≤ 1`, `x_n ≥ 0`, when `A = Q` on the face. -/
theorem inner_A_ge {e : F} (he : ‖e‖ = 1) {A Q : F →L[ℝ] F} {C : ℝ}
    (hAs : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫) (hA : ‖A‖ ≤ C)
    (hAQ : ∀ x, ⟪x, e⟫ = 0 → ⟪A x, x⟫ = ⟪Q x, x⟫) {x : F} (hx : ‖x‖ ≤ 1)
    (hxn : 0 ≤ ⟪x, e⟫) :
    ⟪Q (tanPart e x), tanPart e x⟫ - 3 * C * ⟪x, e⟫ ≤ ⟪A x, x⟫ := by
  set x' := tanPart e x with hx'
  set t := ⟪x, e⟫ with ht
  have hdec : x = x' + t • e := by rw [hx', tanPart]; abel
  have hC : 0 ≤ C := (norm_nonneg _).trans hA
  have hx'n : ‖x'‖ ≤ 1 := (norm_tanPart_le he x).trans hx
  have ht1 : t ≤ 1 := (le_abs_self _).trans ((abs_inner_le he x).trans hx)
  have hexp : ⟪A x, x⟫ = ⟪A x', x'⟫ + 2 * t * ⟪A x', e⟫ + t ^ 2 * ⟪A e, e⟫ := by
    conv_lhs => rw [hdec]
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left]
    have h1 : ⟪A e, x'⟫ = ⟪A x', e⟫ := by rw [hAs, real_inner_comm]
    have h2 : ⟪e, A x'⟫ = ⟪A x', e⟫ := real_inner_comm _ _
    simp only [h1, h2]
    ring
  have h1 : |⟪A x', e⟫| ≤ C := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he, mul_one]
    exact (A.le_opNorm _).trans (by nlinarith [norm_nonneg A])
  have h2 : |⟪A e, e⟫| ≤ C := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [he, mul_one]
    exact (A.le_opNorm _).trans (by rw [he, mul_one]; exact hA)
  have hQ := hAQ x' (inner_tanPart he x)
  rw [abs_le] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left h1.1 hxn
  have h4 := mul_le_mul_of_nonneg_left h2.1 (sq_nonneg t)
  have h5 : t ^ 2 * C ≤ t * C := mul_le_mul_of_nonneg_right (by nlinarith) hC
  rw [hexp, hQ]
  nlinarith

variable {k α lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin (m + 1))} {σs f₀s : ℕ → ℝ}
  {Ds : ℕ → Set (EuclideanSpace ℝ (Fin (m + 1)))}
  {ws gs : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {Bqs Bps : ℕ → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}

/-- **Closeness up to the face** ([S] p. 32). -/
theorem RescaledSeq.eventually_close (H : RescaledSeq k α lam Lam e σs f₀s Ds ws gs Bqs Bps)
    {Ω : Set F} {v : F → ℝ} (hin : ∀ x : F, ‖x‖ < kap k → 0 < ⟪x, e⟫ → x ∈ Ω)
    (hG : GraphTendsto (fun j => secD (Ds j) (ws j)) ws Ω v) {Q A : F →L[ℝ] F}
    (hQ : Tendsto (fun j => qOp e (Bps j)) atTop (𝓝 Q)) (hAs : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    (hAQ : ∀ x, ⟪x, e⟫ = 0 → ⟪A x, x⟫ = ⟪Q x, x⟫) {γ C c : ℝ} (hC : 0 < C) (hγ : |γ| ≤ C)
    (hA : ‖A‖ ≤ C) (hT : ∀ x ∈ Ω, ‖x‖ < c → |v x - γ * ⟪x, e⟫ - ⟪A x, x⟫ / 2| ≤ C * ‖x‖ ^ 3)
    {ϱ β : ℝ} (hϱ : 0 < ϱ) (hϱc : 2 * ϱ ≤ c) (hϱk : ϱ ≤ kap k / 2) (hβ : 0 < β) :
    ∀ᶠ j in atTop, ∀ x ∈ Ds j, ‖x‖ < ϱ →
      |ws j x - γ * ⟪x, e⟫ - ⟪A x, x⟫ / 2| ≤ 8 * C * ϱ ^ 3 + β := by
  have he := (H.resc 0).norm_e
  have hk := (H.resc 0).k_pos
  have hκ := kap_pos hk
  have hκr := kap_le_rad hk
  have hκk := kap_le k
  have hTc : Continuous fun x : F => γ * ⟪x, e⟫ + ⟪A x, x⟫ / 2 :=
    (continuous_const.mul (continuous_id.inner continuous_const)).add
      ((A.continuous.inner continuous_id).div_const 2)
  have hT' : ∀ x ∈ Ω, ‖x‖ < c → |v x - (γ * ⟪x, e⟫ + ⟪A x, x⟫ / 2)| ≤ C * ‖x‖ ^ 3 :=
    fun x hx hxc => by rw [← sub_sub]; exact hT x hx hxc
  -- the constants
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℝ, τ₀ = kap k / 4 := ⟨_, rfl⟩
  have hτ₀0 : 0 < τ₀ := by rw [hτ₀]; positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / τ₀ + 3 * C := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min (kap k / 2) (β / (4 * K)) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; exact lt_min (by positivity) (by positivity)
  have hτκ : τ ≤ kap k / 2 := by rw [hτ]; exact min_le_left _ _
  have hτK : τ * K ≤ β / 4 := by
    have := min_le_right (kap k / 2) (β / (4 * K))
    rw [← hτ, le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min (ϱ / 2) (β / (4 * (2 * C + 2 + 2 / τ))) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; exact lt_min (by positivity) (by positivity)
  have hdϱ : d < ϱ := by rw [hd]; exact (min_le_left _ _).trans_lt (by linarith)
  have hdK : d * (2 * C + 2 + 2 / τ) ≤ β / 4 := by
    have := min_le_right (ϱ / 2) (β / (4 * (2 * C + 2 + 2 / τ)))
    rw [← hd, le_div_iff₀ (by positivity)] at this; linarith
  have hd2 : 0 ≤ d * (2 / τ) := by positivity
  -- eventual smallness
  have hσev : ∀ᶠ j in atTop, 4 * σs j * rad k ^ 2 < τ / 2 ∧ σs j ≤ β / 4 := by
    have h1 : Tendsto (fun j => 4 * σs j * rad k ^ 2) atTop (𝓝 (4 * 0 * rad k ^ 2)) :=
      (H.σ_lim.const_mul 4).mul_const _
    rw [mul_zero, zero_mul] at h1
    exact (h1.eventually (gt_mem_nhds (by positivity))).and
      (H.σ_lim.eventually (ge_mem_nhds (by positivity)))
  have hQev : ∀ᶠ j in atTop, ‖qOp e (Bps j) - Q‖ ≤ β / 4 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hQ).eventually (ge_mem_nhds (by positivity))
  filter_upwards [eventually_near_graph hG hd0, hσev, hQev] with j hnear hσj hQj
  intro x hxD hxϱ
  have R := H.resc j
  have hxn0 : 0 < ⟪x, e⟫ := R.inner_pos x hxD
  have hx1 : ‖x‖ ≤ 1 := by linarith [kap_le_one hk]
  have hxS : x ∈ secD (Ds j) (ws j) := ⟨hxD, R.sec_inner x (subset_closure hxD) (by linarith)⟩
  have hxΩ : x ∈ Ω := hin x (by linarith) hxn0
  have h3x : C * ‖x‖ ^ 3 ≤ C * ϱ ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxϱ.le 3) hC.le
  -- lower bound
  have hlow : γ * ⟪x, e⟫ + ⟪A x, x⟫ / 2 - 8 * C * ϱ ^ 3 - (2 * C + 1) * d ≤ ws j x := by
    obtain ⟨q, hq, hq1, hq2⟩ := hnear.1 (x, ws j x) (subset_closure ⟨hxS, le_rfl⟩)
    have hqn : ‖q.1‖ < 2 * ϱ := by
      have := norm_sub_norm_le q.1 x
      rw [norm_sub_rev] at hq1; linarith
    have h1 := taylor_closure hTc hT' (y := q.1) (t := q.2) hq (by linarith)
    have h2 := abs_T_sub_le he hγ hA hx1 (y := q.1) (by linarith [kap_le_one hk])
    have h3 : C * ‖q.1‖ ^ 3 ≤ C * (8 * ϱ ^ 3) := by
      rw [show 8 * ϱ ^ 3 = (2 * ϱ) ^ 3 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hqn.le 3) hC.le
    have h4 : 2 * C * ‖x - q.1‖ ≤ 2 * C * d :=
      mul_le_mul_of_nonneg_left (le_of_lt hq1) (by positivity)
    rw [abs_le] at h2
    simp only at hq2 h1
    rw [abs_lt] at hq2
    linarith
  -- upper bound
  have hup : ws j x ≤ γ * ⟪x, e⟫ + ⟪A x, x⟫ / 2 + C * ϱ ^ 3 + β / 2 + β / 4 := by
    by_cases hxτ : ⟪x, e⟫ ≤ τ
    · -- near the face
      have hw := w_le_face R H.α_nonneg (H.zero_mem j) (H.σ_pos j) (H.σ_small8 j) hxD
        (τ := τ₀) (by rw [hτ₀]; exact H.σ_small j) (by linarith) (by linarith)
      have hrp : ‖x‖ ^ (2 + α) ≤ 1 := Real.rpow_le_one (norm_nonneg _) hx1 (by
        linarith [H.α_nonneg])
      have hBp : (Bps j) (tanPart e x) (tanPart e x) = quadP (qOp e (Bps j)) (tanPart e x) := by
        rw [quadP_qOp, tanPart_tanPart he]
      have hq1 : quadP (qOp e (Bps j)) (tanPart e x) - quadP Q (tanPart e x) ≤ β / 4 := by
        rw [← quadP_sub_op]
        refine (le_abs_self _).trans ((abs_quadP_le _ _).trans ?_)
        have h1 : ‖tanPart e x‖ ^ 2 ≤ 1 := by
          have := norm_tanPart_le he x
          exact pow_le_one₀ (norm_nonneg _) (this.trans hx1)
        have h2 : 0 ≤ ‖qOp e (Bps j) - Q‖ := norm_nonneg _
        have h3 : ‖qOp e (Bps j) - Q‖ * ‖tanPart e x‖ ^ 2 ≤ β / 4 :=
          (mul_le_of_le_one_right h2 h1).trans hQj
        linarith
      have hTge := inner_A_ge he hAs hA hAQ hx1 hxn0.le
      have hγx : -C * ⟪x, e⟫ ≤ γ * ⟪x, e⟫ :=
        mul_le_mul_of_nonneg_right ((neg_le_neg hγ).trans (neg_abs_le γ)) hxn0.le
      have hσ1 : σs j * ‖x‖ ^ (2 + α) ≤ β / 4 :=
        (mul_le_of_le_one_right (H.σ_pos j).le hrp).trans hσj.2
      have hKx : ⟪x, e⟫ / τ₀ + 3 * C * ⟪x, e⟫ ≤ β / 4 := by
        calc ⟪x, e⟫ / τ₀ + 3 * C * ⟪x, e⟫ = ⟪x, e⟫ * K := by rw [hK]; ring
          _ ≤ τ * K := mul_le_mul_of_nonneg_right hxτ hK0.le
          _ ≤ β / 4 := hτK
      rw [hBp] at hw
      simp only [quadP_def] at hq1 hw
      have : 0 ≤ C * ϱ ^ 3 := by positivity
      have : 0 ≤ C * ⟪x, e⟫ := by positivity
      linarith
    · -- inside
      push Not at hxτ
      obtain ⟨p, hp, hp1, hp2⟩ := hnear.2 (x, v x) (subset_closure ⟨hxΩ, le_rfl⟩)
      have hpS : p.1 ∈ closure (secD (Ds j) (ws j)) :=
        fst_mem_closure_of_mem_closure_upperGraph hp
      have hpD : p.1 ∈ closure (Ds j) := closure_mono (secD_subset _ _) hpS
      have hwp : ws j p.1 ≤ p.2 :=
        le_of_mem_closure_upperGraph_of_continuousOn (continuousOn_closure_secD R) hp
      have hball : ∀ z, ‖z - x‖ ≤ τ / 2 → z ∈ closure (Ds j) ∧ ws j z ≤ 1 := by
        intro z hz
        have hzn : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := norm_le_insert' z x
        have hzD : z ∈ Ds j := by
          refine mem_of_inner_gt R H.α_nonneg (H.zero_mem j) (H.σ_pos j) (H.σ_small8 j)
            (by linarith) ?_
          have h1 := abs_inner_le he (z - x)
          rw [inner_sub_left, abs_le] at h1
          linarith [hσj.1]
        exact ⟨subset_closure hzD, (R.sec_inner z (subset_closure hzD) (by linarith)).le⟩
      have hw := w_le_of_ball R (by positivity : 0 < τ / 2) hball hpD
      have hv := hT' x hxΩ (by linarith)
      rw [abs_le] at hv
      simp only at hp2
      rw [abs_lt] at hp2
      have h4 : ‖x - p.1‖ / (τ / 2) ≤ d * (2 / τ) := by
        rw [div_div_eq_mul_div, mul_div_assoc]
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_right hp1.le (by positivity)
      have h5 : d + d * (2 / τ) ≤ β / 4 := by nlinarith
      linarith
  have hC3 : C * ϱ ^ 3 ≤ 8 * C * ϱ ^ 3 := by nlinarith [pow_pos hϱ 3]
  have hd' : (2 * C + 1) * d ≤ β / 4 := by nlinarith
  rw [abs_le]
  constructor <;> linarith

end MongeAmpere.BoundaryExpansion.Compactness

end
