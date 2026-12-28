/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.RescaledSectionSequence

/-!
# Savin's Lemma 7.5: the compactness limit

Source: Savin, arXiv 1101.5436, proof of Lemma 7.5, p. 31: "we may assume after passing to a
subsequence that `p_m → p_∞`, `q_m → 0` ... and `u_m : S₁(u_m) → ℝ` converges (Definition 2.3)
to `u_∞ : Ω_∞ → ℝ`. Then, by Theorem 2.6, `u_∞` satisfies `B⁺_k ⊂ Ω_∞ ⊂ B⁺_{k⁻¹}`,
`det D²u_∞ = 1`, `u_∞ = p_∞(x')` on `{p_∞ < 1} ∩ {x_n = 0}`, `u_∞ = 1` on the rest of `∂Ω_∞`."

`exists_rescaledSeq_limit`: for a `RescaledSeq` sequence with `f₀_j → f_∞` and `p_j → p_∞` (as
operators `qOp e Bp_j → Q_∞`), a subsequence of the sections converges
(`exists_subseq_tendsto_of_detHessian_bounds`) to `v` on `Ω` with `B⁺_κ ⊆ Ω ⊆ B_{k⁻¹} ∩ {x_n > 0}`
(`κ = min(k, k⁻¹)`), `det D²v = f_∞` (viscosity) and the Def. 2.5 data `savinDataQ p_∞` of Savin's
Theorem 6.4. Deviation (helper level): the data are identified through the limit data `φ'`
(`HasBdryData Ω v φ'`), by showing that `φ'` and `savinDataQ p_∞` have the same closed data graph
(sequential characterisation of the Hausdorff limit).
-/

public section

open Set Metric Filter Topology EMetric
open scoped RealInnerProductSpace ENNReal

namespace MongeAmpere.BoundaryExpansion.Compactness

open MongeAmpere MongeAmpere.BoundaryPointwise MongeAmpere.BoundaryViscosity MongeAmpere.HalfDomainViscosity

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

/-! ### Approximation by Hausdorff-close sets -/

/-- A point of `B` is within `d_H(Ā, B̄) + η` of a point of `A`. -/
theorem exists_near_of_hausdorff {A B : Set F} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hAb : Bornology.IsBounded A) (hBb : Bornology.IsBounded B) {x : F} (hx : x ∈ B) {η : ℝ}
    (hη : 0 < η) : ∃ y ∈ A, ‖x - y‖ < hausdorffDist (closure A) (closure B) + η := by
  have hfin : hausdorffEDist (closure B) (closure A) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hBne.closure hAne.closure hBb.closure
      hAb.closure
  obtain ⟨y, hy, hxy⟩ := exists_dist_lt_of_hausdorffDist_lt (subset_closure hx)
    (by rw [hausdorffDist_comm]; exact lt_add_of_pos_right _ (half_pos hη) :
      hausdorffDist (closure B) (closure A) < hausdorffDist (closure A) (closure B) + η / 2) hfin
  obtain ⟨y', hy', hyy'⟩ := Metric.mem_closure_iff.1 hy (η / 2) (half_pos hη)
  refine ⟨y', hy', ?_⟩
  rw [← dist_eq_norm]
  calc dist x y' ≤ dist x y + dist y y' := dist_triangle _ _ _
    _ < _ := by linarith

/-- **Frontiers converge**: under Hausdorff convergence of the closures of open convex bounded
sets, every boundary point of the limit is a limit of boundary points. -/
theorem exists_frontier_tendsto {T : ℕ → Set F} {Ω : Set F} (hTo : ∀ j, IsOpen (T j))
    (hTne : ∀ j, (T j).Nonempty) (hTb : ∀ j, Bornology.IsBounded (T j)) (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hΩne : Ω.Nonempty) (hΩb : Bornology.IsBounded Ω)
    (hd : Tendsto (fun j => hausdorffDist (closure (T j)) (closure Ω)) atTop (𝓝 0)) {z : F}
    (hz : z ∈ frontier Ω) :
    ∃ y : ℕ → F, (∀ j, y j ∈ frontier (T j)) ∧ Tendsto y atTop (𝓝 z) := by
  set a : ℕ → ℝ := fun j => hausdorffDist (closure (T j)) (closure Ω) + 1 / ((j : ℝ) + 1)
    with ha
  have ha0 : ∀ j, 0 < a j := fun j => by
    simp only [ha]; have := hausdorffDist_nonneg (s := closure (T j)) (t := closure Ω)
    positivity
  have key : ∀ j, ∃ y ∈ frontier (T j), ‖z - y‖ ≤ a j + a j := by
    intro j
    have h1 : ∀ x ∈ Ω, ∃ y ∈ T j, ‖x - y‖ < a j := fun x hx =>
      exists_near_of_hausdorff (hTne j) hΩne (hTb j) hΩb hx (by positivity)
    have h2 : ∀ x ∈ T j, ∃ y ∈ Ω, ‖x - y‖ < a j := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := exists_near_of_hausdorff hΩne (hTne j) hΩb (hTb j) hx
        (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))
      refine ⟨y, hy, hxy.trans_le ?_⟩
      simp only [ha]; rw [hausdorffDist_comm]
    exact SmoothApproximation.exists_frontier_near (hTo j) hΩo hΩc (ha0 j).le (ha0 j) h1 h2 z hz
  choose y hy hzy using key
  refine ⟨y, hy, ?_⟩
  have hat : Tendsto a atTop (𝓝 0) := by
    have := hd.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [ha] using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (by simpa using hat.add hat)
  rw [norm_sub_rev]; exact hzy j

/-! ### Savin's data -/

theorem savinDataQ_le_one (q : F → ℝ) (e x : F) : savinDataQ q e x ≤ 1 := by
  unfold savinDataQ; split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem savinDataQ_of_lt_one {q : F → ℝ} {e x : F} (h : savinDataQ q e x < 1) :
    ⟪x, e⟫ = 0 ∧ q x = savinDataQ q e x := by
  unfold savinDataQ at h ⊢
  split_ifs at h ⊢ with hx
  · refine ⟨hx, ?_⟩
    rcases le_total 1 (q x) with h1 | h1
    · rw [min_eq_left h1] at h; exact absurd h (lt_irrefl _)
    · rw [min_eq_right h1]
  · exact absurd h (lt_irrefl _)

theorem savinDataQ_le_of_eq_zero {q : F → ℝ} {e x : F} (hx : ⟪x, e⟫ = 0) :
    savinDataQ q e x ≤ q x := by
  unfold savinDataQ; rw [if_pos hx]; exact min_le_right _ _

theorem mem_dataGraph_coe {Ω : Set F} {φ : F → ℝ} {p : F × ℝ} :
    p ∈ dataGraph Ω (fun z => (φ z : EReal)) ↔ p.1 ∈ frontier Ω ∧ φ p.1 ≤ p.2 := by
  simp only [dataGraph, mem_setOf_eq, EReal.coe_le_coe_iff]

/-! ### Properties of the sections along a `RescaledSeq` -/

variable {k α lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin (m + 1))} {σs f₀s : ℕ → ℝ}
  {Ds : ℕ → Set (EuclideanSpace ℝ (Fin (m + 1)))}
  {ws gs : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {Bqs Bps : ℕ → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}

theorem RescaledSeq.isOpen (H : RescaledSeq k α lam Lam e σs f₀s Ds ws gs Bqs Bps) (j : ℕ) :
    IsOpen (secD (Ds j) (ws j)) := isOpen_secD (H.resc j)

theorem RescaledSeq.convex (H : RescaledSeq k α lam Lam e σs f₀s Ds ws gs Bqs Bps) (j : ℕ) :
    Convex ℝ (secD (Ds j) (ws j)) := convex_secD (H.resc j)

theorem RescaledSeq.nonempty (H : RescaledSeq k α lam Lam e σs f₀s Ds ws gs Bqs Bps) (j : ℕ) :
    (secD (Ds j) (ws j)).Nonempty := ⟨_, H.center_mem j⟩

theorem RescaledSeq.bounded (H : RescaledSeq k α lam Lam e σs f₀s Ds ws gs Bqs Bps) (j : ℕ) :
    Bornology.IsBounded (secD (Ds j) (ws j)) :=
  isBounded_ball.subset (secD_subset_ball (H.resc j))

theorem RescaledSeq.abs_le_one (H : RescaledSeq k α lam Lam e σs f₀s Ds ws gs Bqs Bps) (j : ℕ) :
    ∀ x ∈ secD (Ds j) (ws j), |ws j x| ≤ 1 := fun x hx => by
  rw [abs_le]
  exact ⟨by linarith [(H.resc j).nonneg x (subset_closure hx.1)], hx.2.le⟩

/-! ### The limit domain -/

section Limit

variable (H : RescaledSeq k α lam Lam e σs f₀s Ds ws gs Bqs Bps)
  {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩne : Ω.Nonempty)
  (hΩR : Ω ⊆ closedBall 0 k⁻¹)
  (hG : GraphTendsto (fun j => secD (Ds j) (ws j)) ws Ω v)
include H hΩo hΩc hΩne hΩR hG

theorem RescaledSeq.closure_mem {p : ℕ → F} {x : F} (hp : Tendsto p atTop (𝓝 x))
    (hmem : ∃ᶠ j in atTop, p j ∈ closure (secD (Ds j) (ws j))) : x ∈ closure Ω :=
  mem_of_frequently_of_tendsto_hausdorffEDist isClosed_closure
    (tendsto_hausdorffEDist_closure_of_graphTendsto hG) hp hmem

theorem RescaledSeq.exists_approx {x : F} (hx : x ∈ closure Ω) :
    ∃ p : ℕ → F, (∀ᶠ j in atTop, p j ∈ closure (secD (Ds j) (ws j))) ∧
      Tendsto p atTop (𝓝 x) :=
  exists_tendsto_of_tendsto_hausdorffEDist (tendsto_hausdorffEDist_closure_of_graphTendsto hG) hx

theorem RescaledSeq.inner_nonneg_closure {x : F} (hx : x ∈ closure Ω) : 0 ≤ ⟪x, e⟫ := by
  obtain ⟨p, hp, hpx⟩ := H.exists_approx hΩo hΩc hΩne hΩR hG hx
  refine ge_of_tendsto ((continuous_id.inner continuous_const).tendsto x |>.comp hpx) ?_
  filter_upwards [hp] with j hj
  exact inner_nonneg_of_mem_closure (H.resc j) (closure_mono (secD_subset _ _) hj)

theorem RescaledSeq.inner_pos_limit {x : F} (hx : x ∈ Ω) : 0 < ⟪x, e⟫ := by
  have he := (H.resc 0).norm_e
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩo x hx
  have hmem : x - (r / 2) • e ∈ Ω := hball (by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, he, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith)
  have := H.inner_nonneg_closure hΩo hΩc hΩne hΩR hG (subset_closure hmem)
  rw [inner_sub_smul_e he] at this
  linarith

theorem RescaledSeq.norm_lt_limit {x : F} (hx : x ∈ Ω) : ‖x‖ < k⁻¹ := by
  have hk := (H.resc 0).k_pos
  have h1 : Ω ⊆ interior (closedBall (0 : F) k⁻¹) := interior_maximal hΩR hΩo
  rw [interior_closedBall _ (inv_pos.2 hk).ne'] at h1
  simpa using h1 hx

theorem RescaledSeq.halfBall_subset {x : F} (hx : ‖x‖ < kap k) (hxn : 0 < ⟪x, e⟫) : x ∈ Ω := by
  have hk := (H.resc 0).k_pos
  set U : Set F := {y | ‖y‖ < kap k ∧ 0 < ⟪y, e⟫} with hU
  have hUo : IsOpen U := by
    have h1 : IsOpen {y : F | ‖y‖ < kap k} := isOpen_lt continuous_norm continuous_const
    have h2 : IsOpen {y : F | 0 < ⟪y, e⟫} :=
      isOpen_lt continuous_const (continuous_id.inner continuous_const)
    exact h1.inter h2
  have hUcl : U ⊆ closure Ω := by
    intro y ⟨hy1, hy2⟩
    have hev : ∀ᶠ j in atTop, 4 * σs j * rad k ^ 2 < ⟪y, e⟫ := by
      have ht : Tendsto (fun j => 4 * σs j * rad k ^ 2) atTop (𝓝 (4 * 0 * rad k ^ 2)) :=
        ((H.σ_lim.const_mul 4).mul_const _)
      rw [mul_zero, zero_mul] at ht
      exact ht.eventually (gt_mem_nhds hy2)
    refine H.closure_mem hΩo hΩc hΩne hΩR hG tendsto_const_nhds (hev.mono fun j hj => ?_).frequently
    exact subset_closure (mem_secD_kap (H.resc j) H.α_nonneg (H.zero_mem j) (H.σ_pos j)
      (H.σ_small8 j) hy1 hj)
  have := interior_maximal hUcl hUo
  rw [interior_closure_eq_of_isOpen_convex hΩo hΩc hΩne] at this
  exact this ⟨hx, hxn⟩

/-! ### The determinant of the limit -/

theorem RescaledSeq.detHessian_limit (hv : ConvexOn ℝ Ω v) {f : ℝ}
    (hf : Tendsto f₀s atTop (𝓝 f)) : DetHessianGE Ω v f ∧ DetHessianLE Ω v f := by
  have hk := (H.resc 0).k_pos
  have hflam : lam ≤ f := ge_of_tendsto hf (Eventually.of_forall fun j => (H.f_mem j).1)
  have hf0 : 0 < f := H.lam_pos.trans_le hflam
  have hΩb : Bornology.IsBounded Ω := isBounded_closedBall.subset hΩR
  set c : ℝ := k⁻¹ ^ α with hc
  have key : ∀ η, 0 < η → η < f → DetHessianGE Ω v (f - η) ∧ DetHessianLE Ω v (f + η) := by
    intro η hη hηf
    have hlo : Tendsto (fun j => f₀s j - σs j * c) atTop (𝓝 (f - 0 * c)) :=
      hf.sub (H.σ_lim.mul_const c)
    have hhi : Tendsto (fun j => f₀s j + σs j * c) atTop (𝓝 (f + 0 * c)) :=
      hf.add (H.σ_lim.mul_const c)
    rw [zero_mul, sub_zero] at hlo
    rw [zero_mul, add_zero] at hhi
    obtain ⟨J, hJ⟩ := eventually_atTop.1 ((hlo.eventually (lt_mem_nhds (by linarith :
      f - η < f))).and (hhi.eventually (gt_mem_nhds (by linarith : f < f + η))))
    have hGE : ∀ i, DetHessianGE (secD (Ds (i + J)) (ws (i + J))) (ws (i + J)) (f - η) :=
      fun i => detGE_secD (H.resc (i + J)) fun x hx => by
        have h1 := abs_g_sub_le (H.resc (i + J)) H.α_nonneg hx
        have h2 := (hJ (i + J) (by omega)).1
        rw [abs_le] at h1; linarith
    have hLE : ∀ i, DetHessianLE (secD (Ds (i + J)) (ws (i + J))) (ws (i + J)) (f + η) :=
      fun i => detLE_secD (H.resc (i + J)) fun x hx => by
        have h1 := abs_g_sub_le (H.resc (i + J)) H.α_nonneg hx
        have h2 := (hJ (i + J) (by omega)).2
        rw [abs_le] at h1; linarith
    have hG' : GraphTendsto (fun i => secD (Ds (i + J)) (ws (i + J))) (fun i => ws (i + J)) Ω v :=
      hG.comp (tendsto_add_atTop_nat J)
    exact detHessian_of_graphTendsto (fun i => H.isOpen (i + J)) (fun i => H.convex (i + J))
      (fun i => H.nonempty (i + J)) (fun i => H.bounded (i + J)) hΩo hΩc hΩne hΩb
      (fun i => convexOn_secD (H.resc (i + J))) hv (fun i => H.abs_le_one (i + J)) hG'
      (by linarith) (by linarith) hGE hLE
  refine ⟨fun x hx φ hφ hmax => ?_, fun x hx φ hφ hconv hmin => ?_⟩
  · refine le_of_forall_pos_lt_add fun η hη => ?_
    have := (key (min (η / 2) (f / 2)) (lt_min (by positivity) (by positivity))
      ((min_le_right _ _).trans_lt (by linarith))).1 x hx φ hφ hmax
    have h2 : min (η / 2) (f / 2) ≤ η / 2 := min_le_left _ _
    linarith
  · refine le_of_forall_pos_lt_add fun η hη => ?_
    have := (key (min (η / 2) (f / 2)) (lt_min (by positivity) (by positivity))
      ((min_le_right _ _).trans_lt (by linarith))).2 x hx φ hφ hconv hmin
    have h2 : min (η / 2) (f / 2) ≤ η / 2 := min_le_left _ _
    linarith

/-! ### The boundary data of the limit -/

theorem RescaledSeq.dataGraph_subset {Q : F →L[ℝ] F}
    (hQ : Tendsto (fun j => qOp e (Bps j)) atTop (𝓝 Q)) {φ' : F → EReal}
    (hD : DataTendsto (fun j => secD (Ds j) (ws j)) (fun j z => (ws j z : EReal)) Ω φ') :
    dataGraph Ω φ' ⊆
      dataGraph Ω (fun x => (savinDataQ (fun y => ⟪Q y, y⟫ / 2) e x : EReal)) := by
  intro q hq
  have hΩb : Bornology.IsBounded Ω := isBounded_closedBall.subset hΩR
  obtain ⟨p, hp, hpq⟩ := exists_tendsto_of_tendsto_hausdorffEDist hD hq
  set z : ℕ → F := fun j => (p j).1 with hz_def
  set s : ℕ → ℝ := fun j => (p j).2 with hs_def
  have hz : Tendsto z atTop (𝓝 q.1) := (continuous_fst.tendsto _).comp hpq
  have hs : Tendsto s atTop (𝓝 q.2) := (continuous_snd.tendsto _).comp hpq
  have hp' : ∀ᶠ j in atTop, z j ∈ frontier (secD (Ds j) (ws j)) ∧ ws j (z j) ≤ s j :=
    hp.mono fun j hj => mem_dataGraph_coe.1 hj
  have hcl : q.1 ∈ closure Ω := H.closure_mem hΩo hΩc hΩne hΩR hG hz
    (hp'.mono fun j hj => frontier_subset_closure hj.1).frequently
  have hnot : q.1 ∉ Ω := by
    intro hqΩ
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩo _ hqΩ
    have hsub : closedBall q.1 (r / 2) ⊆ Ω :=
      (closedBall_subset_ball (half_lt_self hr)).trans hball
    have hev := eventually_subset_of_graphTendsto H.isOpen H.convex H.nonempty H.bounded hΩo
      hΩc hΩne hΩb hG (isCompact_closedBall _ _) hsub
    have hev2 : ∀ᶠ j in atTop, z j ∈ closedBall q.1 (r / 2) :=
      hz.eventually (closedBall_mem_nhds _ (half_pos hr))
    obtain ⟨j, hj1, hj2, hj3⟩ := (hev.and (hev2.and hp')).exists
    have h := hj3.1
    rw [(H.isOpen j).frontier_eq] at h
    exact h.2 (hj1 hj2)
  have hfr : q.1 ∈ frontier Ω := by rw [hΩo.frontier_eq]; exact ⟨hcl, hnot⟩
  refine ⟨hfr, ?_⟩
  show ((savinDataQ (fun y => ⟪Q y, y⟫ / 2) e q.1 : ℝ) : EReal) ≤ (q.2 : EReal)
  rw [EReal.coe_le_coe_iff]
  by_cases h1 : 1 ≤ q.2
  · exact (savinDataQ_le_one _ _ _).trans h1
  push Not at h1
  have hev : ∀ᶠ j in atTop, s j < 1 := hs.eventually (gt_mem_nhds h1)
  have hfD : ∀ᶠ j in atTop, z j ∈ frontier (Ds j) ∧ ‖z j‖ ≤ k⁻¹ :=
    (hp'.and hev).mono fun j hj => by
      obtain ⟨-, -, -, hnorm, himp⟩ := frontier_secD_cases (H.resc j) hj.1.1
      exact ⟨himp (by linarith [hj.1.2, hj.2]), hnorm⟩
  have hin0 : ⟪q.1, e⟫ = 0 := by
    refine le_antisymm ?_ (H.inner_nonneg_closure hΩo hΩc hΩne hΩR hG hcl)
    have hc := H.σ_lim.mul_const (k⁻¹ ^ 2 + k⁻¹ ^ (2 + α))
    rw [zero_mul] at hc
    refine le_of_tendsto_of_tendsto
      (((continuous_id.inner continuous_const).tendsto q.1).comp hz) hc ?_
    filter_upwards [hfD] with j hj
    exact frontier_inner_le_big (H.resc j) H.α_nonneg hj.1 hj.2
  have hquad : quadP Q q.1 ≤ q.2 := by
    have hl : Tendsto (fun j => quadP (qOp e (Bps j)) (z j) - σs j * k⁻¹ ^ (2 + α)) atTop
        (𝓝 (quadP Q q.1 - 0 * k⁻¹ ^ (2 + α))) :=
      (tendsto_quadP hQ hz).sub (H.σ_lim.mul_const _)
    rw [zero_mul, sub_zero] at hl
    refine le_of_tendsto_of_tendsto hl hs ?_
    filter_upwards [hfD, hp'] with j hj hj'
    have := abs_w_sub_quad_le (H.resc j) H.α_nonneg hj.1 hj.2
    rw [abs_le] at this
    linarith [hj'.2]
  exact (savinDataQ_le_of_eq_zero hin0).trans hquad

theorem RescaledSeq.savin_subset_closure {Q : F →L[ℝ] F}
    (hQ : Tendsto (fun j => qOp e (Bps j)) atTop (𝓝 Q)) {φ' : F → EReal}
    (hD : DataTendsto (fun j => secD (Ds j) (ws j)) (fun j z => (ws j z : EReal)) Ω φ') :
    dataGraph Ω (fun x => (savinDataQ (fun y => ⟪Q y, y⟫ / 2) e x : EReal)) ⊆
      closure (dataGraph Ω φ') := by
  intro q hq
  have hΩb : Bornology.IsBounded Ω := isBounded_closedBall.subset hΩR
  obtain ⟨hfr, hle⟩ := mem_dataGraph_coe.1 hq
  have hD' : Tendsto (fun j => hausdorffEDist (dataGraph (secD (Ds j) (ws j))
      (fun z => (ws j z : EReal))) (closure (dataGraph Ω φ'))) atTop (𝓝 0) := by
    have hD0 : Tendsto (fun j => hausdorffEDist (dataGraph (secD (Ds j) (ws j))
        (fun z => (ws j z : EReal))) (dataGraph Ω φ')) atTop (𝓝 0) := hD
    simpa only [hausdorffEDist_closure_right] using hD0
  suffices hex : ∃ p : ℕ → F × ℝ,
      (∀ᶠ j in atTop, p j ∈ dataGraph (secD (Ds j) (ws j)) (fun z => (ws j z : EReal))) ∧
        Tendsto p atTop (𝓝 q) by
    obtain ⟨p, hp, hpq⟩ := hex
    exact mem_of_frequently_of_tendsto_hausdorffEDist isClosed_closure hD' hpq hp.frequently
  by_cases h1 : 1 ≤ q.2
  · obtain ⟨y, hy, hyt⟩ := exists_frontier_tendsto H.isOpen H.nonempty H.bounded hΩo hΩc hΩne
      hΩb (tendsto_hausdorffDist_closure_of_graphTendsto hG) hfr
    refine ⟨fun j => (y j, q.2), Eventually.of_forall fun j => ?_, ?_⟩
    · rw [mem_dataGraph_coe]
      exact ⟨hy j, (frontier_secD_cases (H.resc j) (hy j)).1.trans h1⟩
    · simpa using hyt.prodMk_nhds (tendsto_const_nhds (x := q.2))
  push Not at h1
  have hsav : savinDataQ (fun y => ⟪Q y, y⟫ / 2) e q.1 < 1 := hle.trans_lt h1
  obtain ⟨hin0, hq'⟩ := savinDataQ_of_lt_one hsav
  have hquad : quadP Q q.1 ≤ q.2 := by
    have : quadP Q q.1 = savinDataQ (fun y => ⟪Q y, y⟫ / 2) e q.1 := hq'
    rw [this]; exact hle
  obtain ⟨x, hx, hxt⟩ := H.exists_approx hΩo hΩc hΩne hΩR hG (frontier_subset_closure hfr)
  have hx' : ∀ j, ∃ x' : F, x j ∈ closure (secD (Ds j) (ws j)) →
      x' ∈ secD (Ds j) (ws j) ∧ dist (x j) x' < 1 / ((j : ℝ) + 1) := fun j => by
    by_cases hj : x j ∈ closure (secD (Ds j) (ws j))
    · obtain ⟨x', hx'1, hx'2⟩ :=
        Metric.mem_closure_iff.1 hj _ (by positivity : (0 : ℝ) < 1 / ((j : ℝ) + 1))
      exact ⟨x', fun _ => ⟨hx'1, hx'2⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose x' hx'p using hx'
  have hx'S : ∀ᶠ j in atTop, x' j ∈ secD (Ds j) (ws j) ∧ dist (x j) (x' j) < 1 / ((j : ℝ) + 1) :=
    hx.mono fun j hj => hx'p j hj
  have hx't : Tendsto x' atTop (𝓝 q.1) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h2 := (tendsto_iff_dist_tendsto_zero.1 hxt).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h2
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h2
    filter_upwards [hx'S] with j hj
    calc dist (x' j) q.1 ≤ dist (x' j) (x j) + dist (x j) q.1 := dist_triangle _ _ _
      _ ≤ dist (x j) q.1 + 1 / ((j : ℝ) + 1) := by rw [dist_comm]; linarith [hj.2]
  have hy : ∀ j, ∃ y : F, x' j ∈ Ds j →
      (y ∈ frontier (Ds j) ∧ ‖y - x' j‖ ≤ ⟪x' j, e⟫ ∧ ‖y‖ ≤ ‖x' j‖) := fun j => by
    by_cases hj : x' j ∈ Ds j
    · obtain ⟨t, ht0, htx, hfr', hn⟩ := exists_frontier_below (H.resc j) hj
      refine ⟨x' j - t • e, fun _ => ⟨hfr', ?_, hn⟩⟩
      rw [sub_sub_cancel_left, norm_neg, norm_smul, (H.resc j).norm_e, mul_one,
        Real.norm_of_nonneg ht0.le]
      exact htx
    · exact ⟨0, fun h => absurd h hj⟩
  choose y hyp using hy
  have hyD : ∀ᶠ j in atTop, y j ∈ frontier (Ds j) ∧ ‖y j - x' j‖ ≤ ⟪x' j, e⟫ ∧
      ‖y j‖ ≤ ‖x' j‖ ∧ ‖y j‖ ≤ k⁻¹ := hx'S.mono fun j hj => by
    obtain ⟨h1, h2, h3⟩ := hyp j hj.1.1
    exact ⟨h1, h2, h3, h3.trans ((H.resc j).sec_outer _ (subset_closure hj.1.1) hj.1.2).le⟩
  have hyt : Tendsto y atTop (𝓝 q.1) := by
    have hin : Tendsto (fun j => ⟪x' j, e⟫) atTop (𝓝 0) := by
      have hc : Continuous fun z : F => ⟪z, e⟫ := continuous_id.inner continuous_const
      have := (hc.tendsto q.1).comp hx't
      rw [hin0] at this
      exact this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hx't).add hin
    rw [add_zero] at h2
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h2
    filter_upwards [hyD] with j hj
    calc ‖y j - q.1‖ ≤ ‖y j - x' j‖ + ‖x' j - q.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith [hj.2.1]
  set a : ℕ → ℝ := fun j => quadP (qOp e (Bps j)) (y j) + σs j * k⁻¹ ^ (2 + α) with ha
  have hat : Tendsto a atTop (𝓝 (quadP Q q.1)) := by
    have := (tendsto_quadP hQ hyt).add (H.σ_lim.mul_const (k⁻¹ ^ (2 + α)))
    rw [zero_mul, add_zero] at this
    exact this
  have hwa : ∀ᶠ j in atTop, ws j (y j) ≤ a j := hyD.mono fun j hj => by
    have := abs_w_sub_quad_le (H.resc j) H.α_nonneg hj.1 hj.2.2.2
    rw [abs_le] at this
    simp only [ha]; linarith
  have hlt : ∀ᶠ j in atTop, a j < 1 := hat.eventually (gt_mem_nhds (hquad.trans_lt h1))
  refine ⟨fun j => (y j, max q.2 (ws j (y j))), ?_, ?_⟩
  · filter_upwards [hyD, hwa, hlt] with j hj hwj hlj
    rw [mem_dataGraph_coe]
    exact ⟨mem_frontier_secD (H.resc j) (H.center_mem j) hj.1 (by linarith), le_max_right _ _⟩
  · have h2 : Tendsto (fun j => max q.2 (ws j (y j))) atTop (𝓝 q.2) := by
      have hup : Tendsto (fun j => max q.2 (a j)) atTop (𝓝 (max q.2 (quadP Q q.1))) :=
        tendsto_const_nhds.max hat
      rw [max_eq_left hquad] at hup
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
        (Eventually.of_forall fun j => le_max_left _ _) ?_
      filter_upwards [hwa] with j hj
      exact max_le_max le_rfl hj
    simpa using hyt.prodMk_nhds h2

end Limit

theorem hasBdryData_of_closure_eq {Ω : Set F} {u : F → ℝ} {φ ψ : F → EReal}
    (h : HasBdryData Ω u φ) (hc : closure (dataGraph Ω φ) = closure (dataGraph Ω ψ)) :
    HasBdryData Ω u ψ := by
  unfold HasBdryData envelopeGraph at *
  rw [h, ← closedConvexHull_closure_eq_closedConvexHull, hc,
    closedConvexHull_closure_eq_closedConvexHull]

/-- **The compactness limit of [S] Lemma 7.5** (p. 31). -/
theorem exists_rescaledSeq_limit (H : RescaledSeq k α lam Lam e σs f₀s Ds ws gs Bqs Bps) {f : ℝ}
    {Q : F →L[ℝ] F} (hf : Tendsto f₀s atTop (𝓝 f))
    (hQ : Tendsto (fun j => qOp e (Bps j)) atTop (𝓝 Q)) :
    ∃ (ψ : ℕ → ℕ) (Ω : Set F) (v : F → ℝ), StrictMono ψ ∧ IsOpen Ω ∧ Convex ℝ Ω ∧
      (∀ x : F, ‖x‖ < kap k → 0 < ⟪x, e⟫ → x ∈ Ω) ∧ (∀ x ∈ Ω, ‖x‖ < k⁻¹) ∧
      (∀ x ∈ Ω, 0 < ⟪x, e⟫) ∧ ConvexOn ℝ Ω v ∧ DetHessianGE Ω v f ∧ DetHessianLE Ω v f ∧
      HasBdryData Ω v (fun x => (savinDataQ (fun y => ⟪Q y, y⟫ / 2) e x : EReal)) ∧
      GraphTendsto (fun j => secD (Ds (ψ j)) (ws (ψ j))) (fun j => ws (ψ j)) Ω v := by
  have hk := (H.resc 0).k_pos
  have hκ := kap_pos hk
  obtain ⟨ψ, Ω, v, φ', z₀, hψ, hΩo, hΩc, hball, hΩR, hv, hG, hD, -, -, hφ', -⟩ :=
    exists_subseq_tendsto_of_detHessian_bounds (Ω := fun j => secD (Ds j) (ws j)) (u := ws)
        (φ := fun j z => (ws j z : EReal))
      (R := k⁻¹) (M := 1) (ϱ := kap k / 4) (lam := lam) (Lam := Lam)
      (z := fun _ => (kap k / 2) • e) H.isOpen H.convex
      (fun j => secD_subset_ball (H.resc j)) (by positivity)
      (fun j => ball_subset_secD (H.resc j) H.α_nonneg (H.zero_mem j) (H.σ_pos j)
        (H.σ_small8 j) (H.σ_small j))
      (fun j => convexOn_secD (H.resc j)) H.lam_pos H.lam_le
      (fun j => detGE_lam_secD (H.resc j)) (fun j => detLE_Lam_secD (H.resc j))
      (fun j => hasBdryData_secD (H.resc j))
      (fun j x hx => by
        obtain ⟨h1, h2, -⟩ := frontier_secD_cases (H.resc j) hx
        exact ⟨EReal.coe_le_coe_iff.2 (by linarith), EReal.coe_le_coe_iff.2 h1⟩)
  have H' := H.comp hψ.tendsto_atTop
  have hΩne : Ω.Nonempty := ⟨_, hball (mem_ball_self (by positivity))⟩
  have hdet := H'.detHessian_limit hΩo hΩc hΩne hΩR hG hv (hf.comp hψ.tendsto_atTop)
  have h1 := H'.dataGraph_subset hΩo hΩc hΩne hΩR hG (hQ.comp hψ.tendsto_atTop) hD
  have h2 := H'.savin_subset_closure hΩo hΩc hΩne hΩR hG (hQ.comp hψ.tendsto_atTop) hD
  refine ⟨ψ, Ω, v, hψ, hΩo, hΩc, fun x hx hxn => H'.halfBall_subset hΩo hΩc hΩne hΩR hG hx hxn,
    fun x hx => H'.norm_lt_limit hΩo hΩc hΩne hΩR hG hx,
    fun x hx => H'.inner_pos_limit hΩo hΩc hΩne hΩR hG hx, hv, hdet.1, hdet.2, ?_, hG⟩
  exact hasBdryData_of_closure_eq hφ' (subset_antisymm
    (closure_minimal (h1.trans subset_closure) isClosed_closure)
    (closure_minimal h2 isClosed_closure))

end MongeAmpere.BoundaryExpansion.Compactness

end
