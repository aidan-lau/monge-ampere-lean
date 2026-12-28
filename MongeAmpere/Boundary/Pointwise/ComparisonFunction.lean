/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.ComparisonBoundaryValues
public import MongeAmpere.Boundary.SmoothApprox.BoundaryDataDirichlet

/-!
# The comparison function `w` of Savin's Lemma 7.6

Source: Savin, arXiv 1101.5436, Lemma 7.6, p. 34–35: `w` solves `det D²w = 1` in
`B⁺_{1/8}` with `w = v` on `∂B⁺_{1/8} ∩ Ω̄_v` and `w = P_m` elsewhere on `∂B⁺_{1/8}`; then
(7.8)–(7.9) `|w - P_m| ≤ C ε x_n` and (7.10) `|v - w| ≤ C δ₀ ε` in `Ω_v ∩ B⁺_{1/8}`.

**Route.** We use the *limit* `w` given by the Dirichlet problem
(`SmoothApproximation.exists_boundary_dirichlet`, Savin's Def. 2.5 boundary data), not the smooth
approximants `w_m`.

**Deviation (continuous data).** Savin's data (`v` on `Ω̄_v`, `P_m` off it) is discontinuous; the
Dirichlet problem needs continuous data. We take `G = P + χ · S_θ(v - P)` on `Ω̄_v` and `G = P` off
it, with `S_θ` soft thresholding at `θ = K₁δ₀ε` (`softThr`) and `χ` a cutoff (`cutoff8`). By (7.7)
`S_θ(v - P) = 0` on `∂Ω_v ∩ B₁`, so `G` is continuous; `|G - v| ≤ θ` on `Ω̄_v ∩ B̄_{1/8}`, which is
all (7.10) needs, and the barrier bound gives `|G - P| ≤ C ε x_n` on `∂B⁺_{1/8}`.

* `dataG`, `continuous_dataG`, `abs_dataG_sub_quadP_le`, `abs_dataG_sub_le`;
* `abs_sub_quadP_le_of_bdry` (7.8)–(7.9): `|w - P| ≤ s x_n` from `|G - P| ≤ s x_n` on `∂H`;
* `abs_sub_le_of_bdry_close` (7.10), abstract: two scaled comparisons;
* `exists_comparison_w`: the assembled statement for `v` under `StepData`.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryPointwise

open MongeAmpere MongeAmpere.BoundaryViscosity

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The half ball `B⁺_r = B_r ∩ {x_n > 0}`. -/
@[expose] noncomputable def halfBall (e : E) (r : ℝ) : Set E := ball 0 r ∩ {x | 0 < ⟪x, e⟫}

theorem halfBall_isOpen (e : E) (r : ℝ) : IsOpen (halfBall e r) :=
  isOpen_ball.inter (isOpen_lt continuous_const (by fun_prop))

theorem halfBall_convex (e : E) (r : ℝ) : Convex ℝ (halfBall e r) := by
  have : {x : E | 0 < ⟪x, e⟫} = {x | 0 < (innerSL ℝ e).toLinearMap x} := by
    ext x; simp [real_inner_comm]
  rw [halfBall, this]
  exact (convex_ball _ _).inter (convex_halfSpace_gt (innerSL ℝ e).toLinearMap.isLinear 0)

theorem halfBall_subset_closedBall (e : E) (r : ℝ) : halfBall e r ⊆ closedBall 0 r :=
  fun _ hx => ball_subset_closedBall hx.1

theorem isBounded_halfBall (e : E) (r : ℝ) : Bornology.IsBounded (halfBall e r) :=
  isBounded_ball.subset inter_subset_left

theorem halfBall_nonempty {e : E} (he : ‖e‖ = 1) {r : ℝ} (hr : 0 < r) :
    (halfBall e r).Nonempty :=
  ⟨(r / 2) • e, by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    · change 0 < ⟪(r / 2) • e, e⟫
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]; positivity⟩

/-- Points of `closure (halfBall e r)` satisfy `‖x‖ ≤ r` and `0 ≤ x_n`. -/
theorem mem_closure_halfBall {e : E} {r : ℝ} {x : E} (hx : x ∈ closure (halfBall e r)) :
    ‖x‖ ≤ r ∧ 0 ≤ ⟪x, e⟫ := by
  have hc : IsClosed (closedBall (0 : E) r ∩ {x | 0 ≤ ⟪x, e⟫}) :=
    isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop))
  have hsub : halfBall e r ⊆ closedBall (0 : E) r ∩ {x | 0 ≤ ⟪x, e⟫} := fun y hy =>
    ⟨ball_subset_closedBall hy.1, show 0 ≤ ⟪y, e⟫ from le_of_lt hy.2⟩
  have := closure_minimal hsub hc hx
  exact ⟨mem_closedBall_zero_iff.1 this.1, this.2⟩

/-! ### The data `G` -/

open Classical in
/-- The continuous data `G = P + χ · S_θ(v - P)` on `Ω̄`, `G = P` off `Ω̄`. -/
@[expose] noncomputable def dataG (Ω : Set E) (v : E → ℝ) (A : E →L[ℝ] E) (θ : ℝ) (x : E) : ℝ :=
  quadP A x + cutoff8 x * (if x ∈ closure Ω then softThr θ (v x - quadP A x) else 0)

theorem continuous_dataG {Ω : Set E} {v : E → ℝ} {A : E →L[ℝ] E} {θ : ℝ}
    (hv : ContinuousOn v (closure Ω ∩ ball 0 1))
    (hbd : ∀ x ∈ frontier Ω ∩ ball 0 1, |v x - quadP A x| ≤ θ) :
    Continuous (dataG Ω v A θ) := by
  classical
  have hg : ContinuousOn (fun x => if x ∈ closure Ω then softThr θ (v x - quadP A x) else 0)
      (ball 0 1) := by
    refine ContinuousOn.if ?_ ?_ continuousOn_const
    · rintro x ⟨hx1, hx2⟩
      have hx : x ∈ frontier Ω := frontier_closure_subset (by simpa using hx2)
      exact softThr_eq_zero (hbd x ⟨hx, hx1⟩)
    · have hcl : ball (0 : E) 1 ∩ closure {a | a ∈ closure Ω} ⊆ closure Ω ∩ ball 0 1 := by
        rintro x ⟨hx1, hx2⟩
        simp only [ofPred_mem_eq, closure_closure] at hx2
        exact ⟨hx2, hx1⟩
      exact (continuous_softThr θ).comp_continuousOn
        ((hv.mono hcl).sub (continuous_quadP A).continuousOn)
  have hon : ContinuousOn (dataG Ω v A θ) (ball 0 1) :=
    (continuous_quadP A).continuousOn.add (continuous_cutoff8.continuousOn.mul hg)
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : ‖x‖ < 1 / 2
  · exact hon.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)))
  · push Not at hx
    refine ((continuous_quadP A).continuousAt).congr ?_
    filter_upwards [ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
    have : 1 / 4 ≤ ‖y‖ := by
      have := norm_sub_norm_le x y
      rw [mem_ball, dist_eq_norm, norm_sub_rev] at hy
      linarith
    simp [dataG, cutoff8_eq_zero this]

/-- `|G - P| ≤ s` where `|v - P| ≤ θ + s` on `Ω̄`. -/
theorem abs_dataG_sub_quadP_le {Ω : Set E} {v : E → ℝ} {A : E →L[ℝ] E} {θ s : ℝ} (hθ : 0 ≤ θ)
    (hs : 0 ≤ s) {x : E} (hx : x ∈ closure Ω → |v x - quadP A x| ≤ θ + s) :
    |dataG Ω v A θ x - quadP A x| ≤ s := by
  classical
  unfold dataG
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (cutoff8_nonneg x)]
  split_ifs with h
  · exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff8_le_one x)).trans
      (abs_softThr_le hθ hs (hx h))
  · simpa using hs

/-- `|G - v| ≤ θ` on `Ω̄ ∩ B̄_{1/8}`. -/
theorem abs_dataG_sub_le {Ω : Set E} {v : E → ℝ} {A : E →L[ℝ] E} {θ : ℝ} (hθ : 0 ≤ θ) {x : E}
    (hx : x ∈ closure Ω) (hx8 : ‖x‖ ≤ 1 / 8) : |dataG Ω v A θ x - v x| ≤ θ := by
  unfold dataG
  rw [if_pos hx, cutoff8_eq_one hx8, one_mul]
  have := abs_softThr_sub_le hθ (v x - quadP A x)
  rwa [show quadP A x + softThr θ (v x - quadP A x) - v x =
    softThr θ (v x - quadP A x) - (v x - quadP A x) by ring]

/-! ### (7.8)–(7.9): `|w - P| ≤ s x_n` -/

theorem quadP_add_inner_eq (A : E →L[ℝ] E) (e : E) (s : ℝ) (x : E) :
    quadP A x + s * ⟪x, e⟫ = quadP A x + ⟪s • e, x⟫ + 0 := by
  rw [real_inner_smul_left, real_inner_comm, add_zero]

/-- **(7.8)–(7.9)**: if `w` solves `det D²w = 1` in `H` with Def. 2.5 data `G` and
`|G - P| ≤ s x_n` on `∂H`, then `|w - P| ≤ s x_n` in `H` (comparison with `P ± s x_n`). -/
theorem abs_sub_quadP_le_of_bdry [NeZero n] {H : Set E} (hHo : IsOpen H) (hHc : Convex ℝ H)
    (hHb : Bornology.IsBounded H) {w G : E → ℝ} (hwc : ConvexOn ℝ H w)
    (hwge : DetHessianGE H w 1) (hwle : DetHessianLE H w 1)
    (hw : HasBdryData H w fun x => (G x : EReal)) {A : E →L[ℝ] E} {lam Lam : ℝ}
    (hA : QuadClass lam Lam A) (hlam : 0 ≤ lam) {e : E} {s : ℝ}
    (hG : ∀ z ∈ frontier H, |G z - quadP A z| ≤ s * ⟪z, e⟫) :
    ∀ x ∈ H, |w x - quadP A x| ≤ s * ⟪x, e⟫ := by
  have hpos : ∀ v, 0 ≤ ⟪A v, v⟫ := fun v => le_trans (by positivity) (hA.lower v)
  have hdet : A.det = 1 := hA.det_eq
  have hcont : ∀ t : ℝ, Continuous fun x => quadP A x + t * ⟪x, e⟫ := fun t => by
    have := continuous_quadP A; fun_prop
  have hfun : ∀ t : ℝ, (fun x => quadP A x + t * ⟪x, e⟫) =
      fun x => quadP A x + ⟪t • e, x⟫ + 0 := fun t => funext (quadP_add_inner_eq A e t)
  -- upper
  have hup : ∀ x ∈ H, w x ≤ quadP A x + s * ⟪x, e⟫ := by
    have hLE : DetHessianLE H (fun x => quadP A x + s * ⟪x, e⟫) 1 := by
      rw [hfun]; exact detHessianLE_quadP_add hA.symm _ _ hHo hdet.le
    have hcv : ConvexOn ℝ H (fun x => quadP A x + s * ⟪x, e⟫) := by
      rw [hfun]; exact convexOn_quadP_add hA.symm hpos _ _ hHc
    refine le_of_detHessianGE_of_detHessianLE hHo hHc hHb hwc hcv one_pos le_rfl hwge hLE
      (bdryLE_iff.2 fun z hz => ?_)
    rw [bdryValue_eq_of_continuous (hcont s) (frontier_subset_closure hz)]
    refine (bdryValue_le_data hw hz).trans ?_
    have := hG z hz
    rw [abs_le] at this
    exact_mod_cast (by linarith [this.2] : G z ≤ quadP A z + s * ⟪z, e⟫)
  have hlow : ∀ x ∈ H, quadP A x + (-s) * ⟪x, e⟫ ≤ w x := by
    have hGE : DetHessianGE H (fun x => quadP A x + (-s) * ⟪x, e⟫) 1 := by
      rw [hfun]; exact detHessianGE_quadP_add hA.symm hpos _ _ hHo hHc hdet.ge
    have hcv : ConvexOn ℝ H (fun x => quadP A x + (-s) * ⟪x, e⟫) := by
      rw [hfun]; exact convexOn_quadP_add hA.symm hpos _ _ hHc
    have hcvU : ConvexOn ℝ univ (fun x => quadP A x + (-s) * ⟪x, e⟫) := by
      rw [hfun]; exact convexOn_quadP_add hA.symm hpos _ _ convex_univ
    refine le_of_detHessianGE_of_detHessianLE hHo hHc hHb hcv hwc one_pos le_rfl hGE hwle
      (bdryLE_of_convex_le_data hw (hcont (-s)) hcvU fun z hz => ?_)
    have := hG z hz
    rw [abs_le] at this
    linarith [this.1]
  intro x hx
  rw [abs_le]
  constructor <;> linarith [hup x hx, hlow x hx]

/-- Squeeze of boundary values: if `|w - P| ≤ s x_n` on `U` and `z ∈ Ū`, then the `liminf`
boundary value of `w` at `z` lies in `[P z - s z_n, P z + s z_n]`. -/
theorem bdryValue_mem_of_abs_le {U : Set E} {w : E → ℝ} {A : E →L[ℝ] E} {e : E} {s : ℝ}
    (hw : ∀ x ∈ U, |w x - quadP A x| ≤ s * ⟪x, e⟫) {z : E} (hz : z ∈ closure U) :
    ((quadP A z - s * ⟪z, e⟫ : ℝ) : EReal) ≤ bdryValue U w z ∧
      bdryValue U w z ≤ ((quadP A z + s * ⟪z, e⟫ : ℝ) : EReal) := by
  have hcont : ∀ t : ℝ, Continuous fun x => quadP A x + t * ⟪x, e⟫ := fun t => by
    have := continuous_quadP A; fun_prop
  constructor
  · have h1 := bdryValue_mono_fun (Ω := U) (u := fun x => quadP A x + (-s) * ⟪x, e⟫) (u' := w)
      (fun x hx => by have := hw x hx; rw [abs_le] at this; linarith [this.1]) z
    rw [bdryValue_eq_of_continuous (hcont (-s)) hz] at h1
    convert h1 using 2; ring
  · have h1 := bdryValue_mono_fun (Ω := U) (u := w) (u' := fun x => quadP A x + s * ⟪x, e⟫)
      (fun x hx => by have := hw x hx; rw [abs_le] at this; linarith [this.2]) z
    rwa [bdryValue_eq_of_continuous (hcont s) hz] at h1

/-! ### (7.10): `|v - w| ≤ C δ₀ ε` -/

theorem one_le_det_scale {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 2) {N : ℕ} (hN : N ≠ 0) :
    1 ≤ (1 - d) * (1 + 2 * d) ^ N := by
  have h1 : 1 + 2 * d ≤ (1 + 2 * d) ^ N := by
    have := one_add_mul_le_pow (a := 2 * d) (by linarith) N
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
    nlinarith
  nlinarith

theorem det_scale_le_one {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 2) {N : ℕ} (hN : N ≠ 0) :
    (1 + d) * (1 - 2 * d) ^ N ≤ 1 := by
  have h1 : (1 - 2 * d) ^ N ≤ 1 - 2 * d := pow_le_of_le_one (by linarith) (by linarith) hN
  nlinarith

/-- **(7.10), abstract form** (Savin p. 35): on `U` open, convex, bounded, let `v` be convex,
continuous on `Ū`, `|v| ≤ M` on `Ū`, `1 - d ≤ det D²v ≤ 1 + d` (`0 ≤ d ≤ 1/4`), and `w` convex
with `det D²w = 1` (viscosity). If on `∂U` the boundary values of `w` are within `κ` of `v`,
then `|v - w| ≤ κ + 4 d M` in `U` (comparison of `w` with `(1 ± 2d) v + const`). -/
theorem abs_sub_le_of_bdry_close [NeZero n] {U : Set E} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUb : Bornology.IsBounded U) {v w : E → ℝ} (hvc : ConvexOn ℝ U v)
    (hvcont : ContinuousOn v (closure U)) {d M κ : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 4)
    (hM : ∀ x ∈ closure U, |v x| ≤ M) (hvge : DetHessianGE U v (1 - d))
    (hvle : DetHessianLE U v (1 + d)) (hwc : ConvexOn ℝ U w) (hwge : DetHessianGE U w 1)
    (hwle : DetHessianLE U w 1)
    (hbd : ∀ z ∈ frontier U, ((v z - κ : ℝ) : EReal) ≤ bdryValue U w z ∧
      bdryValue U w z ≤ ((v z + κ : ℝ) : EReal)) :
    ∀ x ∈ U, |v x - w x| ≤ κ + 4 * d * M := by
  have hn : n ≠ 0 := NeZero.ne n
  -- lower comparison: `(1 + 2d) v - κ - 2dM ≤ w`
  have h1 : ∀ x ∈ U, (1 + 2 * d) * v x + -(κ + 2 * d * M) ≤ w x := by
    have hGE := detHessianGE_smul_add hvge (c := 1 + 2 * d) (by linarith) (-(κ + 2 * d * M))
    have hcv : ConvexOn ℝ U (fun x => (1 + 2 * d) * v x + -(κ + 2 * d * M)) :=
      (hvc.smul (by linarith : (0 : ℝ) ≤ 1 + 2 * d)).add_const _
    have hcont : ContinuousOn (fun x => (1 + 2 * d) * v x + -(κ + 2 * d * M)) (closure U) :=
      (continuousOn_const.mul hvcont).add continuousOn_const
    refine le_of_detHessianGE_of_detHessianLE hUo hUc hUb hcv hwc
      (by have := one_le_det_scale hd0 (by linarith) hn; linarith) (one_le_det_scale hd0 (by linarith) hn) hGE hwle
      (bdryLE_of_continuousOn hcont fun z hz => ?_)
    refine le_trans ?_ (hbd z hz).1
    have hMz := hM z (frontier_subset_closure hz)
    rw [abs_le] at hMz
    exact_mod_cast (by nlinarith [hMz.1, hMz.2] :
      (1 + 2 * d) * v z + -(κ + 2 * d * M) ≤ v z - κ)
  -- upper comparison: `w ≤ (1 - 2d) v + κ + 2dM`
  have h2 : ∀ x ∈ U, w x ≤ (1 - 2 * d) * v x + (κ + 2 * d * M) := by
    have hLE := detHessianLE_smul_add hvle (c := 1 - 2 * d) (by linarith) (κ + 2 * d * M)
    have hcv : ConvexOn ℝ U (fun x => (1 - 2 * d) * v x + (κ + 2 * d * M)) :=
      (hvc.smul (by linarith : (0 : ℝ) ≤ 1 - 2 * d)).add_const _
    have hcont : ContinuousOn (fun x => (1 - 2 * d) * v x + (κ + 2 * d * M)) (closure U) :=
      (continuousOn_const.mul hvcont).add continuousOn_const
    refine le_of_detHessianGE_of_detHessianLE hUo hUc hUb hwc hcv one_pos
      (det_scale_le_one hd0 (by linarith) hn) hwge hLE (bdryLE_iff.2 fun z hz => ?_)
    rw [bdryValue_eq_of_continuousOn hcont (frontier_subset_closure hz)]
    refine (hbd z hz).2.trans ?_
    have hMz := hM z (frontier_subset_closure hz)
    rw [abs_le] at hMz
    exact_mod_cast (by nlinarith [hMz.1, hMz.2] :
      v z + κ ≤ (1 - 2 * d) * v z + (κ + 2 * d * M))
  intro x hx
  have hMx := hM x (subset_closure hx)
  rw [abs_le] at hMx ⊢
  have := h1 x hx
  have := h2 x hx
  constructor <;> nlinarith [hMx.1, hMx.2]

/-! ### Assembly: the comparison function for `v` -/

/-- **Savin, Lemma 7.6, p. 34–35, (7.8)–(7.10)**: under `StepData` (with `δ₀ ≤ 1/4` and
`ε ≤ ε₂`) there is `w`, convex with `det D²w = 1` (viscosity) in `B⁺_{1/8}`, such that
`|w - P| ≤ C ε x_n` in `B⁺_{1/8}` and `|v - w| ≤ (K₁ + C) δ₀ ε` in `Ω ∩ B⁺_{1/8}`. `C, ε₂`
depend only on `n, lam, Lam`. -/
theorem exists_comparison_w [NeZero n] {e : E} (he : ‖e‖ = 1) {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C ε₂ : ℝ, 0 < C ∧ 0 < ε₂ ∧ ∀ (K₁ δ₀ ε : ℝ) (Ω : Set E) (v : E → ℝ) (A : E →L[ℝ] E),
      StepData e lam Lam K₁ δ₀ ε Ω v A → 0 ≤ K₁ → 0 ≤ δ₀ → δ₀ ≤ 1 / 4 → 0 < ε → ε ≤ ε₂ →
      ∃ w : E → ℝ, ConvexOn ℝ (halfBall e (1 / 8)) w ∧ DetHessianGE (halfBall e (1 / 8)) w 1 ∧
        DetHessianLE (halfBall e (1 / 8)) w 1 ∧
        (∀ x ∈ halfBall e (1 / 8), |w x - quadP A x| ≤ ε * C * ⟪x, e⟫) ∧
        ∀ x ∈ Ω ∩ halfBall e (1 / 8), |v x - w x| ≤ (K₁ + C) * δ₀ * ε := by
  obtain ⟨Cb, εb, hCb, hεb, hbar⟩ := exists_barrier_bound he hlam (Lam := Lam)
  refine ⟨2 * Cb + 4 * (|Lam| + 1), min εb (1 / 2), by positivity, lt_min hεb (by norm_num), ?_⟩
  intro K₁ δ₀ ε Ω v A h hK₁ hδ₀ hδ₁ hε hεε
  have hε1 : ε ≤ 1 / 2 := hεε.trans (min_le_right _ _)
  set θ := K₁ * δ₀ * ε with hθdef
  have hθ : 0 ≤ θ := by positivity
  have hb := hbar K₁ δ₀ ε Ω v A h hK₁ hδ₀ (by linarith) hε (hεε.trans (min_le_left _ _))
  set H := halfBall e (1 / 8) with hHdef
  have hHo : IsOpen H := halfBall_isOpen e _
  have hHc : Convex ℝ H := halfBall_convex e _
  have hHb : Bornology.IsBounded H := isBounded_halfBall e _
  have hGc : Continuous (dataG Ω v A θ) := continuous_dataG h.cont h.bdry_close
  obtain ⟨w, -, -, hwc, hwge, hwle, hwd, -⟩ := SmoothApproximation.exists_boundary_dirichlet hHo hHc
    (halfBall_nonempty he (by norm_num)) hHb hGc
  have hGP : ∀ z ∈ frontier H, |dataG Ω v A θ z - quadP A z| ≤ ε * Cb * ⟪z, e⟫ := by
    intro z hz
    obtain ⟨hz8, hz0⟩ := mem_closure_halfBall (frontier_subset_closure hz)
    refine abs_dataG_sub_quadP_le hθ (by positivity) fun hzΩ => ?_
    have := hb z hzΩ (by linarith)
    calc _ ≤ _ := this
      _ = θ + ε * Cb * ⟪z, e⟫ := by rw [hθdef]; ring
  have hwP := abs_sub_quadP_le_of_bdry hHo hHc hHb hwc hwge hwle hwd h.quad hlam.le hGP
  refine ⟨w, hwc, hwge, hwle, fun x hx => (hwP x hx).trans ?_, ?_⟩
  · have hx0 : 0 ≤ ⟪x, e⟫ := le_of_lt hx.2
    have : Cb ≤ 2 * Cb + 4 * (|Lam| + 1) := by linarith [abs_nonneg Lam]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hε.le) hx0
  -- (7.10)
  set U := Ω ∩ H with hUdef
  have hUo : IsOpen U := h.isOpen.inter hHo
  have hUc : Convex ℝ U := h.convex.inter hHc
  have hUb : Bornology.IsBounded U := hHb.subset inter_subset_right
  have hclU : ∀ z ∈ closure U, z ∈ closure Ω ∧ ‖z‖ ≤ 1 / 8 ∧ 0 ≤ ⟪z, e⟫ := fun z hz =>
    ⟨closure_mono inter_subset_left hz, mem_closure_halfBall (closure_mono inter_subset_right hz)⟩
  have hclU1 : closure U ⊆ closure Ω ∩ ball 0 1 := fun z hz =>
    ⟨(hclU z hz).1, mem_ball_zero_iff.2 (by linarith [(hclU z hz).2.1])⟩
  have hU1 : U ⊆ Ω ∩ ball 0 1 := fun z hz => ⟨hz.1, (hclU1 (subset_closure hz)).2⟩
  have hM : ∀ x ∈ closure U, |v x| ≤ |Lam| + 1 := by
    intro x hx
    have h1 := h.close x (hclU1 hx)
    have h2 := quadP_ge h.quad x
    have h3 := quadP_le h.quad x
    have h4 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [(hclU x hx).2.1, norm_nonneg x]
    have h5 : Lam / 2 * ‖x‖ ^ 2 ≤ |Lam| := by
      nlinarith [le_abs_self Lam, abs_nonneg Lam, sq_nonneg ‖x‖]
    have h6 : 0 ≤ lam / 2 * ‖x‖ ^ 2 := by positivity
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2, abs_nonneg Lam]
  have hbd : ∀ z ∈ frontier U, ((v z - (K₁ + 2 * Cb) * δ₀ * ε : ℝ) : EReal) ≤ bdryValue U w z ∧
      bdryValue U w z ≤ ((v z + (K₁ + 2 * Cb) * δ₀ * ε : ℝ) : EReal) := by
    intro z hz
    have hzU := frontier_subset_closure hz
    obtain ⟨hzΩ, hz8, hz0⟩ := hclU z hzU
    by_cases hzf : z ∈ frontier Ω
    · have hzB : z ∈ frontier Ω ∩ ball 0 1 := ⟨hzf, (hclU1 hzU).2⟩
      have hfl := h.bdry_flat z hzB
      have hcl := h.bdry_close z hzB
      rw [abs_le] at hcl
      have sq := bdryValue_mem_of_abs_le (U := U) (s := ε * Cb) (fun x hx => hwP x hx.2) hzU
      have hkey : ε * Cb * ⟪z, e⟫ ≤ 2 * Cb * δ₀ * ε := by
        have h1 : ε * Cb * ⟪z, e⟫ ≤ ε * Cb * (2 * δ₀ * ε) :=
          mul_le_mul_of_nonneg_left hfl (by positivity)
        have h2 : 0 ≤ 2 * Cb * δ₀ * ε := by positivity
        nlinarith
      constructor
      · refine le_trans (EReal.coe_le_coe_iff.2 ?_) sq.1
        linarith [hcl.2]
      · refine sq.2.trans (EReal.coe_le_coe_iff.2 ?_)
        linarith [hcl.1]
    · have hzΩ' : z ∈ Ω := by
        by_contra hc
        exact hzf ⟨hzΩ, by rwa [h.isOpen.interior_eq]⟩
      have hzH : z ∈ frontier H := by
        rcases frontier_inter_subset Ω H hz with h' | h'
        · exact absurd h'.1 hzf
        · exact h'.2
      have hzR : ‖z‖ = 1 / 8 := by
        refine le_antisymm hz8 (not_lt.1 fun hlt => ?_)
        have hzin : z ∈ H := ⟨mem_ball_zero_iff.2 hlt, h.pos z hzΩ'⟩
        exact hzH.2 (by rwa [hHo.interior_eq])
      have hge1 := (data_le_bdryValue_of_sphere hwd hGc (R := 1 / 8) (by norm_num)
        (halfBall_subset_closedBall e _) hzH hzR).trans (bdryValue_anti_set (inter_subset_right : U ⊆ H) w z)
      have hle1 := bdryValue_sub_le_data hwd hHo hHc hwc hUo hUc inter_subset_right hzU hzH
      have hGv := abs_dataG_sub_le (A := A) hθ hzΩ hz8 (v := v)
      rw [abs_le] at hGv
      have hθκ : θ ≤ (K₁ + 2 * Cb) * δ₀ * ε := by
        rw [hθdef]; nlinarith [mul_nonneg (mul_nonneg hCb.le hδ₀) hε.le]
      constructor
      · refine le_trans (EReal.coe_le_coe_iff.2 ?_) hge1
        linarith [hGv.1]
      · refine hle1.trans (EReal.coe_le_coe_iff.2 ?_)
        linarith [hGv.2]
  have hres := abs_sub_le_of_bdry_close hUo hUc hUb (h.convexOn.subset inter_subset_left hUc)
    (h.cont.mono hclU1) (d := δ₀ * ε) (by positivity) (by nlinarith) hM
    (h.ge.mono hUo hU1) (h.le.mono hUo hU1) (hwc.subset inter_subset_right hUc)
    (hwge.mono hUo inter_subset_right) (hwle.mono hUo inter_subset_right) hbd
  intro x hx
  refine (hres x hx).trans (le_of_eq ?_)
  ring

end MongeAmpere.BoundaryPointwise

end
