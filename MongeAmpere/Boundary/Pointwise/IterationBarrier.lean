/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.RankOneDeterminant
public import MongeAmpere.Boundary.Viscosity.DiscontinuousComparison
public import MongeAmpere.Viscosity.ClassicalSolution
import Mathlib.Topology.Order.OrderClosed

/-!
# The barrier step of Savin's Lemma 7.6

Source: Savin, arXiv 1101.5436, Lemma 7.6, p. 34: with `v = (ũ - l_m)(r x)/r²` and
`ε = ε₀ r^α`, the properties (7.5)–(7.7) give, by comparison with barriers `φ_y`,
`|v - P_m| ≤ ε (C₁δ₀ + C x_n)` near `0`.

`StepData` collects (7.5)–(7.7) at scale `1` (constant right-hand sides `1 ± δ₀ε`, Savin's
`|det D²v - 1| ≤ δ₀ε`, in the viscosity sense; `v` continuous up to `∂Ω`).

**Deviation (barrier).** Savin's radial barrier `c(β)(4^β - |x|^{-β})` is replaced by the
quadratic barrier `Φ_ŷ(x) = b P(x - ŷ) + (a/4) x_n - (a/2) x_n²` centred at the face point
`ŷ = x - x_n e`, on `Ω ∩ B_{1/2}(ŷ)`. Then `P ± ε(K₁δ₀ + Φ)` are quadratic polynomials with Hessian
`(1 ± bε)A ∓ aε e⊗e`, and `exists_det_rankOne_bounds` gives `det ≤ 1 - ε`, resp. `≥ 1 + ε`
(Savin's `Tr A D²φ ≤ -η₀ < 0` in the form needed). The conclusion is Savin's
`v ≤ P_m + ε(C₁δ₀ + C x_n)` and its mirror.

* `barPhi`, `barUp_eq`, `barLow_eq`: the barrier and its quadratic form;
* `abs_sub_le_of_stepData` (Savin p. 34–35): `|v - P| ≤ ε (K₁δ₀ + C x_n)` on `Ω̄ ∩ B_{1/4}`.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryPointwise

open MongeAmpere MongeAmpere.BoundaryViscosity

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Savin's (7.5)–(7.7) at scale `1` (Lemma 7.6, p. 33–34), for the rescaled `v` on
`Ω = Ω_v`: `Ω ⊆ {x_n > 0}` open convex, `v` convex, continuous on `Ω̄ ∩ B₁`,
`1 - δ₀ε ≤ det D²v ≤ 1 + δ₀ε` in `Ω ∩ B₁` (viscosity), `|v - P| ≤ ε` on `Ω̄ ∩ B₁` (7.5),
`x_n ≤ 2δ₀ε` (7.6) and `|v - P| ≤ K₁δ₀ε` (7.7) on `∂Ω ∩ B₁`. -/
structure StepData (e : E) (lam Lam K₁ δ₀ ε : ℝ) (Ω : Set E) (v : E → ℝ) (A : E →L[ℝ] E) :
    Prop where
  isOpen : IsOpen Ω
  convex : Convex ℝ Ω
  pos : ∀ x ∈ Ω, 0 < ⟪x, e⟫
  quad : QuadClass lam Lam A
  convexOn : ConvexOn ℝ Ω v
  cont : ContinuousOn v (closure Ω ∩ ball 0 1)
  ge : DetHessianGE (Ω ∩ ball 0 1) v (1 - δ₀ * ε)
  le : DetHessianLE (Ω ∩ ball 0 1) v (1 + δ₀ * ε)
  close : ∀ x ∈ closure Ω ∩ ball 0 1, |v x - quadP A x| ≤ ε
  bdry_flat : ∀ x ∈ frontier Ω ∩ ball 0 1, ⟪x, e⟫ ≤ 2 * δ₀ * ε
  bdry_close : ∀ x ∈ frontier Ω ∩ ball 0 1, |v x - quadP A x| ≤ K₁ * δ₀ * ε

/-- Points of `Ω̄` have `x_n ≥ 0`. -/
theorem StepData.inner_nonneg_of_mem_closure {e : E} {lam Lam K₁ δ₀ ε : ℝ} {Ω : Set E}
    {v : E → ℝ} {A : E →L[ℝ] E} (h : StepData e lam Lam K₁ δ₀ ε Ω v A) {x : E}
    (hx : x ∈ closure Ω) : 0 ≤ ⟪x, e⟫ := by
  have hc : IsClosed {x : E | 0 ≤ ⟪x, e⟫} := isClosed_le continuous_const (by fun_prop)
  exact closure_minimal (fun y hy => (h.pos y hy).le) hc hx

/-! ### The barrier -/

/-- Savin's barrier, quadratic version: `Φ_y(x) = b P(x - y) + (a/4) x_n - (a/2) x_n²`. -/
@[expose] noncomputable def barPhi (A : E →L[ℝ] E) (e y : E) (b a : ℝ) (x : E) : ℝ :=
  b * quadP A (x - y) + a / 4 * ⟪x, e⟫ - a / 2 * ⟪x, e⟫ ^ 2

theorem barUp_eq {A : E →L[ℝ] E} (hA : IsSymmOp A) (e y : E) (b a ε c : ℝ) (x : E) :
    quadP A x + ε * (c + barPhi A e y b a x) =
      quadP ((1 + b * ε) • A - (a * ε) • eProj e) x + ⟪ε • ((a / 4) • e - b • A y), x⟫ +
        ε * (c + b * quadP A y) := by
  rw [barPhi, quadP_sub hA, quadP_sub_op, quadP_smul, quadP_smul, quadP_eProj]
  simp only [real_inner_smul_left, inner_sub_left]
  rw [real_inner_comm x e]
  ring

theorem barLow_eq {A : E →L[ℝ] E} (hA : IsSymmOp A) (e y : E) (b a ε c : ℝ) (x : E) :
    quadP A x - ε * (c + barPhi A e y b a x) =
      quadP ((1 - b * ε) • A + (a * ε) • eProj e) x + ⟪(-ε) • ((a / 4) • e - b • A y), x⟫ +
        -(ε * (c + b * quadP A y)) := by
  rw [barPhi, quadP_sub hA, quadP_add, quadP_smul, quadP_smul, quadP_eProj]
  simp only [real_inner_smul_left, inner_sub_left]
  rw [real_inner_comm x e]
  ring

theorem continuous_barPhi (A : E →L[ℝ] E) (e y : E) (b a : ℝ) : Continuous (barPhi A e y b a) := by
  unfold barPhi
  have := continuous_quadP A
  fun_prop

/-- `Φ ≥ b P(x - y) ≥ 0` for `0 ≤ x_n ≤ 1/2`. -/
theorem barPhi_ge {A : E →L[ℝ] E} {lam Lam : ℝ} (hA : QuadClass lam Lam A) {e y x : E} {b a : ℝ}
    (ha : 0 ≤ a) (hx0 : 0 ≤ ⟪x, e⟫) (hx1 : ⟪x, e⟫ ≤ 1 / 2) :
    b * quadP A (x - y) ≤ barPhi A e y b a x := by
  rw [barPhi]
  have : 0 ≤ a / 4 * ⟪x, e⟫ - a / 2 * ⟪x, e⟫ ^ 2 := by
    have : a / 4 * ⟪x, e⟫ - a / 2 * ⟪x, e⟫ ^ 2 = a / 2 * ⟪x, e⟫ * (1 / 2 - ⟪x, e⟫) := by ring
    rw [this]; positivity
  linarith

theorem quadP_ge {A : E →L[ℝ] E} {lam Lam : ℝ} (hA : QuadClass lam Lam A) (x : E) :
    lam / 2 * ‖x‖ ^ 2 ≤ quadP A x := by
  rw [quadP_def]; linarith [hA.lower x]

theorem quadP_le {A : E →L[ℝ] E} {lam Lam : ℝ} (hA : QuadClass lam Lam A) (x : E) :
    quadP A x ≤ Lam / 2 * ‖x‖ ^ 2 := by
  rw [quadP_def]; linarith [hA.upper x]

/-- On the normal line through a face point: `Φ_y(y + t e) ≤ ((b Lam + a)/4) t` for
`0 ≤ t ≤ 1/2`. -/
theorem barPhi_normal_le {A : E →L[ℝ] E} {lam Lam : ℝ} (hA : QuadClass lam Lam A) {e y : E}
    (he : ‖e‖ = 1) (hy : ⟪y, e⟫ = 0) {b a t : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hLam : 0 ≤ Lam)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) : barPhi A e y b a (y + t • e) ≤ (b * Lam + a) / 4 * t := by
  rw [barPhi, add_sub_cancel_left]
  have hq : quadP A (t • e) ≤ Lam / 2 * t ^ 2 := by
    have := quadP_le hA (t • e); rwa [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs] at this
  have hin : ⟪y + t • e, e⟫ = t := by
    rw [inner_add_left, hy, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  rw [hin]
  have h1 : b * quadP A (t • e) ≤ b * (Lam / 2 * t ^ 2) := mul_le_mul_of_nonneg_left hq hb
  have h2 : b * (Lam / 2 * t ^ 2) ≤ b * Lam / 4 * t := by
    have : t ^ 2 ≤ t / 2 := by nlinarith
    have : 0 ≤ b * Lam := mul_nonneg hb hLam
    nlinarith
  nlinarith [sq_nonneg t]

/-! ### Quadratic polynomials as viscosity sub/supersolutions -/

theorem convexOn_quadP_add {H : E →L[ℝ] E} (hH : IsSymmOp H) (hpos : ∀ v, 0 ≤ ⟪H v, v⟫)
    (p : E) (c : ℝ) {U : Set E} (hUc : Convex ℝ U) :
    ConvexOn ℝ U (fun z => quadP H z + ⟪p, z⟫ + c) :=
  (convexOn_of_hessian_nonneg isOpen_univ convex_univ (contDiff_quadP_add H p c).contDiffOn
    fun z _ v => by rw [hessian_quadP_add hH]; exact hpos v).subset (subset_univ _) hUc

theorem detHessianLE_quadP_add {H : E →L[ℝ] E} (hH : IsSymmOp H) (p : E) (c : ℝ) {U : Set E}
    (hU : IsOpen U) {Λ : ℝ} (hdet : H.det ≤ Λ) :
    DetHessianLE U (fun z => quadP H z + ⟪p, z⟫ + c) Λ :=
  MongeAmpere.detHessianLE_of_classical hU (contDiff_quadP_add H p c).contDiffOn
    fun z _ => by rw [hessian_quadP_add hH]; exact hdet

theorem detHessianGE_quadP_add {H : E →L[ℝ] E} (hH : IsSymmOp H) (hpos : ∀ v, 0 ≤ ⟪H v, v⟫)
    (p : E) (c : ℝ) {U : Set E} (hU : IsOpen U) (hUc : Convex ℝ U) {lam : ℝ}
    (hdet : lam ≤ H.det) : DetHessianGE U (fun z => quadP H z + ⟪p, z⟫ + c) lam :=
  MongeAmpere.detHessianGE_of_classical hU (contDiff_quadP_add H p c).contDiffOn
    (convexOn_quadP_add hH hpos p c hUc) fun z _ => by rw [hessian_quadP_add hH]; exact hdet

theorem continuous_quadP_add (H : E →L[ℝ] E) (p : E) (c : ℝ) :
    Continuous (fun z => quadP H z + ⟪p, z⟫ + c) :=
  (contDiff_quadP_add H p c (k := 0)).continuous

/-! ### Comparison with the barriers -/

/-- `x_n ≤ |x - y|` for a face point `y`. -/
theorem inner_le_dist {e : E} (he : ‖e‖ = 1) {y z : E} (hy : ⟪y, e⟫ = 0) :
    ⟪z, e⟫ ≤ ‖z - y‖ := by
  have : ⟪z, e⟫ = ⟪z - y, e⟫ := by rw [inner_sub_left, hy, sub_zero]
  rw [this]
  exact (real_inner_le_norm _ _).trans (by rw [he, mul_one])

/-- **Savin p. 34, barrier comparison** at a face point `y` (`y_n = 0`, `|y| < 1/2`): on
`Ω̄ ∩ B_{1/2}(y)`, `P - ε(K₁δ₀ + Φ_y) ≤ v ≤ P + ε(K₁δ₀ + Φ_y)`, provided the rank-one bounds
hold at `ε` with `b = 8/lam`. -/
theorem barrier_compare [NeZero n] {e : E} (he : ‖e‖ = 1) {lam Lam K₁ δ₀ ε a : ℝ} {Ω : Set E}
    {v : E → ℝ} {A : E →L[ℝ] E} (h : StepData e lam Lam K₁ δ₀ ε Ω v A) (hlam : 0 < lam)
    (hK₁ : 0 ≤ K₁) (hδ₀ : 0 ≤ δ₀) (hδ₁ : δ₀ ≤ 1) (hε : 0 < ε) (hε1 : ε < 1) (ha : 0 ≤ a)
    (hlow : 1 + ε ≤ ((1 - 8 / lam * ε) • A + (a * ε) • eProj e).det)
    (hlowF : ∀ ξ : E, 0 ≤ ⟪((1 - 8 / lam * ε) • A + (a * ε) • eProj e) ξ, ξ⟫)
    (hup : ((1 + 8 / lam * ε) • A - (a * ε) • eProj e).det ≤ 1 - ε)
    (hupF : ∀ ξ : E, 0 ≤ ⟪((1 + 8 / lam * ε) • A - (a * ε) • eProj e) ξ, ξ⟫)
    {y : E} (hy0 : ⟪y, e⟫ = 0) (hy : ‖y‖ < 1 / 2) :
    ∀ z ∈ closure Ω ∩ ball y (1 / 2),
      quadP A z - ε * (K₁ * δ₀ + barPhi A e y (8 / lam) a z) ≤ v z ∧
      v z ≤ quadP A z + ε * (K₁ * δ₀ + barPhi A e y (8 / lam) a z) := by
  have hsA := h.quad.symm
  have hb0 : 0 ≤ 8 / lam := by positivity
  set D := Ω ∩ ball y (1 / 2) with hD
  have hDo : IsOpen D := h.isOpen.inter isOpen_ball
  have hDc : Convex ℝ D := h.convex.inter (convex_ball _ _)
  have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_right
  have hnorm : ∀ z ∈ closedBall y (1 / 2), ‖z‖ < 1 := fun z hz => by
    have := norm_le_norm_add_norm_sub' z y
    rw [mem_closedBall, dist_eq_norm] at hz
    linarith
  have hclB : ∀ z ∈ closure D, z ∈ closedBall y (1 / 2) := fun z hz => by
    have := closure_mono (inter_subset_right (s := Ω) (t := ball y (1 / 2))) hz
    rwa [closure_ball y (by norm_num)] at this
  have hclD : closure D ⊆ closure Ω ∩ ball 0 1 := fun z hz =>
    ⟨closure_mono (inter_subset_left (s := Ω) (t := ball y (1 / 2))) hz,
      mem_ball_zero_iff.2 (hnorm z (hclB z hz))⟩
  have hDsub : D ⊆ Ω ∩ ball 0 1 := fun z hz => ⟨hz.1, (hclD (subset_closure hz)).2⟩
  have hvc : ContinuousOn v (closure D) := h.cont.mono hclD
  -- `Φ ≥ b P(z - y) ≥ 0` on `D̄`
  have hΦ : ∀ z ∈ closure D, 8 / lam * quadP A (z - y) ≤ barPhi A e y (8 / lam) a z := by
    intro z hz
    refine barPhi_ge h.quad ha (h.inner_nonneg_of_mem_closure (hclD hz).1) ?_
    have h1 := inner_le_dist he (z := z) hy0
    have h2 := hclB z hz
    rw [mem_closedBall, dist_eq_norm] at h2
    linarith
  have hPq : ∀ z, 0 ≤ 8 / lam * quadP A (z - y) := fun z =>
    mul_nonneg hb0 (le_trans (by positivity) (quadP_ge h.quad _))
  -- boundary inequality
  have hbd : ∀ z ∈ frontier D, |v z - quadP A z| ≤ ε * (K₁ * δ₀ + barPhi A e y (8 / lam) a z) := by
    intro z hz
    have hzD : z ∈ closure D := frontier_subset_closure hz
    have hΦz := hΦ z hzD
    rcases frontier_inter_subset Ω (ball y (1 / 2)) hz with hz' | hz'
    · have h1 := h.bdry_close z ⟨hz'.1, (hclD hzD).2⟩
      have h2 : 0 ≤ barPhi A e y (8 / lam) a z := (hPq z).trans hΦz
      have : K₁ * δ₀ * ε ≤ ε * (K₁ * δ₀ + barPhi A e y (8 / lam) a z) := by nlinarith
      linarith
    · have h1 := h.close z (hclD hzD)
      have hz2 := hz'.2
      rw [frontier_ball y (by norm_num), mem_sphere, dist_eq_norm] at hz2
      have h3 : 1 ≤ 8 / lam * quadP A (z - y) := by
        have := quadP_ge h.quad (z - y)
        rw [hz2] at this
        have e1 : 8 / lam * (lam / 2 * (1 / 2) ^ 2) = 1 := by field_simp; norm_num
        calc (1 : ℝ) = 8 / lam * (lam / 2 * (1 / 2) ^ 2) := e1.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left this hb0
      have : ε ≤ ε * (K₁ * δ₀ + barPhi A e y (8 / lam) a z) := by
        have : 1 ≤ K₁ * δ₀ + barPhi A e y (8 / lam) a z := by nlinarith [mul_nonneg hK₁ hδ₀]
        nlinarith
      linarith
  -- the barriers as quadratic polynomials
  set c₀ := K₁ * δ₀ with hc₀
  have hsUp := (hsA.smul (1 + 8 / lam * ε)).sub ((isSymmOp_eProj e).smul (a * ε))
  have hsLow := (hsA.smul (1 - 8 / lam * ε)).add ((isSymmOp_eProj e).smul (a * ε))
  have hUp : (fun z => quadP A z + ε * (c₀ + barPhi A e y (8 / lam) a z)) =
      fun z => quadP ((1 + 8 / lam * ε) • A - (a * ε) • eProj e) z +
        ⟪ε • ((a / 4) • e - (8 / lam) • A y), z⟫ + ε * (c₀ + 8 / lam * quadP A y) :=
    funext fun z => barUp_eq hsA e y _ a ε c₀ z
  have hLow : (fun z => quadP A z - ε * (c₀ + barPhi A e y (8 / lam) a z)) =
      fun z => quadP ((1 - 8 / lam * ε) • A + (a * ε) • eProj e) z +
        ⟪(-ε) • ((a / 4) • e - (8 / lam) • A y), z⟫ + -(ε * (c₀ + 8 / lam * quadP A y)) :=
    funext fun z => barLow_eq hsA e y _ a ε c₀ z
  have hcUp : Continuous fun z => quadP A z + ε * (c₀ + barPhi A e y (8 / lam) a z) := by
    rw [hUp]; exact continuous_quadP_add _ _ _
  have hcLow : Continuous fun z => quadP A z - ε * (c₀ + barPhi A e y (8 / lam) a z) := by
    rw [hLow]; exact continuous_quadP_add _ _ _
  -- upper comparison
  have hup' : ∀ z ∈ D, v z ≤ quadP A z + ε * (c₀ + barPhi A e y (8 / lam) a z) := by
    have hLE : DetHessianLE D (fun z => quadP A z + ε * (c₀ + barPhi A e y (8 / lam) a z))
        (1 - ε) := by
      rw [hUp]; exact detHessianLE_quadP_add hsUp _ _ hDo hup
    have hcv : ConvexOn ℝ D (fun z => quadP A z + ε * (c₀ + barPhi A e y (8 / lam) a z)) := by
      rw [hUp]; exact convexOn_quadP_add hsUp hupF _ _ hDc
    refine le_of_detHessianGE_of_detHessianLE hDo hDc hDb (h.convexOn.subset
      (fun z hz => hz.1) hDc) hcv (by nlinarith) (by nlinarith) (h.ge.mono hDo hDsub) hLE
      (bdryLE_of_continuousOn_of_le hvc hcUp.continuousOn fun z hz => ?_)
    have := hbd z hz
    rw [abs_le] at this
    linarith [this.2]
  have hlow' : ∀ z ∈ D, quadP A z - ε * (c₀ + barPhi A e y (8 / lam) a z) ≤ v z := by
    have hGE : DetHessianGE D (fun z => quadP A z - ε * (c₀ + barPhi A e y (8 / lam) a z))
        (1 + ε) := by
      rw [hLow]; exact detHessianGE_quadP_add hsLow hlowF _ _ hDo hDc hlow
    have hcv : ConvexOn ℝ D (fun z => quadP A z - ε * (c₀ + barPhi A e y (8 / lam) a z)) := by
      rw [hLow]; exact convexOn_quadP_add hsLow hlowF _ _ hDc
    refine le_of_detHessianGE_of_detHessianLE hDo hDc hDb hcv (h.convexOn.subset
      (fun z hz => hz.1) hDc) (by linarith) (by nlinarith) hGE (h.le.mono hDo hDsub)
      (bdryLE_of_continuousOn_of_le hcLow.continuousOn hvc fun z hz => ?_)
    have := hbd z hz
    rw [abs_le] at this
    linarith [this.1]
  intro z hz
  have hzD : z ∈ closure D := by
    have := isOpen_ball.inter_closure ⟨hz.2, hz.1⟩
    rwa [inter_comm] at this
  exact ⟨le_on_closure hlow' hcLow.continuousOn hvc hzD,
    le_on_closure hup' hvc hcUp.continuousOn hzD⟩

/-- **Savin p. 34–35**: there are `C, ε₂ > 0` (depending on `n, lam, Lam`) such that under
`StepData` with `0 ≤ δ₀ ≤ 1`, `0 < ε ≤ ε₂`, `|v - P| ≤ ε (K₁δ₀ + C x_n)` on `Ω̄ ∩ B_{1/4}`. -/
theorem exists_barrier_bound [NeZero n] {e : E} (he : ‖e‖ = 1) {lam Lam : ℝ} (hlam : 0 < lam) :
    ∃ C ε₂ : ℝ, 0 < C ∧ 0 < ε₂ ∧ ∀ (K₁ δ₀ ε : ℝ) (Ω : Set E) (v : E → ℝ) (A : E →L[ℝ] E),
      StepData e lam Lam K₁ δ₀ ε Ω v A → 0 ≤ K₁ → 0 ≤ δ₀ → δ₀ ≤ 1 → 0 < ε → ε ≤ ε₂ →
      ∀ x ∈ closure Ω, ‖x‖ < 1 / 4 → |v x - quadP A x| ≤ ε * (K₁ * δ₀ + C * ⟪x, e⟫) := by
  obtain ⟨a, ε₁, ha, hε₁, hdet⟩ := exists_det_rankOne_bounds he hlam (Lam := Lam)
    (b := 8 / lam) (by positivity)
  refine ⟨(8 / lam * |Lam| + a) / 4 + 1, min ε₁ (1 / 2), by positivity,
    lt_min hε₁ (by norm_num), ?_⟩
  intro K₁ δ₀ ε Ω v A h hK₁ hδ₀ hδ₁ hε hεε₂ x hx hx4
  have hLam : 0 ≤ Lam := by
    have h1 := h.quad.lower e; have h2 := h.quad.upper e
    rw [he] at h1 h2; nlinarith
  obtain ⟨hlow, hlowF, hup, hupF⟩ := hdet A h.quad ε hε.le (hεε₂.trans (min_le_left _ _))
  have hε1 : ε < 1 := by linarith [min_le_right ε₁ (1 / 2 : ℝ), hεε₂]
  set t := ⟪x, e⟫ with ht
  have ht0 : 0 ≤ t := h.inner_nonneg_of_mem_closure hx
  set y := x - t • e with hy
  have hy0 : ⟪y, e⟫ = 0 := by
    rw [hy, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  have hxy : x = y + t • e := by rw [hy]; abel
  have hty : ‖x - y‖ = t := by
    rw [hy, sub_sub_cancel, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0]
  have ht4 : t < 1 / 4 := by
    have := inner_le_dist he (z := x) (y := 0) (by simp)
    rw [sub_zero] at this; linarith
  have hy4 : ‖y‖ < 1 / 2 := by
    have := norm_sub_le x (t • e)
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg ht0] at this
    rw [hy]; linarith
  have hxB : x ∈ ball y (1 / 2) := by
    rw [mem_ball, dist_eq_norm, hty]; linarith
  have key := barrier_compare he h hlam hK₁ hδ₀ hδ₁ hε hε1 ha.le hlow
    (fun ξ => le_trans (by positivity) (hlowF ξ)) hup (fun ξ => le_trans (by positivity) (hupF ξ))
    hy0 hy4 x ⟨hx, hxB⟩
  have hΦ : barPhi A e y (8 / lam) a x ≤ ((8 / lam * |Lam| + a) / 4 + 1) * t := by
    have h1 := barPhi_normal_le h.quad he hy0 (b := 8 / lam) (by positivity) ha.le hLam ht0
      (by linarith)
    rw [← hxy] at h1
    refine h1.trans ?_
    rw [abs_of_nonneg hLam]
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith [key.1, key.2]

end MongeAmpere.BoundaryPointwise

end
