/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.InteriorSchauderRhs
public import MongeAmpere.Elliptic.LinearDirichlet.C2AlphaComposition
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The interior Schauder estimate on `B_r(x₀)`

Rescaled form of `exists_hasC2AlphaBound_of_nondivergence_rhs` (step L5a of
the linear Schauder theory, `Elliptic/LinearDirichlet/InteriorSchauderRhs.lean`). With
`Ψ y = x₀ + r y` (`0 < r ≤ 1`), `g ∘ Ψ` solves `(a ∘ Ψ) : D²(g ∘ Ψ) = r² f ∘ Ψ` on `B_{3/4}`; the
Hölder seminorm of `a ∘ Ψ` is `r^β [a]_β ≤ [a]_β` and that of `r² f ∘ Ψ` is `r^{2+β} [f]_β`. Undoing
the scaling gives the weighted estimate on `B_{r/2}(x₀)`.

## Main results

* `fderiv_comp_affine`, `fderiv_fderiv_comp_affine`: derivatives of `y ↦ g (x₀ + r • y)`.
* `exists_hasC2AlphaBound_of_nondivergence_rhs_ball`: the rescaled interior estimate.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

theorem hasFDerivAt_affine (x₀ : E n) (r : ℝ) (y : E n) :
    HasFDerivAt (fun y : E n => x₀ + r • y) (r • ContinuousLinearMap.id ℝ (E n)) y :=
  ((hasFDerivAt_id y).const_smul r).const_add x₀

/-- `‖c • A‖ = ‖c‖ ‖A‖` for bilinear maps (instance search does not find `NormSMulClass`). -/
theorem norm_smul_bilin (c : ℝ) (A : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) : ‖c • A‖ = ‖c‖ * ‖A‖ :=
  @norm_smul _ _ _ _ _ NormedSpace.toNormSMulClass c A

theorem fderiv_fderiv_affine (x₀ : E n) (r : ℝ) (y : E n) :
    fderiv ℝ (fderiv ℝ (fun y : E n => x₀ + r • y)) y = 0 := by
  rw [show fderiv ℝ (fun y : E n => x₀ + r • y) = fun _ => r • ContinuousLinearMap.id ℝ (E n)
    from funext fun y => (hasFDerivAt_affine x₀ r y).fderiv]
  exact fderiv_const_apply _

/-- First derivative of `y ↦ g (x₀ + r • y)`. -/
theorem fderiv_comp_affine {g : (E n) → ℝ} (x₀ : E n) (r : ℝ) {y : E n}
    (hg : DifferentiableAt ℝ g (x₀ + r • y)) :
    fderiv ℝ (fun y => g (x₀ + r • y)) y = r • fderiv ℝ g (x₀ + r • y) := by
  have h : HasFDerivAt (fun y => g (x₀ + r • y)) _ y :=
    hg.hasFDerivAt.comp y (hasFDerivAt_affine x₀ r y)
  rw [h.fderiv]
  ext v
  simp

/-- Second derivative of `y ↦ g (x₀ + r • y)`. -/
theorem fderiv_fderiv_comp_affine {U : Set (E n)} (hUo : IsOpen U) {g : (E n) → ℝ}
    (hg : ContDiffOn ℝ 2 g U) (x₀ : E n) (r : ℝ) {y : E n} (hy : x₀ + r • y ∈ U) :
    fderiv ℝ (fderiv ℝ (fun y => g (x₀ + r • y))) y =
      (r ^ 2) • fderiv ℝ (fderiv ℝ g) (x₀ + r • y) := by
  have hcont : Continuous (fun y : E n => x₀ + r • y) := by fun_prop
  have hV : IsOpen ((fun y : E n => x₀ + r • y) ⁻¹' U) := hUo.preimage hcont
  have hd : ∀ x ∈ U, DifferentiableAt ℝ g x := fun x hx =>
    (hg.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hx)
  have hdd : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ g) x := fun x hx =>
    ((hg.fderiv_of_isOpen hUo (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hUo.mem_nhds hx)
  have heq : fderiv ℝ (fun y => g (x₀ + r • y)) =ᶠ[𝓝 y]
      fun z => r • fderiv ℝ g (x₀ + r • z) := by
    filter_upwards [hV.mem_nhds hy] with z hz
    exact fderiv_comp_affine x₀ r (hd _ hz)
  have h := ((hdd _ hy).hasFDerivAt.comp y (hasFDerivAt_affine x₀ r y)).const_smul r
  rw [(h.congr_of_eventuallyEq heq).fderiv]
  ext v w
  simp [pow_two, mul_assoc]

theorem mem_ball_affine {x₀ y : E n} {r s : ℝ} (hr : 0 < r) (hy : y ∈ ball (0 : E n) s) :
    x₀ + r • y ∈ ball x₀ (s * r) := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
  rw [mem_ball, dist_zero_right] at hy
  nlinarith

theorem dist_affine (x₀ : E n) {r : ℝ} (hr : 0 ≤ r) (y z : E n) :
    dist (x₀ + r • y) (x₀ + r • z) = r * dist y z := by
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hr]

/-- `C²` on a ball from `C²` on every smaller concentric ball. -/
theorem contDiffOn_ball_of_forall_lt {g : (E n) → ℝ} {x₀ : E n} {R β : ℝ}
    (hreg : ∀ s : ℝ, s < R → ∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (ball x₀ s) g β C') :
    ContDiffOn ℝ 2 g (ball x₀ R) := by
  intro x hx
  obtain ⟨s, hs1, hs2⟩ := exists_between (mem_ball.1 hx)
  obtain ⟨C', hC'⟩ := hreg s hs2
  exact (hC'.2.1.contDiffAt (isOpen_ball.mem_nhds (mem_ball.2 hs1))).contDiffWithinAt

/-- **Rescaled interior Schauder estimate**: `a_ij D_ij g = f` on `B_{3r/4}(x₀)`, `0 < r ≤ 1`,
gives on `B_{r/2}(x₀)` the weighted bounds `|g|, r ‖Dg‖, r² ‖D²g‖, r^{2+β} [D²g]_β ≤
C (|g|_{0, B_{3r/4}(x₀)} + r^{2+β} [f]_{β, B_{3r/4}(x₀)})`, with `C` from
`exists_hasC2AlphaBound_of_nondivergence_rhs` (independent of `x₀`, `r`). -/
theorem exists_hasC2AlphaBound_of_nondivergence_rhs_ball [NeZero n] {β θ : ℝ}
    (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ : 0 < θ) :
    ∃ C : ℝ, ∀ (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (g f : (E n) → ℝ) (M Ff : ℝ)
      (x₀ : E n) (r : ℝ), 0 < r → r ≤ 1 →
      (∀ x ∈ ball x₀ (3 / 4 * r), (a x).IsSymm) →
      (∀ x ∈ ball x₀ (3 / 4 * r), ∀ ξ : E n,
          θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
            ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) →
      (∀ i j, ∀ x ∈ ball x₀ (3 / 4 * r), ∀ y ∈ ball x₀ (3 / 4 * r),
          ∀ z ∈ ball x₀ (3 / 4 * r), |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹) →
      (∀ s : ℝ, s < 3 / 4 * r →
        ∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (ball x₀ s) g β C') →
      (∀ x ∈ ball x₀ (3 / 4 * r),
        ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (stdE i) (stdE j) = f x) →
      (∀ p ∈ ball x₀ (3 / 4 * r), ∀ q ∈ ball x₀ (3 / 4 * r),
        |f p - f q| ≤ Ff * ‖p - q‖ ^ β) → 0 ≤ Ff →
      (∀ x ∈ ball x₀ (3 / 4 * r), |g x| ≤ M) →
      ∀ x ∈ ball x₀ (r / 2), ∀ y ∈ ball x₀ (r / 2),
        |g x| ≤ C * (M + r ^ 2 * r ^ β * Ff) ∧
        r * ‖fderiv ℝ g x‖ ≤ C * (M + r ^ 2 * r ^ β * Ff) ∧
        r ^ 2 * ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C * (M + r ^ 2 * r ^ β * Ff) ∧
        r ^ 2 * r ^ β * ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y‖ ≤
          C * (M + r ^ 2 * r ^ β * Ff) * dist x y ^ β := by
  obtain ⟨C, hC⟩ := exists_hasC2AlphaBound_of_nondivergence_rhs (n := n) hβ₀ hβ₁ hθ
  refine ⟨C, ?_⟩
  intro a g f M Ff x₀ r hr hr1 hsym hell h3 hreg heq hf hFf hM
  have hm : ∀ {y : E n}, y ∈ ball (0 : E n) (3 / 4) → x₀ + r • y ∈ ball x₀ (3 / 4 * r) :=
    fun hy => mem_ball_affine hr hy
  have hgc : ContDiffOn ℝ 2 g (ball x₀ (3 / 4 * r)) := contDiffOn_ball_of_forall_lt hreg
  have hrβ : r ^ β ≤ 1 := Real.rpow_le_one hr.le hr1 hβ₀.le
  have hΨc : ContDiff ℝ 2 (fun y : E n => x₀ + r • y) :=
    contDiff_const.add (contDiff_id.const_smul r)
  have hDΨ : ∀ y : E n, fderiv ℝ (fun y : E n => x₀ + r • y) y =
      r • ContinuousLinearMap.id ℝ (E n) := fun y => (hasFDerivAt_affine x₀ r y).fderiv
  have key := hC (fun y => a (x₀ + r • y)) (fun y => g (x₀ + r • y))
    (fun y => r ^ 2 * f (x₀ + r • y)) M (r ^ 2 * r ^ β * Ff)
    (fun y hy => hsym _ (hm hy)) (fun y hy ξ => hell _ (hm hy) ξ)
    (fun i j x hx y hy z hz => by
      refine le_trans ?_ (h3 i j _ (hm hx) _ (hm hy) _ (hm hz))
      refine add_le_add le_rfl ?_
      rw [dist_affine x₀ hr.le, Real.mul_rpow hr.le dist_nonneg]
      rcases (dist_nonneg (x := y) (y := z)).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow hβ₀.ne', mul_zero, div_zero]
      · exact div_le_div_of_nonneg_left (abs_nonneg _)
          (mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hpos _))
          (mul_le_of_le_one_left (Real.rpow_nonneg dist_nonneg _) hrβ))
    (fun s hs => by
      rcases le_or_gt s 0 with hs0 | hs0
      · refine ⟨0, isOpen_ball, ?_, ?_⟩ <;> simp [ball_eq_empty.2 hs0]
      obtain ⟨C', hC'⟩ := hreg (s * r) (by nlinarith)
      refine ⟨_, hasC2AlphaBound_comp (L := 1) (D := 2 * s) hβ₀ hβ₁.le isOpen_ball
        (convex_ball 0 s) (fun y hy z hz => ?_) hC' hΨc.contDiffOn
        (fun y hy => mem_ball_affine hr hy) (fun y _ => ?_) (fun y _ => ?_) (fun y _ z _ => ?_)⟩
      · rw [mem_ball] at hy hz
        linarith [dist_triangle y 0 z, dist_comm z (0 : E n)]
      · rw [hDΨ, norm_smul, Real.norm_of_nonneg hr.le]
        exact (mul_le_mul hr1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans
          (by norm_num)
      · rw [fderiv_fderiv_affine, ContinuousLinearMap.opNorm_zero]; exact zero_le_one
      · rw [fderiv_fderiv_affine, fderiv_fderiv_affine]
        refine (norm_sub_le (0 : (E n) →L[ℝ] (E n) →L[ℝ] E n) 0).trans ?_
        rw [ContinuousLinearMap.opNorm_zero, add_zero]
        positivity)
    (fun y hy => by
      rw [fderiv_fderiv_comp_affine isOpen_ball hgc x₀ r (hm hy), ← heq _ (hm hy),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [smul_apply, smul_eq_mul]
      ring)
    (fun p hp q hq => by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2)]
      have := hf _ (hm hp) _ (hm hq)
      rw [← dist_eq_norm, dist_affine x₀ hr.le, Real.mul_rpow hr.le dist_nonneg,
        dist_eq_norm] at this
      calc r ^ 2 * |f (x₀ + r • p) - f (x₀ + r • q)|
          ≤ r ^ 2 * (Ff * (r ^ β * ‖p - q‖ ^ β)) := by gcongr
        _ = r ^ 2 * r ^ β * Ff * ‖p - q‖ ^ β := by ring)
    (by positivity) (fun y hy => hM _ (hm hy))
  intro x hx y hy
  have hinv : ∀ z : E n, x₀ + r • (r⁻¹ • (z - x₀)) = z := fun z => by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have hmem : ∀ z ∈ ball x₀ (r / 2), r⁻¹ • (z - x₀) ∈ ball (0 : E n) (1 / 2) := fun z hz => by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      ← dist_eq_norm]
    rw [mem_ball] at hz
    rw [inv_mul_lt_iff₀ hr]
    linarith
  obtain ⟨k0, k1, k2, k3⟩ := key.2.2 _ (hmem x hx) _ (hmem y hy)
  have hxU : x₀ + r • (r⁻¹ • (x - x₀)) ∈ ball x₀ (3 / 4 * r) := by
    rw [hinv]; exact ball_subset_ball (by linarith) hx
  have hyU : x₀ + r • (r⁻¹ • (y - x₀)) ∈ ball x₀ (3 / 4 * r) := by
    rw [hinv]; exact ball_subset_ball (by linarith) hy
  rw [fderiv_fderiv_comp_affine isOpen_ball hgc x₀ r hxU,
    fderiv_fderiv_comp_affine isOpen_ball hgc x₀ r hyU, hinv, hinv] at k3
  rw [fderiv_fderiv_comp_affine isOpen_ball hgc x₀ r hxU, hinv] at k2
  rw [fderiv_comp_affine x₀ r ((hgc.differentiableOn (by norm_num)).differentiableAt
    (isOpen_ball.mem_nhds hxU)), hinv] at k1
  simp only [hinv] at k0
  rw [norm_smul, Real.norm_of_nonneg hr.le] at k1
  rw [norm_smul_bilin, Real.norm_of_nonneg (by positivity)] at k2
  rw [show ∀ c : ℝ, ∀ A B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ, ‖c • A - c • B‖ = ‖c • (A - B)‖ from
    fun c A B => congrArg norm (smul_sub c A B).symm, norm_smul_bilin,
    Real.norm_of_nonneg (by positivity), dist_eq_norm,
    ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
    Real.mul_rpow (inv_nonneg.2 hr.le) (norm_nonneg _), Real.inv_rpow hr.le] at k3
  refine ⟨k0, k1, k2, ?_⟩
  have hrb : 0 < r ^ β := Real.rpow_pos_of_pos hr _
  calc r ^ 2 * r ^ β * ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y‖
      = r ^ β * (r ^ 2 * ‖fderiv ℝ (fderiv ℝ g) x - fderiv ℝ (fderiv ℝ g) y‖) := by ring
    _ ≤ r ^ β * (C * (M + r ^ 2 * r ^ β * Ff) * ((r ^ β)⁻¹ * dist x y ^ β)) :=
        mul_le_mul_of_nonneg_left (by rw [dist_eq_norm x y]; exact k3) hrb.le
    _ = C * (M + r ^ 2 * r ^ β * Ff) * dist x y ^ β := by field_simp

end MongeAmpere

end
