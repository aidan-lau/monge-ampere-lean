/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Convex.BoundaryConvexEnvelope
public import MongeAmpere.Viscosity.StrictComparison
import MongeAmpere.StrictConvexity.BarrierHessian
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Barriers below a solution and the envelope at the boundary: Lemmas F, G, H

Lemma F (`lem:F`), Lemma G (`lem:G`) and Lemma H (`lem:H`) of §1.4.

An affine function is represented by a pair `(p, a)`, `x ↦ ⟪p, x⟫ + a`. The constants are
`κ = (2 * Lam) ^ (1 / n)` (Lemma F), `C₁ = Lam / 2 ^ (n + 2) + R ^ 2` (Lemma G; the source writes
`Λ 2^{-n-2} + R²`) and `C₂ = max (κ * R ^ 2 / 2) C₁` (Lemma H).

## Main results

* `MongeAmpere.affine_sub_le_of_detHessianLE`: Lemma F, the global lower barrier.
* `MongeAmpere.affine_sub_le_of_detHessianLE_of_slab`: Lemma G, the slab barrier.
* `MongeAmpere.convexEnvelope_le_add_of_detHessianLE`,
  `MongeAmpere.toReal_convexEnvelope_sub_le_of_detHessianLE`: Lemma H, the envelope is attained
  at the boundary.

Lemmas F and G do not use the convexity of the domain or of `u`, so those hypotheses of the
source are omitted (as for Lemma B in `MongeAmpere.Viscosity.StrictComparison`). The hypothesis
`0 < Lam` is the standing assumption of Definition 0.1 (`def:viscosity`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ}

/-! ### Lemma F -/

/-- Points of the closure of a subset of `ball 0 R` have norm at most `R`. -/
private theorem norm_le_of_mem_closure {Ω : Set (EuclideanSpace ℝ (Fin n))} {R : ℝ}
    (hΩR : Ω ⊆ ball 0 R) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ closure Ω) : ‖z‖ ≤ R :=
  mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall (closure_mono hΩR hz))

/-- **Lemma F** (`lem:F`), global lower barrier. Let `Ω ⊆ B_R` be open and `u`, continuous on
`closure Ω`, satisfy `det D²u ≤ Lam` in `Ω` in the viscosity sense. If the affine function
`x ↦ ⟪p, x⟫ + a` lies below `u` on `∂Ω`, then `u ≥ ⟪p, ·⟫ + a - κ R² / 2` on `Ω`, where
`κ = (2 Lam) ^ (1 / n)`. -/
theorem affine_sub_le_of_detHessianLE [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {R Lam : ℝ} (hΩ_open : IsOpen Ω)
    (hΩR : Ω ⊆ ball 0 R) (hu_cont : ContinuousOn u (closure Ω)) (hLam : 0 < Lam)
    (hLE : DetHessianLE Ω u Lam) {p : EuclideanSpace ℝ (Fin n)} {a : ℝ}
    (hL : ∀ z ∈ frontier Ω, ⟪p, z⟫ + a ≤ u z) :
    ∀ x ∈ Ω, ⟪p, x⟫ + a - (2 * Lam) ^ (1 / (n : ℝ)) * R ^ 2 / 2 ≤ u x := by
  have hn : n ≠ 0 := NeZero.ne n
  set κ : ℝ := (2 * Lam) ^ (1 / (n : ℝ)) with hκ
  have hκpos : 0 < κ := Real.rpow_pos_of_pos (by linarith) _
  have hκn : κ ^ n = 2 * Lam := by
    rw [hκ, one_div]
    exact Real.rpow_inv_natCast_pow (by linarith) hn
  have hqc : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) =>
      κ / 2 * ‖x - 0‖ ^ 2 + ⟪p, x⟫ + (a - κ * R ^ 2 / 2)) :=
    contDiff_quadratic κ (a - κ * R ^ 2 / 2) p 0
  have key := le_of_detHessianLE (u := u) (Lam := Lam) hΩ_open (isBounded_ball.subset hΩR)
    hu_cont hqc.continuous.continuousOn hqc.contDiffOn hLE
    (fun x _ v => by
      rw [hessian_quadratic]
      simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply, id_eq,
        real_inner_smul_left]
      exact mul_nonneg hκpos.le real_inner_self_nonneg)
    (fun x _ => by rw [det_hessian_quadratic, hκn]; linarith)
    (fun z hz => by
      have h1 := hL z hz
      have h2 : ‖z‖ ≤ R := norm_le_of_mem_closure hΩR (frontier_subset_closure hz)
      have h3 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z) h2 2
      simp only [sub_zero]
      nlinarith)
  intro x hx
  have := key x hx
  simp only [sub_zero] at this
  nlinarith [sq_nonneg ‖x‖]

/-! ### Lemma G -/

/-- The gradient of the slab barrier of Lemma G. -/
private theorem gradient_slab (κ k a s c : ℝ) (p e : EuclideanSpace ℝ (Fin n)) :
    gradient (fun x : EuclideanSpace ℝ (Fin n) =>
        κ * ‖x‖ ^ 2 + k * ((⟪e, x⟫ - a) * (⟪e, x⟫ - a - s)) + ⟪p, x⟫ + c) =
      fun x => (2 * κ) • x + (k * (2 * ⟪e, x⟫ - 2 * a - s)) • e + p := by
  funext y
  have he : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ⟪e, x⟫) (innerSL ℝ e) y :=
    (innerSL ℝ e).hasFDerivAt
  have h1 := ((((hasFDerivAt_id y).norm_sq.const_mul κ).add
    (((he.sub_const a).mul ((he.sub_const a).sub_const s)).const_mul k)).add
    (innerSL ℝ p).hasFDerivAt).add_const c
  refine ext_inner_right ℝ fun w => ?_
  have h2 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) =>
      κ * ‖x‖ ^ 2 + k * ((⟪e, x⟫ - a) * (⟪e, x⟫ - a - s)) + ⟪p, x⟫ + c) y = _ := h1.fderiv
  rw [inner_gradient_left, h2]
  simp [inner_add_left, real_inner_smul_left]
  ring

/-- The slab barrier of Lemma G is smooth. -/
private theorem contDiff_slab (κ k a s c : ℝ) (p e : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) =>
      κ * ‖x‖ ^ 2 + k * ((⟪e, x⟫ - a) * (⟪e, x⟫ - a - s)) + ⟪p, x⟫ + c) := by
  have he : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin n) => ⟪e, x⟫) :=
    contDiff_const.inner ℝ contDiff_id
  exact (((contDiff_const.mul (contDiff_id.norm_sq ℝ)).add
    (contDiff_const.mul ((he.sub contDiff_const).mul ((he.sub contDiff_const).sub
      contDiff_const)))).add (contDiff_const.inner ℝ contDiff_id)).add contDiff_const

/-- The Hessian of the slab barrier of Lemma G is `2κ I + 2k e ⊗ e`. -/
private theorem hessian_slab_apply (κ k a s c : ℝ) (p e x v : EuclideanSpace ℝ (Fin n)) :
    hessian (fun x : EuclideanSpace ℝ (Fin n) =>
        κ * ‖x‖ ^ 2 + k * ((⟪e, x⟫ - a) * (⟪e, x⟫ - a - s)) + ⟪p, x⟫ + c) x v =
      (2 * κ) • v + (2 * k * ⟪e, v⟫) • e := by
  have he : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ⟪e, x⟫) (innerSL ℝ e) x :=
    (innerSL ℝ e).hasFDerivAt
  have h1 := (((hasFDerivAt_id x).const_smul (2 * κ)).add
    (((((he.const_mul 2).sub_const (2 * a)).sub_const s).const_mul k).smul_const e)).add_const p
  rw [hessian_def, gradient_slab]
  have h2 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) =>
      (2 * κ) • x + (k * (2 * ⟪e, x⟫ - 2 * a - s)) • e + p) x = _ := h1.fderiv
  rw [h2]
  simp [mul_assoc, mul_left_comm]

/-- **Lemma G** (`lem:G`), slab barrier. Let `Ω' ⊆ B_R ∩ {a < x · e < a + s}` be open, with
`|e| = 1` and `s > 0`, and let `u`, continuous on `closure Ω'`, satisfy `det D²u ≤ Lam` in `Ω'` in
the viscosity sense. If the affine function `x ↦ ⟪p, x⟫ + b` lies below `u` on `∂Ω'`, then
`u ≥ ⟪p, ·⟫ + b - C₁ s ^ (2 / n)` on `Ω'`, where `C₁ = Lam / 2 ^ (n + 2) + R²`. -/
theorem affine_sub_le_of_detHessianLE_of_slab [NeZero n]
    {Ω' : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {R Lam a s : ℝ}
    {e : EuclideanSpace ℝ (Fin n)} (hΩ_open : IsOpen Ω') (hΩR : Ω' ⊆ ball 0 R)
    (hslab : ∀ x ∈ Ω', a < ⟪e, x⟫ ∧ ⟪e, x⟫ < a + s) (he : ‖e‖ = 1) (hs : 0 < s)
    (hu_cont : ContinuousOn u (closure Ω')) (hLam : 0 < Lam) (hLE : DetHessianLE Ω' u Lam)
    {p : EuclideanSpace ℝ (Fin n)} {b : ℝ} (hℓ : ∀ z ∈ frontier Ω', ⟪p, z⟫ + b ≤ u z) :
    ∀ x ∈ Ω', ⟪p, x⟫ + b - (Lam / 2 ^ (n + 2) + R ^ 2) * s ^ (2 / (n : ℝ)) ≤ u x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  set κ : ℝ := s ^ (2 / ((m + 1 : ℕ) : ℝ)) with hκ
  have hκpos : 0 < κ := Real.rpow_pos_of_pos hs _
  have hκn : κ ^ (m + 1) = s ^ 2 := by
    rw [hκ, ← Real.rpow_natCast, ← Real.rpow_mul hs.le, div_mul_cancel₀ _ (by positivity)]
    norm_num
  set k : ℝ := Lam / (2 * (2 * κ) ^ m) with hk
  have hkpos : 0 < k := by positivity
  have hk2 : 2 * k * (2 * κ) ^ m = Lam := by
    rw [hk]
    field_simp
  -- the slab conditions on the closure
  have hslab' : ∀ z ∈ closure Ω', a ≤ ⟪e, z⟫ ∧ ⟪e, z⟫ ≤ a + s := by
    have hc : Continuous fun z : EuclideanSpace ℝ (Fin (m + 1)) => ⟪e, z⟫ := by fun_prop
    have hcl : IsClosed {z : EuclideanSpace ℝ (Fin (m + 1)) | a ≤ ⟪e, z⟫ ∧ ⟪e, z⟫ ≤ a + s} :=
      (isClosed_le continuous_const hc).inter (isClosed_le hc continuous_const)
    have hsub : Ω' ⊆ {z : EuclideanSpace ℝ (Fin (m + 1)) | a ≤ ⟪e, z⟫ ∧ ⟪e, z⟫ ≤ a + s} :=
      fun x hx => ⟨(hslab x hx).1.le, (hslab x hx).2.le⟩
    exact fun z hz => closure_minimal hsub hcl hz
  have hqc := contDiff_slab κ k a s (b - κ * R ^ 2) p e
  have key := le_of_detHessianLE (u := u) (Lam := Lam) hΩ_open (isBounded_ball.subset hΩR)
    hu_cont hqc.continuous.continuousOn hqc.contDiffOn hLE
    (fun x _ v => by
      rw [hessian_slab_apply]
      simp only [inner_add_left, real_inner_smul_left]
      have h1 : 0 ≤ ⟪v, v⟫ := real_inner_self_nonneg
      have h2 : 0 ≤ 2 * k * ⟪e, v⟫ * ⟪e, v⟫ := by
        have := mul_nonneg hkpos.le (mul_self_nonneg ⟪e, v⟫)
        nlinarith
      nlinarith [mul_nonneg hκpos.le h1])
    (fun x _ => by
      rw [det_rankTwo (α := 2 * κ) (b := 0) (c := 2 * κ + 2 * k) (ν := e) (ξ := 0)
        (by positivity) he (by simp) _ (fun v => by
          rw [hessian_slab_apply]
          simp only [add_sub_cancel_left, smul_zero, add_zero, zero_mul, zero_smul, smul_smul]
          ring_nf)]
      have e1 : (2 * κ) ^ (m + 1) * ((2 * κ + 2 * k) / (2 * κ) - 0 ^ 2 * ‖(0 :
          EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 / (2 * κ) ^ 2) =
          (2 * κ) ^ (m + 1) + 2 * k * (2 * κ) ^ m := by
        field_simp
        ring
      rw [e1, hk2]
      have : 0 < (2 * κ) ^ (m + 1) := by positivity
      linarith)
    (fun z hz => by
      have h1 := hℓ z hz
      have hzc := frontier_subset_closure hz
      have h2 : ‖z‖ ≤ R := norm_le_of_mem_closure hΩR hzc
      have h3 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z) h2 2
      obtain ⟨h4, h5⟩ := hslab' z hzc
      have h6 : (⟪e, z⟫ - a) * (⟪e, z⟫ - a - s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have h7 := mul_nonpos_of_nonneg_of_nonpos hkpos.le h6
      nlinarith)
  intro x hx
  have h := key x hx
  -- `k s² / 4 = Lam / 2 ^ (n + 2) * κ`
  have e2 : k * (s ^ 2 / 4) = Lam / 2 ^ (m + 1 + 2) * κ := by
    rw [← hκn, hk]
    field_simp
    ring
  have h3 : -(s ^ 2 / 4) ≤ (⟪e, x⟫ - a) * (⟪e, x⟫ - a - s) := by
    nlinarith [sq_nonneg (⟪e, x⟫ - a - s / 2)]
  have h4 := mul_le_mul_of_nonneg_left h3 hkpos.le
  have h5 : 0 ≤ κ * ‖x‖ ^ 2 := by positivity
  rw [add_mul, ← e2]
  linarith

/-! ### Lemma H -/

/-- **Lemma H** (`lem:H`), upper bound. Let `Ω ⊆ B_R` be a convex domain and `u`, continuous on
`closure Ω`, satisfy `det D²u ≤ Lam` in `Ω` in the viscosity sense, with `u = f` on `∂Ω`. If
`X ∈ Ω` and `d = dist(X, ∂Ω) < 1`, then `Γ(f)(X) ≤ u(X) + C₂ (d ^ (1 / 2) + d ^ (1 / n))`, where
`C₂ = max (κ R² / 2) C₁`, `κ = (2 Lam) ^ (1 / n)` and `C₁ = Lam / 2 ^ (n + 2) + R²`. -/
theorem convexEnvelope_le_add_of_detHessianLE [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f u : EuclideanSpace ℝ (Fin n) → ℝ} {R Lam : ℝ} (hΩ_open : IsOpen Ω)
    (hΩ_conv : Convex ℝ Ω) (hΩR : Ω ⊆ ball 0 R) (hu_cont : ContinuousOn u (closure Ω))
    (hLam : 0 < Lam) (hLE : DetHessianLE Ω u Lam) (hu_bd : ∀ z ∈ frontier Ω, u z = f z)
    {X : EuclideanSpace ℝ (Fin n)} (hX : X ∈ Ω) (hd : infDist X (frontier Ω) < 1) :
    convexEnvelope Ω f X ≤
      ((u X + max ((2 * Lam) ^ (1 / (n : ℝ)) * R ^ 2 / 2) (Lam / 2 ^ (n + 2) + R ^ 2) *
        (infDist X (frontier Ω) ^ (1 / 2 : ℝ) + infDist X (frontier Ω) ^ (1 / (n : ℝ))) : ℝ) :
        EReal) := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    nontrivial_of_ne (EuclideanSpace.single 0 1) 0 fun h => by
      have := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w 0) h
      simp at this
  have hne : Ω ≠ univ := ne_univ_of_isBounded (isBounded_ball.subset hΩR)
  obtain ⟨P, hP, hXP⟩ := exists_mem_frontier_dist_eq_infDist hne hX
  have hE := inner_sub_sub_neg_of_dist_eq_infDist_frontier hΩ_open hΩ_conv hX hP hXP
  have hd0' := infDist_frontier_pos hΩ_open hne hX
  obtain ⟨d, hd_def⟩ : ∃ d, d = infDist X (frontier Ω) := ⟨_, rfl⟩
  rw [← hd_def] at hd hXP hd0' ⊢
  have hd0 : 0 < d := hd0'
  have hPX : ‖P - X‖ = d := by rw [← dist_eq_norm, dist_comm]; exact hXP
  -- the unit normal `ν` at the nearest boundary point `P` (Lemma E)
  obtain ⟨ν, hν_def⟩ : ∃ ν, ν = d⁻¹ • (P - X) := ⟨_, rfl⟩
  have hν : ‖ν‖ = 1 := by
    rw [hν_def, norm_smul, norm_inv, Real.norm_of_nonneg hd0.le, hPX, inv_mul_cancel₀ hd0.ne']
  have hνΩ : ∀ x ∈ Ω, ⟪ν, x - P⟫ < 0 := fun x hx => by
    rw [hν_def, real_inner_smul_left, real_inner_comm]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hd0) (hE x hx)
  have hcν : Continuous fun x : EuclideanSpace ℝ (Fin n) => ⟪ν, x - P⟫ := by fun_prop
  have hνcl : ∀ x ∈ closure Ω, ⟪ν, x - P⟫ ≤ 0 := fun x hx =>
    le_on_closure (f := fun x => ⟪ν, x - P⟫) (g := fun _ => (0 : ℝ))
      (fun y hy => (hνΩ y hy).le) hcν.continuousOn continuousOn_const hx
  have hνX : ⟪ν, X - P⟫ = -d := by
    rw [hν_def, real_inner_smul_left, ← neg_sub P X, inner_neg_right,
      real_inner_self_eq_norm_sq, hPX]
    field_simp
  -- the slab width `s = d ^ (1 / 2)`
  obtain ⟨s, hs_def⟩ : ∃ s, s = d ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs_def ▸ Real.rpow_pos_of_pos hd0 _
  have hss : s * s = d := by
    rw [hs_def, ← Real.rpow_add hd0]
    norm_num
  have hds : d < s := by nlinarith
  have hsn : s ^ (2 / (n : ℝ)) = d ^ (1 / (n : ℝ)) := by
    rw [hs_def, ← Real.rpow_mul hd0.le]
    congr 1
    ring
  obtain ⟨Ω', hΩ'_def⟩ : ∃ Ω', Ω' = Ω ∩ {x | -s < ⟪ν, x - P⟫} := ⟨_, rfl⟩
  have hΩ'o : IsOpen Ω' := hΩ'_def ▸ hΩ_open.inter (isOpen_lt continuous_const hcν)
  have hΩ'sub : Ω' ⊆ Ω := hΩ'_def ▸ inter_subset_left
  have hΩ'mem : ∀ x, x ∈ Ω' ↔ x ∈ Ω ∧ -s < ⟪ν, x - P⟫ := fun x => by rw [hΩ'_def]; rfl
  obtain ⟨M₀, hM₀_def⟩ : ∃ M₀, M₀ = (2 * Lam) ^ (1 / (n : ℝ)) * R ^ 2 / 2 := ⟨_, rfl⟩
  have hM₀ : 0 ≤ M₀ := by
    rw [hM₀_def]
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * Lam) (1 / (n : ℝ))
    positivity
  rw [← hM₀_def, convexEnvelope_le_iff]
  intro q b hqb
  rw [EReal.coe_le_coe_iff]
  -- Lemma F: `u ≥ L - M₀` on `closure Ω`
  have hF : ∀ x ∈ Ω, ⟪q, x⟫ + b - M₀ ≤ u x := hM₀_def ▸
    affine_sub_le_of_detHessianLE hΩ_open hΩR hu_cont hLam hLE
      (fun z hz => (hqb z hz).trans_eq (hu_bd z hz).symm)
  have hFcl : ∀ x ∈ closure Ω, ⟪q, x⟫ + (b - M₀) ≤ u x := fun x hx =>
    affine_le_of_mem_closure hu_cont (fun y hy => by linarith [hF y hy]) hx
  have eL : ∀ z : EuclideanSpace ℝ (Fin n), ⟪q + (M₀ / s) • ν, z⟫ + (b - M₀ / s * ⟪ν, P⟫) =
      ⟪q, z⟫ + b + M₀ / s * ⟪ν, z - P⟫ := fun z => by
    rw [inner_add_left, real_inner_smul_left, inner_sub_right]
    ring
  -- Lemma G on the slab domain `Ω'`
  have hG := affine_sub_le_of_detHessianLE_of_slab (a := ⟪ν, P⟫ - s) (e := ν) (R := R)
    (u := u) (Lam := Lam) (s := s) hΩ'o (hΩ'sub.trans hΩR)
    (fun x hx => by
      have h1 := hνΩ x (hΩ'sub hx)
      have h2 := ((hΩ'mem x).1 hx).2
      rw [inner_sub_right] at h1 h2
      constructor <;> linarith)
    hν hs0 (hu_cont.mono (closure_mono hΩ'sub)) hLam (hLE.mono hΩ'o hΩ'sub)
    (p := q + (M₀ / s) • ν) (b := b - M₀ / s * ⟪ν, P⟫)
    (fun z hz => by
      have hzc : z ∈ closure Ω := closure_mono hΩ'sub (frontier_subset_closure hz)
      have h1 := hνcl z hzc
      have hMs : 0 ≤ M₀ / s := div_nonneg hM₀ hs0.le
      rw [eL]
      by_cases hzΩ : z ∈ Ω
      · rw [hΩ'o.frontier_eq] at hz
        have h2 : ⟪ν, z - P⟫ ≤ -s := not_lt.1 fun h => hz.2 ((hΩ'mem z).2 ⟨hzΩ, h⟩)
        have h3 : M₀ / s * ⟪ν, z - P⟫ ≤ M₀ / s * -s := mul_le_mul_of_nonneg_left h2 hMs
        have h4 : M₀ / s * -s = -M₀ := by field_simp
        linarith [hFcl z hzc]
      · have hzf : z ∈ frontier Ω := by
          rw [hΩ_open.frontier_eq]
          exact ⟨hzc, hzΩ⟩
        have h3 : M₀ / s * ⟪ν, z - P⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hMs h1
        linarith [hqb z hzf, hu_bd z hzf])
    X ((hΩ'mem X).2 ⟨hX, by rw [hνX]; linarith⟩)
  rw [eL, hνX, hsn] at hG
  have h5 : M₀ / s * -d = -(M₀ * s) := by
    rw [← hss]
    field_simp
  rw [h5] at hG
  have ht : 0 ≤ d ^ (1 / (n : ℝ)) := Real.rpow_nonneg hd0.le _
  have h6 := mul_le_mul_of_nonneg_right
    (le_max_left M₀ (Lam / 2 ^ (n + 2) + R ^ 2)) hs0.le
  have h7 := mul_le_mul_of_nonneg_right
    (le_max_right M₀ (Lam / 2 ^ (n + 2) + R ^ 2)) ht
  rw [← hs_def, mul_add]
  linarith

/-- **Lemma H** (`lem:H`), the envelope is attained at the boundary. Let `Ω ⊆ B_R` be a convex
domain, `f` continuous on `∂Ω`, and `u`, continuous on `closure Ω`, convex with `det D²u ≤ Lam`
in `Ω` in the viscosity sense and `u = f` on `∂Ω`. If `X ∈ Ω` and `d = dist(X, ∂Ω) < 1`, then
`0 ≤ Γ(f)(X) - u(X) ≤ C₂ (d ^ (1 / 2) + d ^ (1 / n))`, where `C₂ = max (κ R² / 2) C₁`,
`κ = (2 Lam) ^ (1 / n)` and `C₁ = Lam / 2 ^ (n + 2) + R²`. -/
theorem toReal_convexEnvelope_sub_le_of_detHessianLE [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f u : EuclideanSpace ℝ (Fin n) → ℝ} {R Lam : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω) (hΩR : Ω ⊆ ball 0 R)
    (hf : ContinuousOn f (frontier Ω)) (hu_cont : ContinuousOn u (closure Ω))
    (hu_conv : ConvexOn ℝ Ω u) (hLam : 0 < Lam) (hLE : DetHessianLE Ω u Lam)
    (hu_bd : ∀ z ∈ frontier Ω, u z = f z) {X : EuclideanSpace ℝ (Fin n)} (hX : X ∈ Ω)
    (hd : infDist X (frontier Ω) < 1) :
    0 ≤ (convexEnvelope Ω f X).toReal - u X ∧
      (convexEnvelope Ω f X).toReal - u X ≤
        max ((2 * Lam) ^ (1 / (n : ℝ)) * R ^ 2 / 2) (Lam / 2 ^ (n + 2) + R ^ 2) *
          (infDist X (frontier Ω) ^ (1 / 2 : ℝ) + infDist X (frontier Ω) ^ (1 / (n : ℝ))) := by
  have h₁ := le_convexEnvelope_of_convexOn hΩ_open hu_cont hu_conv hu_bd hX
  have h₂ := convexEnvelope_le_add_of_detHessianLE hΩ_open hΩ_conv hΩR hu_cont hLam hLE hu_bd
    hX hd
  rw [← coe_toReal_convexEnvelope (isBounded_ball.subset hΩR) hf (subset_closure hX),
    EReal.coe_le_coe_iff] at h₁ h₂
  constructor <;> linarith

end MongeAmpere

end
