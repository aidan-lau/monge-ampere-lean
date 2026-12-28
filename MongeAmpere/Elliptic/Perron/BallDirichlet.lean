/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Perron.UnitBallDirichlet
public import MongeAmpere.Elliptic.LinearDirichlet.InteriorSchauderScaled
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Dirichlet problem on an arbitrary ball with `c ≤ 0`

Part of the proof of `existsUnique_dirichlet_of_elliptic`. By the affine change of variables
`x = x₀ + r y` the problem `L u = h` in `B_r(x₀)`, `u = φ` on `∂B_r(x₀)` becomes the unit-ball
problem (`exists_dirichlet_ball_c_bdry`) for the coefficients `aT(y) = sym a(x₀ + r y)`,
`bt = r b(x₀ + r y)`, `ct = r² c(x₀ + r y)` and data `r² h(x₀ + r y)`, `φ(x₀ + r y)`. Here `a` need
not be symmetric: its symmetric part `(a + aᵀ)/2` has the same quadratic form and the same `a : D²u`
on `C²` functions.

## Main results

* `cAlphaBound_of_holderOnWith`: a bounded `α`-Hölder function satisfies `CAlphaBound`.
* `hasC2AlphaBound_comp_affine`: `C^{2,α}` under `y ↦ x₀ + r y`.
* `exists_dirichlet_ball_scaled`: the Dirichlet problem on `B_r(x₀)` with `C^α(B̄_r(x₀))`
  coefficients, `c ≤ 0`, `C^α` data and `C^{2,α}` boundary values, in the form `ellOp a b c v = h`.
-/

@[expose] public section

open Set Metric Filter Topology
open MongeAmpere
open scoped NNReal

namespace MongeAmpere.LinearDirichlet

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- A bounded `α`-Hölder function on `s` satisfies `CAlphaBound s f α (max M H)`. -/
theorem cAlphaBound_of_holderOnWith {X : Type*} [PseudoMetricSpace X] {s : Set X} {f : X → ℝ}
    {H α : ℝ≥0} {M : ℝ} (hf : HolderOnWith H α f s) (hM : ∀ x ∈ s, |f x| ≤ M) :
    CAlphaBound s f (α : ℝ) (max M H) := fun x hx y hy =>
  ⟨(hM x hx).trans (le_max_left _ _), by
    rw [← Real.dist_eq]
    exact (hf.dist_le hx hy).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))⟩

/-- The symmetric part has the same quadratic form. -/
theorem sum_half_add_mul (A : Matrix (Fin d) (Fin d) ℝ) (ξ : E d) :
    ∑ i, ∑ j, 1 / 2 * (A i j + A j i) * ξ i * ξ j = ∑ i, ∑ j, A i j * ξ i * ξ j := by
  have h1 : ∑ i, ∑ j, A j i * ξ i * ξ j = ∑ i, ∑ j, A i j * ξ i * ξ j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, 1 / 2 * (A i j + A j i) * ξ i * ξ j =
      1 / 2 * (∑ i, ∑ j, A i j * ξ i * ξ j + ∑ i, ∑ j, A j i * ξ i * ξ j) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, h1]
  ring

/-- The symmetric part gives the same `A : H` on symmetric `H`. -/
theorem sum_half_add_mul_symm (A : Matrix (Fin d) (Fin d) ℝ) {H : Fin d → Fin d → ℝ}
    (hH : ∀ i j, H i j = H j i) :
    ∑ i, ∑ j, 1 / 2 * (A i j + A j i) * H i j = ∑ i, ∑ j, A i j * H i j := by
  have h1 : ∑ i, ∑ j, A j i * H i j = ∑ i, ∑ j, A i j * H i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hH]
  have h2 : ∑ i, ∑ j, 1 / 2 * (A i j + A j i) * H i j =
      1 / 2 * (∑ i, ∑ j, A i j * H i j + ∑ i, ∑ j, A j i * H i j) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, h1]
  ring

/-- `C^{2,α}` bounds under an affine map `y ↦ x₀ + r y` (qualitative form). -/
theorem hasC2AlphaBound_comp_affine {U V : Set (E d)} {u : (E d) → ℝ} {α C D : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hVo : IsOpen V) (hVc : Convex ℝ V)
    (hVD : ∀ y ∈ V, ∀ z ∈ V, dist y z ≤ D) (hu : MongeAmpere.HasC2AlphaBound U u α C)
    (x₀ : E d) (r : ℝ) (hmap : MapsTo (fun y => x₀ + r • y) V U) :
    ∃ C', MongeAmpere.HasC2AlphaBound V (fun y => u (x₀ + r • y)) α C' := by
  have h1 : ∀ y, fderiv ℝ (fun y : E d => x₀ + r • y) y = r • ContinuousLinearMap.id ℝ (E d) :=
    fun y => (hasFDerivAt_affine x₀ r y).fderiv
  have hL : ‖r • ContinuousLinearMap.id ℝ (E d)‖ ≤ |r| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg r) (ContinuousLinearMap.norm_id_le)
  have hc : ContDiff ℝ 2 (fun y : E d => x₀ + r • y) := by fun_prop
  exact ⟨_, hasC2AlphaBound_comp hα₀ hα₁ hVo hVc hVD hu hc.contDiffOn hmap
    (L := |r|) (fun y _ => by rw [h1]; exact hL)
    (fun y _ => by rw [fderiv_fderiv_affine, norm_zero]; exact abs_nonneg r)
    (fun y _ z _ => by
      rw [fderiv_fderiv_affine, fderiv_fderiv_affine, sub_zero, norm_zero]
      positivity)⟩

/-- `‖(x₀ + r y) - x₀‖ = r ‖y‖`. -/
theorem norm_affine_sub (x₀ y : E d) {r : ℝ} (hr : 0 ≤ r) : ‖x₀ + r • y - x₀‖ = r * ‖y‖ := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr]

/-- The inverse affine map. -/
theorem affine_inv (x₀ x : E d) {r : ℝ} (hr : r ≠ 0) :
    x₀ + r • (-(r⁻¹ • x₀) + r⁻¹ • x) = x := by
  rw [smul_add, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hr, one_smul, one_smul]
  abel

theorem norm_affine_inv (x₀ x : E d) {r : ℝ} (hr : 0 < r) :
    ‖-(r⁻¹ • x₀) + r⁻¹ • x‖ = ‖x - x₀‖ / r := by
  rw [neg_add_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
    inv_mul_eq_div]

/-- **The Dirichlet problem on `B_r(x₀)` with `c ≤ 0`** (qualitative form): for `a`
`λ`-elliptic (not necessarily symmetric) with `a, b ∈ C^α(B̄_r(x₀))`, `c ≤ 0` and `h` in
`C^α(B_r(x₀))` (all with constant `Λ`), and boundary data `φ ∈ C^{2,α}(B_r(x₀)) ∩ C(B̄_r(x₀))`,
there is `v ∈ C^{2,α}(B_r(x₀)) ∩ C(B̄_r(x₀))` with `L v = h` in `B_r(x₀)` and `v = φ` on the
sphere. -/
theorem exists_dirichlet_ball_scaled [NeZero d] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d} {c h φ : (E d) → ℝ}
    {lam Λ r : ℝ} {x₀ : E d} (hlam : 0 < lam) (hr : 0 < r)
    (hell : ∀ x ∈ closedBall x₀ r, ∀ ξ : E d, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (ha : ∀ i j, CAlphaBound (closedBall x₀ r) (fun x => a x i j) α Λ)
    (hb : ∀ i, CAlphaBound (closedBall x₀ r) (fun x => b x i) α Λ)
    (hc : CAlphaBound (ball x₀ r) c α Λ) (hc0 : ∀ x ∈ ball x₀ r, c x ≤ 0)
    (hh : CAlphaBound (ball x₀ r) h α Λ) (hφc : ContinuousOn φ (closedBall x₀ r))
    (hφ : ∃ A, MongeAmpere.HasC2AlphaBound (ball x₀ r) φ α A) :
    ∃ v : (E d) → ℝ, ContinuousOn v (closedBall x₀ r) ∧
      (∃ A, MongeAmpere.HasC2AlphaBound (ball x₀ r) v α A) ∧
      (∀ x ∈ sphere x₀ r, v x = φ x) ∧ ∀ x ∈ ball x₀ r, ellOp a b c v x = h x := by
  obtain ⟨Aφ, hAφ⟩ := hφ
  have hΛ0 : 0 ≤ Λ := hh.nonneg (mem_ball_self hr)
  -- the affine map `Ψ y = x₀ + r y` and its inverse
  have hΨd : ∀ y ∈ (univ : Set (E d)), ∀ z ∈ (univ : Set (E d)),
      dist (x₀ + r • y) (x₀ + r • z) ≤ r * dist y z :=
    fun y _ z _ => (dist_affine x₀ hr.le y z).le
  have hΨcB : ∀ y ∈ closedBall (0 : E d) 1, x₀ + r • y ∈ closedBall x₀ r := fun y hy => by
    rw [mem_closedBall, dist_eq_norm, norm_affine_sub x₀ y hr.le]
    rw [mem_closedBall, dist_zero_right] at hy
    nlinarith
  have hΨB : ∀ y ∈ ball (0 : E d) 1, x₀ + r • y ∈ ball x₀ r := fun y hy => by
    simpa using mem_ball_affine (x₀ := x₀) hr hy
  have hΦcB : ∀ x ∈ closedBall x₀ r, -(r⁻¹ • x₀) + r⁻¹ • x ∈ closedBall (0 : E d) 1 :=
    fun x hx => by
      rw [mem_closedBall, dist_zero_right, norm_affine_inv x₀ x hr, div_le_one hr,
        ← dist_eq_norm]
      exact hx
  have hΦB : ∀ x ∈ ball x₀ r, -(r⁻¹ • x₀) + r⁻¹ • x ∈ ball (0 : E d) 1 := fun x hx => by
    rw [mem_ball, dist_zero_right, norm_affine_inv x₀ x hr, div_lt_one hr, ← dist_eq_norm]
    exact hx
  -- the rescaled coefficients
  set Λ₁ := Λ * max 1 (r ^ α) with hΛ₁
  have hΛ₁0 : 0 ≤ Λ₁ := by positivity
  have hcomp : ∀ {s t : Set (E d)} {f : (E d) → ℝ}, CAlphaBound s f α Λ →
      (∀ y ∈ t, x₀ + r • y ∈ s) → CAlphaBound t (fun y => f (x₀ + r • y)) α Λ₁ :=
    fun hf hst => hf.comp_lipschitz hα₀.le hr.le hst
      (fun y _ z _ => hΨd y (mem_univ _) z (mem_univ _))
  obtain ⟨aT, haTe⟩ : ∃ aT : (E d) → Matrix (Fin d) (Fin d) ℝ, ∀ y i j,
      aT y i j = 1 / 2 * (a (x₀ + r • y) i j + a (x₀ + r • y) j i) :=
    ⟨fun y => Matrix.of fun i j => 1 / 2 * (a (x₀ + r • y) i j + a (x₀ + r • y) j i),
      fun _ _ _ => rfl⟩
  obtain ⟨bt, hbte⟩ : ∃ bt : (E d) → E d, ∀ y i, bt y i = r * b (x₀ + r • y) i :=
    ⟨fun y => r • b (x₀ + r • y), fun _ _ => by simp⟩
  set κ := Λ₁ * (1 + r + r ^ 2) with hκ
  set θ := min lam (κ + 1)⁻¹ with hθ
  have hθ0 : 0 < θ := lt_min hlam (by positivity)
  have hκθ : κ ≤ θ⁻¹ := by
    have := inv_anti₀ hθ0 (min_le_right lam (κ + 1)⁻¹)
    rw [inv_inv] at this
    linarith
  have hΛ₁κ : Λ₁ ≤ κ := by rw [hκ]; nlinarith
  have hrΛ₁κ : |r| * Λ₁ ≤ κ := by rw [abs_of_pos hr, hκ]; nlinarith
  have hr2Λ₁κ : |r ^ 2| * Λ₁ ≤ κ := by rw [abs_of_nonneg (by positivity), hκ]; nlinarith
  have haT : ∀ i j, CAlphaBound (closedBall (0 : E d) 1) (fun y => aT y i j) α θ⁻¹ := by
    intro i j
    have e : (fun y => aT y i j) =
        fun y => 1 / 2 * (a (x₀ + r • y) i j + a (x₀ + r • y) j i) := funext fun y => haTe y i j
    rw [e]
    refine (((hcomp (ha i j) hΨcB).add (hcomp (ha j i) hΨcB)).const_mul (1 / 2)).mono ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hbt : ∀ i, CAlphaBound (closedBall (0 : E d) 1) (fun y => bt y i) α θ⁻¹ := by
    intro i
    have e : (fun y => bt y i) = fun y => r * b (x₀ + r • y) i := funext fun y => hbte y i
    rw [e]
    exact ((hcomp (hb i) hΨcB).const_mul r).mono (by linarith)
  have hct : CAlphaBound (ball (0 : E d) 1) (fun y => r ^ 2 * c (x₀ + r • y)) α θ⁻¹ :=
    ((hcomp hc hΨB).const_mul (r ^ 2)).mono (by linarith)
  have hct0 : ∀ y ∈ ball (0 : E d) 1, r ^ 2 * c (x₀ + r • y) ≤ 0 := fun y hy =>
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (hc0 _ (hΨB y hy))
  have hht : CAlphaBound (ball (0 : E d) 1) (fun y => r ^ 2 * h (x₀ + r • y)) α
      (|r ^ 2| * Λ₁) := (hcomp hh hΨB).const_mul (r ^ 2)
  have hsym : ∀ y ∈ closedBall (0 : E d) 1, (aT y).IsSymm := fun y _ =>
    Matrix.IsSymm.ext fun i j => by rw [haTe, haTe, add_comm]
  have hellθ : ∀ y ∈ closedBall (0 : E d) 1, ∀ ξ : E d,
      θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, aT y i j * ξ i * ξ j := fun y hy ξ => by
    simp only [haTe]
    rw [sum_half_add_mul]
    have := hell _ (hΨcB y hy) ξ
    have h2 : θ * ‖ξ‖ ^ 2 ≤ lam * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    linarith
  obtain ⟨Aφ', hAφ'⟩ := hasC2AlphaBound_comp_affine hα₀ hα₁.le isOpen_ball (convex_ball 0 1)
    (fun y hy z hz => dist_le_two_of_mem_ball le_rfl hy hz) hAφ x₀ r hΨB
  have hφtc : ContinuousOn (fun y => φ (x₀ + r • y)) (closedBall (0 : E d) 1) :=
    hφc.comp (by fun_prop : Continuous fun y : E d => x₀ + r • y).continuousOn hΨcB
  set K := max (|r ^ 2| * Λ₁) Aφ' with hK
  obtain ⟨C, -, hC⟩ := exists_dirichlet_ball_c_bdry (d := d) hα₀ hα₁ hθ0
  obtain ⟨vT, hvTc, hvT, hvTbd, hvTL⟩ := hC aT bt (fun y => r ^ 2 * c (x₀ + r • y))
    (fun y => r ^ 2 * h (x₀ + r • y)) (fun y => φ (x₀ + r • y)) K hsym hellθ haT hbt hct hct0
    (hht.mono (le_max_left _ _)) hφtc (hasC2AlphaBound_mono_const hAφ' (le_max_right _ _))
  -- undo the scaling
  refine ⟨fun x => vT (-(r⁻¹ • x₀) + r⁻¹ • x),
    hvTc.comp (by fun_prop : Continuous fun x : E d => -(r⁻¹ • x₀) + r⁻¹ • x).continuousOn hΦcB,
    hasC2AlphaBound_comp_affine (D := 2 * r) hα₀ hα₁.le isOpen_ball (convex_ball x₀ r)
      (fun y hy z hz => by
        have := dist_triangle_right y z x₀
        rw [mem_ball] at hy hz
        linarith) hvT (-(r⁻¹ • x₀)) r⁻¹ hΦB, fun x hx => ?_, fun x hx => ?_⟩
  · have hy : ‖-(r⁻¹ • x₀) + r⁻¹ • x‖ = 1 := by
      rw [norm_affine_inv x₀ x hr, ← dist_eq_norm, mem_sphere.1 hx, div_self hr.ne']
    simp only [hvTbd _ hy, affine_inv x₀ x hr.ne']
  · set y := -(r⁻¹ • x₀) + r⁻¹ • x with hy
    have hyB : y ∈ ball (0 : E d) 1 := hΦB x hx
    have hΨy : x₀ + r • y = x := affine_inv x₀ x hr.ne'
    have hca := hvT.2.1.contDiffAt (isOpen_ball.mem_nhds hyB)
    have e1 : fderiv ℝ (fun x => vT (-(r⁻¹ • x₀) + r⁻¹ • x)) x = r⁻¹ • fderiv ℝ vT y :=
      fderiv_comp_affine (-(r⁻¹ • x₀)) r⁻¹ (hca.differentiableAt (by norm_num))
    have e2 : fderiv ℝ (fderiv ℝ (fun x => vT (-(r⁻¹ • x₀) + r⁻¹ • x))) x =
        (r⁻¹ ^ 2) • fderiv ℝ (fderiv ℝ vT) y :=
      fderiv_fderiv_comp_affine isOpen_ball hvT.2.1 (-(r⁻¹ • x₀)) r⁻¹ hyB
    have hS := (hca.isSymmSndFDerivAt (by simp))
    have hU := hvTL y hyB
    rw [linOp_eq_stdE] at hU
    simp only [haTe, hbte, hΨy] at hU
    rw [sum_half_add_mul_symm (a x) (H := fun i j =>
      fderiv ℝ (fderiv ℝ vT) y (stdE i) (stdE j)) (fun i j => hS _ _)] at hU
    simp only [ellOp, hessianMatrix, e1, e2, smul_apply, smul_eq_mul]
    have s1 : ∑ i, ∑ j, a x i j * (r⁻¹ ^ 2 * fderiv ℝ (fderiv ℝ vT) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
        r⁻¹ ^ 2 * ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ vT) y (stdE i) (stdE j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [stdE]; ring
    have s2 : ∑ i, b x i * (r⁻¹ * fderiv ℝ vT y (EuclideanSpace.single i 1)) =
        r⁻¹ * ∑ i, b x i * fderiv ℝ vT y (stdE i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [stdE]; ring
    have s3 : ∑ i, r * b x i * fderiv ℝ vT y (stdE i) =
        r * ∑ i, b x i * fderiv ℝ vT y (stdE i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have ev : vT (-(r⁻¹ • x₀) + r⁻¹ • x) = vT y := rfl
    rw [s1, s2, ev]
    rw [s3] at hU
    have hr0 : r ≠ 0 := hr.ne'
    field_simp
    linear_combination hU

end MongeAmpere.LinearDirichlet

end
