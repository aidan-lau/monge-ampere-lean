/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.InteriorRegularity.DifferenceQuotient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Interior bootstrap for linear equations `a_ij D_ij u = h`

Interior regularity step of the proof of (F7), linear part. If the coefficients `a` are symmetric
and positive definite on an open set `U` and `a, h ∈ C^{1,α}_loc(U)`, a solution
`u ∈ C^{2,α}_loc(U)` of `∑ a_ij D_ij u = h` has `∂_e u ∈ C^{2,α}_loc(U)` and `∂_e u` solves
`∑ a_ij D_ij ∂_e u = ∂_e h - ∑ ∂_e a_ij D_ij u` (difference quotients and the interior Schauder
estimate, `exists_dir_of_dq`). By induction, `a, h ∈ C^{k,α}_loc(U)` give `u ∈ C^{k+2,α}_loc(U)`.

## Main results

* `exists_elliptic_near`: positive definiteness at `x₀` and continuity give uniform ellipticity
  near `x₀`.
* `linear_step_at`, `deriv_holLoc_two_of_linear`: one derivative.
* `holLoc_of_linear`: the bootstrap.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

theorem norm_stdE_reg (i : Fin n) : ‖(stdE i : E n)‖ = 1 := by simp [stdE]

/-! ### Uniform ellipticity near a point -/

theorem abs_quad_le (b : Matrix (Fin n) (Fin n) ℝ) (ξ : E n) :
    |∑ i, ∑ j, b i j * ξ i * ξ j| ≤ (∑ i, ∑ j, |b i j|) * ‖ξ‖ ^ 2 := by
  have hξ : ∀ i, |ξ i| ≤ ‖ξ‖ := fun i => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_mul, mul_assoc, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hξ i) (hξ j) (abs_nonneg _) (norm_nonneg _))
    (abs_nonneg _)

theorem quad_smul (b : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (ξ : E n) :
    ∑ i, ∑ j, b i j * (c • ξ) i * (c • ξ) j = c ^ 2 * ∑ i, ∑ j, b i j * ξ i * ξ j := by
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A positive definite matrix field, continuous at `x₀`, is uniformly elliptic near `x₀`. -/
theorem exists_elliptic_near [NeZero n] {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {x₀ : E n}
    (hc : ∀ i j, ContinuousAt (fun x => a x i j) x₀)
    (hpd : ∀ ξ : E n, ξ ≠ 0 → 0 < ∑ i, ∑ j, a x₀ i j * ξ i * ξ j) :
    ∃ θ > 0, ∀ᶠ y in 𝓝 x₀, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a y i j * ξ i * ξ j ∧
      ∑ i, ∑ j, a y i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2 := by
  set q : (E n) → ℝ := fun ξ => ∑ i, ∑ j, a x₀ i j * ξ i * ξ j with hq
  have hcoord : ∀ i : Fin n, Continuous fun ξ : E n => ξ i := fun i =>
    (EuclideanSpace.proj i : (E n) →L[ℝ] ℝ).continuous
  have hqc : Continuous q := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (hcoord i)).mul (hcoord j)
  have hne : (sphere (0 : E n) 1).Nonempty :=
    ⟨stdE 0, by rw [mem_sphere_zero_iff_norm, norm_stdE_reg]⟩
  obtain ⟨ξ₀, hξ₀, hmin⟩ := (isCompact_sphere (0 : E n) 1).exists_isMinOn hne hqc.continuousOn
  have hξ₀0 : ξ₀ ≠ 0 := by
    rintro rfl; rw [mem_sphere_zero_iff_norm, norm_zero] at hξ₀; exact zero_ne_one hξ₀
  set l := q ξ₀ with hl
  have hl0 : 0 < l := hpd ξ₀ hξ₀0
  have hq_ge : ∀ ξ : E n, l * ‖ξ‖ ^ 2 ≤ q ξ := by
    intro ξ
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp [hq]
    have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    have hs : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : E n) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn.le),
        inv_mul_cancel₀ hn.ne']
    have h1 : l ≤ q (‖ξ‖⁻¹ • ξ) := hmin hs
    have h2 : q ξ = ‖ξ‖ ^ 2 * q (‖ξ‖⁻¹ • ξ) := by
      simp only [hq]
      rw [quad_smul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul]
    rw [h2, mul_comm l]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  set B : ℝ := ∑ i, ∑ j, |a x₀ i j| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hdc : ContinuousAt (fun y => ∑ i, ∑ j, |a y i j - a x₀ i j|) x₀ := by
    have : ∀ i j, ContinuousAt (fun y => |a y i j - a x₀ i j|) x₀ := fun i j =>
      ((hc i j).sub continuousAt_const).abs
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (this i j).tendsto
  have hd0 : (fun y => ∑ i, ∑ j, |a y i j - a x₀ i j|) x₀ = 0 := by simp
  have hev : ∀ᶠ y in 𝓝 x₀, ∑ i, ∑ j, |a y i j - a x₀ i j| < l / 2 := by
    have := hdc.eventually (gt_mem_nhds (show (fun y => ∑ i, ∑ j, |a y i j - a x₀ i j|) x₀ <
      l / 2 by rw [hd0]; positivity))
    exact this
  refine ⟨min (l / 2) (B + l / 2)⁻¹, lt_min (by positivity) (by positivity), ?_⟩
  filter_upwards [hev] with y hy ξ
  have hpert := abs_quad_le (a y - a x₀) ξ
  simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib] at hpert
  have hx := hq_ge ξ
  have hup := abs_quad_le (a x₀) ξ
  have hξ2 : 0 ≤ ‖ξ‖ ^ 2 := by positivity
  have hd' : (∑ i, ∑ j, |a y i j - a x₀ i j|) * ‖ξ‖ ^ 2 ≤ l / 2 * ‖ξ‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hy.le hξ2
  have hpert' := (abs_le.1 hpert)
  have hupper := (abs_le.1 hup).2
  constructor
  · have : min (l / 2) (B + l / 2)⁻¹ * ‖ξ‖ ^ 2 ≤ l / 2 * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hξ2
    simp only [hq] at hx
    linarith
  · have hinv : B + l / 2 ≤ (min (l / 2) (B + l / 2)⁻¹)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) (lt_min (by positivity) (by positivity))]
      exact min_le_right _ _
    have : (B + l / 2) * ‖ξ‖ ^ 2 ≤ (min (l / 2) (B + l / 2)⁻¹)⁻¹ * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hinv hξ2
    rw [← hB] at hupper
    nlinarith

/-! ### Hölder bookkeeping -/

theorem CAlphaBound.finset_sum {S : Set (E n)} {ι : Type*} (s : Finset ι) {f : ι → (E n) → ℝ}
    {α : ℝ} {K : ι → ℝ} (hf : ∀ i ∈ s, CAlphaBound S (f i) α (K i)) :
    CAlphaBound S (fun x => ∑ i ∈ s, f i x) α (∑ i ∈ s, K i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (CAlphaBound.const (s := S) (α := α) (K := 0) (c := 0) (by simp))
  | insert i s hi ih =>
    have := (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using this

theorem cAlphaBound_hess_entry {V : Set (E n)} {u : (E n) → ℝ} {α C : ℝ}
    (h : MongeAmpere.HasC2AlphaBound V u α C) (i j : Fin n) :
    CAlphaBound V (fun y => fderiv ℝ (fderiv ℝ u) y (stdE i) (stdE j)) α C := by
  intro x hx y hy
  obtain ⟨-, -, h2, h3⟩ := h.2.2 x hx y hy
  constructor
  · refine (le_opNorm₂ _ _ _).trans ?_
    rw [norm_stdE_reg, norm_stdE_reg, mul_one, mul_one]; exact h2
  · have := le_opNorm₂ (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) (stdE i) (stdE j)
    rw [norm_stdE_reg, norm_stdE_reg, mul_one, mul_one] at this
    simpa using this.trans h3

/-! ### The equation of the difference quotients -/

/-- `∑ a(x + s e)_ij D_ij (dq u e s)(x) = dq h e s x - ∑ dq a_ij e s x · D_ij u(x)`. -/
theorem sum_dq_eq {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {u h : (E n) → ℝ} {x₀ e : E n}
    {ρ R s : ℝ} (hs : 0 < s) (hR : ρ + s * ‖e‖ ≤ R) (hu : ContDiffOn ℝ 2 u (ball x₀ R))
    (heq : ∀ x ∈ ball x₀ R,
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (stdE i) (stdE j) = h x)
    {x : E n} (hx : x ∈ ball x₀ ρ) :
    ∑ i, ∑ j, a (x + s • e) i j * fderiv ℝ (fderiv ℝ (dq u e s)) x (stdE i) (stdE j) =
      dq h e s x - ∑ i, ∑ j, dq (fun y => a y i j) e s x *
        fderiv ℝ (fderiv ℝ u) x (stdE i) (stdE j) := by
  have hm0 : x ∈ ball x₀ R := by
    simpa using mem_ball_of_dir (t := 0) hx (left_mem_Icc.2 hs.le) hR
  have hms : x + s • e ∈ ball x₀ R := mem_ball_of_dir hx (right_mem_Icc.2 hs.le) hR
  rw [fderiv_fderiv_dq hs hR hu hx]
  have h1 := heq _ hms
  have h2 := heq _ hm0
  simp only [dq, smul_apply, sub_apply, smul_eq_mul]
  rw [← h1, ← h2]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ### One derivative -/

variable {U : Set (E n)} {α : ℝ}

theorem linear_step_at [NeZero n] (hU : IsOpen U) (hα₀ : 0 < α) (hα₁ : α < 1)
    {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {u h : (E n) → ℝ}
    (ha : ∀ i j, HolLoc U α 1 (fun x => a x i j)) (hsym : ∀ x ∈ U, (a x).IsSymm)
    (hpd : ∀ x ∈ U, ∀ ξ : E n, ξ ≠ 0 → 0 < ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hu : HolLoc U α 2 u) (hh : HolLoc U α 1 h)
    (heq : ∀ x ∈ U, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (stdE i) (stdE j) = h x)
    (e : E n) {x₀ : E n} (hx₀ : x₀ ∈ U) :
    (∃ r > 0, ∃ C, MongeAmpere.HasC2AlphaBound (ball x₀ r) (fun x => fderiv ℝ u x e) α C) ∧
      ∑ i, ∑ j, a x₀ i j * fderiv ℝ (fderiv ℝ (fun x => fderiv ℝ u x e)) x₀ (stdE i) (stdE j) =
        fderiv ℝ h x₀ e - ∑ i, ∑ j, fderiv ℝ (fun x => a x i j) x₀ e *
          fderiv ℝ (fderiv ℝ u) x₀ (stdE i) (stdE j) := by
  have hα₁' : α ≤ 1 := hα₁.le
  have hca : ∀ i j, ContinuousAt (fun x => a x i j) x₀ := fun i j =>
    (((ha i j).zero_of_one hU hα₀ hα₁').continuousOn hα₀).continuousAt (hU.mem_nhds hx₀)
  obtain ⟨θ, hθ, hell⟩ := exists_elliptic_near hca (hpd x₀ hx₀)
  -- local data on a small ball `B_R(x₀)`
  have E3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ij : Fin n × Fin n, ∃ K,
      CAlphaBound (ball x₀ ρ) (fun x => a x ij.1 ij.2) α K :=
    eventually_all.2 fun ij => (ha ij.1 ij.2).zero_of_one hU hα₀ hα₁' x₀ hx₀
  have E4 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ij : Fin n × Fin n, ∃ K,
      CAlphaBound (ball x₀ ρ) (fun x => fderiv ℝ (fun y => a y ij.1 ij.2) x e) α K :=
    eventually_all.2 fun ij => (ha ij.1 ij.2).2 e x₀ hx₀
  obtain ⟨R, ⟨⟨⟨⟨⟨⟨hRU, ⟨Cu, hCu⟩⟩, hKa⟩, hKda⟩, ⟨Kh, hKh⟩⟩, hellR⟩, hR1⟩, hR0⟩ :=
    ((((((((eventually_ball_subset_of_isOpen hU hx₀).and
    (hu.eventually_hasC2AlphaBound hU hα₀ hα₁' hx₀)).and
      E3).and E4).and (hh.2 e x₀ hx₀)).and (eventually_ball_of_eventually hell)).and
      (Ioo_mem_nhdsGT one_pos)).and eventually_pos).exists
  choose Ka hKa using hKa
  choose Kda hKda using hKda
  have hR1' : R ≤ 1 := hR1.2.le
  have hdu : ∀ y ∈ ball x₀ R, DifferentiableAt ℝ u y := fun y hy => hu.1 y (hRU hy)
  have hdh : ∀ y ∈ ball x₀ R, DifferentiableAt ℝ h y := fun y hy => hh.1 y (hRU hy)
  have hda : ∀ i j, ∀ y ∈ ball x₀ R, DifferentiableAt ℝ (fun x => a x i j) y :=
    fun i j y hy => (ha i j).1 y (hRU hy)
  -- parameters
  set r : ℝ := R / 2 with hr
  set s₀ : ℝ := R / (8 * (‖e‖ + 1)) with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  have hse : ∀ s ∈ Ioo 0 s₀, 3 / 4 * r + s * ‖e‖ ≤ R := fun s hs => by
    have h1 : s * ‖e‖ ≤ s₀ * (‖e‖ + 1) :=
      mul_le_mul hs.2.le (by linarith) (norm_nonneg _) hs₀0.le
    have h2 : s₀ * (‖e‖ + 1) = R / 8 := by
      rw [hs₀]; field_simp
    rw [hr]; linarith
  have hmem : ∀ s ∈ Ioo 0 s₀, ∀ x ∈ ball x₀ (3 / 4 * r), x + s • e ∈ ball x₀ R :=
    fun s hs x hx => mem_ball_of_dir hx (right_mem_Icc.2 hs.1.le) (hse s hs)
  set KA : ℝ := ∑ i, ∑ j, Ka (i, j) with hKA
  have hKA0 : 0 ≤ KA := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    (hKa (i, j)).nonneg (mem_ball_self hR0)
  have hKaKA : ∀ i j, Ka (i, j) ≤ KA := fun i j => by
    have h1 : Ka (i, j) ≤ ∑ j', Ka (i, j') :=
      Finset.single_le_sum (f := fun j' => Ka (i, j'))
        (fun j' _ => (hKa (i, j')).nonneg (mem_ball_self hR0)) (Finset.mem_univ j)
    have h2 : ∑ j', Ka (i, j') ≤ KA :=
      Finset.single_le_sum (f := fun i' => ∑ j', Ka (i', j'))
        (fun i' _ => Finset.sum_nonneg fun j' _ => (hKa (i', j')).nonneg (mem_ball_self hR0))
        (Finset.mem_univ i)
    linarith
  set θ' : ℝ := min θ (2 * KA + 1)⁻¹ with hθ'
  have hθ'0 : 0 < θ' := lt_min hθ (by positivity)
  have hθ'inv : θ⁻¹ ≤ θ'⁻¹ ∧ 2 * KA ≤ θ'⁻¹ := by
    constructor
    · exact inv_anti₀ hθ'0 (min_le_left _ _)
    · have : 2 * KA + 1 ≤ θ'⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hθ'0]; exact min_le_right _ _
      linarith
  -- the right-hand sides
  set F : ℝ → (E n) → ℝ := fun s x => dq h e s x - ∑ i, ∑ j, dq (fun y => a y i j) e s x *
    fderiv ℝ (fderiv ℝ u) x (stdE i) (stdE j) with hF
  set KF : ℝ := Kh + ∑ i, ∑ j, 2 * (Kda (i, j) * Cu) with hKF
  have hFb : ∀ s ∈ Ioo 0 s₀, CAlphaBound (ball x₀ (3 / 4 * r)) (F s) α KF := by
    intro s hs
    have hsub : ball x₀ (3 / 4 * r) ⊆ ball x₀ R := ball_subset_ball (by rw [hr]; linarith)
    exact (cAlphaBound_dq hs.1 (hse s hs) hdh hKh).sub
      (CAlphaBound.finset_sum _ fun i _ => CAlphaBound.finset_sum _ fun j _ =>
        (cAlphaBound_dq hs.1 (hse s hs) (hda i j) (hKda (i, j))).mul
          ((cAlphaBound_hess_entry hCu i j).mono_set hsub))
  have hKF0 : 0 ≤ KF :=
    (hFb (s₀ / 2) ⟨by positivity, by linarith⟩).nonneg (mem_ball_self (by positivity))
  -- the difference-quotient step
  have hr0 : 0 < r := by positivity
  obtain ⟨⟨C', hC'⟩, σ, hσmem, hσlim, hconv⟩ := exists_dir_of_dq (u := u) (e := e) (x₀ := x₀)
    (a := fun s x => a (x + s • e)) (F := F) (M := Cu * ‖e‖) (Ff := KF) hα₀ hα₁ hθ'0 hr0
    (by rw [hr]; linarith) hs₀0 (fun y hy => hdu y (ball_subset_ball (by rw [hr]; linarith) hy))
    (fun s hs x hx => hsym _ (hRU (hmem s hs x hx)))
    (fun s hs x hx ξ => by
      obtain ⟨h1, h2⟩ := hellR _ (hmem s hs x hx) ξ
      have hξ := sq_nonneg ‖ξ‖
      constructor
      · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hξ) h1
      · exact h2.trans (mul_le_mul_of_nonneg_right hθ'inv.1 hξ))
    (fun s hs i j x hx y hy z hz => by
      have hb := coeff_bound_of_cAlphaBound (hKa (i, j)) (hmem s hs x hx) (hmem s hs y hy)
        (hmem s hs z hz)
      rw [show dist (y + s • e) (z + s • e) = dist y z by
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]] at hb
      linarith [hKaKA i j, hθ'inv.2])
    (fun s hs t ht => ⟨_, hasC2AlphaBound_dq hs.1 (by linarith [hse s hs]) hCu⟩)
    (fun s hs x hx => sum_dq_eq hs.1 (hse s hs) hCu.2.1
      (fun y hy => heq y (hRU hy)) hx)
    (fun s hs p hp q hq => by
      have := ((hFb s hs) p hp q hq).2
      rwa [dist_eq_norm] at this)
    hKF0
    (fun s hs x hx => abs_dq_le hs.1 (hse s hs) hdu (fun y hy => by
      have := (hCu.2.2 y hy y hy).2.1
      calc |fderiv ℝ u y e| ≤ ‖fderiv ℝ u y‖ * ‖e‖ := by
            rw [← Real.norm_eq_abs]; exact (fderiv ℝ u y).le_opNorm e
        _ ≤ Cu * ‖e‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)) hx)
  refine ⟨⟨r / 4, by positivity, C', hC'⟩, ?_⟩
  -- passing to the limit at `x₀`
  have hx₀b : x₀ ∈ ball x₀ (3 / 4 * r) := mem_ball_self (by positivity)
  have hσ0 : ∀ k, σ k ≠ 0 := fun k => (hσmem k).1.ne'
  have hlhs : Tendsto (fun k => ∑ i, ∑ j, a (x₀ + σ k • e) i j *
      fderiv ℝ (fderiv ℝ (dq u e (σ k))) x₀ (stdE i) (stdE j)) atTop
      (𝓝 (∑ i, ∑ j, a x₀ i j *
        fderiv ℝ (fderiv ℝ (fun x => fderiv ℝ u x e)) x₀ (stdE i) (stdE j))) := by
    have hpt : Tendsto (fun k => x₀ + σ k • e) atTop (𝓝 x₀) := by
      have := (hσlim.smul_const e).const_add x₀
      simpa using this
    have h2 := hconv x₀ (mem_ball_self (by positivity))
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    refine ((hca i j).tendsto.comp hpt).mul ?_
    have hev : Continuous fun B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ => B (stdE i) (stdE j) := by
      fun_prop
    exact (hev.tendsto _).comp h2
  have hrhs : Tendsto (fun k => F (σ k) x₀) atTop (𝓝 (fderiv ℝ h x₀ e -
      ∑ i, ∑ j, fderiv ℝ (fun x => a x i j) x₀ e *
        fderiv ℝ (fderiv ℝ u) x₀ (stdE i) (stdE j))) := by
    refine (tendsto_dq (hh.1 x₀ hx₀) hσlim hσ0).sub ?_
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (tendsto_dq ((ha i j).1 x₀ hx₀) hσlim hσ0).mul tendsto_const_nhds
  have heqk : ∀ k, ∑ i, ∑ j, a (x₀ + σ k • e) i j *
      fderiv ℝ (fderiv ℝ (dq u e (σ k))) x₀ (stdE i) (stdE j) = F (σ k) x₀ := fun k =>
    sum_dq_eq (hσmem k).1 (hse _ (hσmem k)) hCu.2.1 (fun y hy => heq y (hRU hy)) hx₀b
  simp_rw [heqk] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

theorem deriv_holLoc_two_of_linear [NeZero n] (hU : IsOpen U) (hα₀ : 0 < α) (hα₁ : α < 1)
    {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {u h : (E n) → ℝ}
    (ha : ∀ i j, HolLoc U α 1 (fun x => a x i j)) (hsym : ∀ x ∈ U, (a x).IsSymm)
    (hpd : ∀ x ∈ U, ∀ ξ : E n, ξ ≠ 0 → 0 < ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hu : HolLoc U α 2 u) (hh : HolLoc U α 1 h)
    (heq : ∀ x ∈ U, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (stdE i) (stdE j) = h x)
    (e : E n) :
    HolLoc U α 2 (fun x => fderiv ℝ u x e) ∧
      ∀ x ∈ U, ∑ i, ∑ j, a x i j *
        fderiv ℝ (fderiv ℝ (fun x => fderiv ℝ u x e)) x (stdE i) (stdE j) =
        fderiv ℝ h x e - ∑ i, ∑ j, fderiv ℝ (fun x => a x i j) x e *
          fderiv ℝ (fderiv ℝ u) x (stdE i) (stdE j) :=
  ⟨holLoc_two_of_local fun _ hx =>
      (linear_step_at hU hα₀ hα₁ ha hsym hpd hu hh heq e hx).1,
    fun _ hx => (linear_step_at hU hα₀ hα₁ ha hsym hpd hu hh heq e hx).2⟩

/-- **Linear interior bootstrap.** `a, h ∈ C^{k,α}_loc(U)`, `a` symmetric positive definite,
`u ∈ C^{2,α}_loc(U)` and `∑ a_ij D_ij u = h` give `u ∈ C^{k+2,α}_loc(U)`. -/
theorem holLoc_of_linear [NeZero n] (hU : IsOpen U) (hα₀ : 0 < α) (hα₁ : α < 1)
    {a : (E n) → Matrix (Fin n) (Fin n) ℝ} (hsym : ∀ x ∈ U, (a x).IsSymm)
    (hpd : ∀ x ∈ U, ∀ ξ : E n, ξ ≠ 0 → 0 < ∑ i, ∑ j, a x i j * ξ i * ξ j) (k : ℕ) :
    ∀ {u h : (E n) → ℝ}, (∀ i j, HolLoc U α k (fun x => a x i j)) → HolLoc U α 2 u →
      HolLoc U α k h →
      (∀ x ∈ U, ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x (stdE i) (stdE j) = h x) →
      HolLoc U α (k + 2) u := by
  have hα₁' : α ≤ 1 := hα₁.le
  induction k with
  | zero => exact fun _ hu _ _ => hu
  | succ k ih =>
    intro u h ha hu hh heq
    have ha1 : ∀ i j, HolLoc U α 1 (fun x => a x i j) := fun i j =>
      (ha i j).mono hU hα₀ hα₁' (by omega)
    have hh1 : HolLoc U α 1 h := hh.mono hU hα₀ hα₁' (by omega)
    have hak : ∀ i j, HolLoc U α k (fun x => a x i j) := fun i j =>
      (ha i j).mono_succ hU hα₀ hα₁'
    have huk : HolLoc U α (k + 2) u := ih hak hu (hh.mono_succ hU hα₀ hα₁') heq
    refine ⟨hu.1, fun e => ?_⟩
    obtain ⟨hue, heqe⟩ := deriv_holLoc_two_of_linear hU hα₀ hα₁ ha1 hsym hpd hu hh1 heq e
    refine ih hak hue ?_ heqe
    refine (hh.2 e).sub hU hα₀ hα₁' (HolLoc.sum hU _ fun i _ => HolLoc.sum hU _ fun j _ => ?_)
    exact ((ha i j).2 e).mul hU hα₀ hα₁' (huk.fderiv_fderiv hU hα₀ _ _)

end MongeAmpere

end
