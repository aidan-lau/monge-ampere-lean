/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.GlobalBallEstimate
public import MongeAmpere.Elliptic.LinearDirichlet.PolynomialApproximation
public import MongeAmpere.Elliptic.LinearDirichlet.PolynomialDirichlet
public import MongeAmpere.Dirichlet.Smooth.Continuity.C2AlphaCompactness
import MongeAmpere.ModelSolution.SmoothRescaling

/-!
# Existence for the linear Dirichlet problem on the unit ball

Step L8 of the linear Schauder theory used in the continuity method for (F7).
No Banach space of Hölder functions is built: every limit is taken by Arzelà–Ascoli in
`C^{2,α}` (`exists_limit_of_hasC2AlphaBound`), and every bound comes from the global a priori
estimate L7 (`exists_hasC2AlphaBound_ball_global`).

## Main results

* `cAlphaBound_linOp`: `‖linOp a b w‖_{C^α(B)} ≤ (2n² + 3n) κ ‖w‖_{C^{2,α}(B)}`.
* `exists_solution_of_tendsto`: a sequence with a common `C^{2,α}(B)` bound, zero on `∂B`, with
  `linOp a b w_k → h` pointwise in `B`, has a limit solving `linOp a b v = h`.
* `exists_laplace_dirichlet_ball`: `Δ v = h` for `C^α` data, from the polynomial problem (L3),
  polynomial approximation (L4) and L7.
* `homA`, `homB`, `linOp_hom`: the homotopy `L_s = (1 - s) Δ + s linOp a b`.
* `solvable_near`: one step of the method of continuity (Picard iteration
  `L_{s₀} v_{k+1} = h - (s - s₀) (L - Δ) v_k`, with a uniform `C^{2,α}` bound and geometric decay
  of the differences).
* `exists_linear_dirichlet_ball`: existence with the estimate `‖v‖_{C^{2,α}(B)} ≤ C ‖h‖_{C^α(B)}`;
  `eqOn_linear_dirichlet_ball`: uniqueness; `exists_linear_dirichlet_ball_bdry`: boundary data
  `φ ∈ C^{2,α}(B) ∩ C(B̄)`.
-/

@[expose] public section

open Set Metric Filter Topology

namespace MongeAmpere

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

section Operator

theorem holder2_hess_entry {V : Set (E n)} {w : (E n) → ℝ} {α A : ℝ}
    (hw : MongeAmpere.HasC2AlphaBound V w α A) (i j : Fin n) :
    Holder2 V (fun x => fderiv ℝ (fderiv ℝ w) x (stdE i) (stdE j)) α A A := fun x hx y hy => by
  obtain ⟨-, -, h3, h4⟩ := hw.2.2 x hx y hy
  refine ⟨(abs_bilin_stdE_le _ i j).trans h3, ?_⟩
  have := abs_bilin_stdE_le (fderiv ℝ (fderiv ℝ w) x - fderiv ℝ (fderiv ℝ w) y) i j
  simp only [sub_apply] at this
  exact this.trans h4

theorem holder2_grad_entry {w : (E n) → ℝ} {α A : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hw : MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) w α A) (i : Fin n) :
    Holder2 (ball (0 : E n) 1) (fun x => fderiv ℝ w x (stdE i)) α A (2 * A) :=
  fun p hp q hq => by
  have hb := hw.2.2 p hp q hq
  refine ⟨(abs_clm_stdE_le _ i).trans hb.2.1, ?_⟩
  have h1 := abs_clm_stdE_le (fderiv ℝ w p - fderiv ℝ w q) i
  simp only [sub_apply] at h1
  have h2 := norm_fderiv_sub_le_of_hess isOpen_ball (convex_ball 0 1) hw.2.1
    (fun z hz => (hw.2.2 z hz z hz).2.2.1) hp hq
  have hA : 0 ≤ A := (abs_nonneg _).trans hb.1
  have h3 := rpow_two_mul_le dist_nonneg (dist_le_two_of_mem_ball le_rfl hp hq) hα₀ hα₁
  rw [← dist_eq_norm p q] at h2
  calc _ ≤ A * dist p q := h1.trans h2
    _ ≤ A * (2 * dist p q ^ α) := mul_le_mul_of_nonneg_left h3 hA
    _ = 2 * A * dist p q ^ α := by ring

theorem linOp_eq_stdE (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n) (w : (E n) → ℝ)
    (x : E n) : linOp a b w x =
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ w) x (stdE i) (stdE j) +
        ∑ i, b x i * fderiv ℝ w x (stdE i) := rfl

/-- `‖linOp a b w‖_{C^α(B)} ≤ (2n² + 3n) κ ‖w‖_{C^{2,α}(B)}` for coefficients with
`C^α(B)` constant `κ`. -/
theorem cAlphaBound_linOp {α κ A : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hκ : 0 ≤ κ)
    {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {b : (E n) → E n} {w : (E n) → ℝ}
    (ha : ∀ i j, CAlphaBound (ball (0 : E n) 1) (fun x => a x i j) α κ)
    (hb : ∀ i, CAlphaBound (ball (0 : E n) 1) (fun x => b x i) α κ)
    (hw : MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) w α A) :
    CAlphaBound (ball (0 : E n) 1) (linOp a b w) α ((2 * n * n + 3 * n) * κ * A) := by
  have h0 : (0 : E n) ∈ ball (0 : E n) 1 := mem_ball_self one_pos
  have hA : 0 ≤ A := (abs_nonneg _).trans (hw.2.2 0 h0 0 h0).1
  have h1 := Holder2.sum (s := ball (0 : E n) 1) (α := α) Finset.univ
    (F := fun i x => ∑ j, a x i j * fderiv ℝ (fderiv ℝ w) x (stdE i) (stdE j))
    (Mi := fun _ => ∑ _j : Fin n, κ * A) (Hi := fun _ => ∑ _j : Fin n, (κ * A + κ * A))
    fun i _ => Holder2.sum Finset.univ fun j _ =>
      (Holder2.of_cAlphaBound (ha i j)).mul (holder2_hess_entry hw i j)
  have h2 := Holder2.sum (s := ball (0 : E n) 1) (α := α) Finset.univ
    (F := fun i x => b x i * fderiv ℝ w x (stdE i)) (Mi := fun _ => κ * A)
    (Hi := fun _ => κ * A + κ * (2 * A))
    fun i _ => (Holder2.of_cAlphaBound (hb i)).mul (holder2_grad_entry hα₀ hα₁ hw i)
  have h3 := h1.add h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hκA : 0 ≤ κ * A := mul_nonneg hκ hA
  have hM : (n : ℝ) * (n * (κ * A)) + n * (κ * A) ≤ (2 * n * n + 3 * n) * κ * A := by
    nlinarith [mul_nonneg (mul_nonneg hn hn) hκA, mul_nonneg hn hκA]
  have hH : (n : ℝ) * (n * (κ * A + κ * A)) + n * (κ * A + κ * (2 * A)) ≤
      (2 * n * n + 3 * n) * κ * A := by
    nlinarith [mul_nonneg (mul_nonneg hn hn) hκA, mul_nonneg hn hκA]
  intro x hx y hy
  obtain ⟨c1, c2⟩ := h3 x hx y hy
  rw [linOp_eq_stdE, linOp_eq_stdE]
  exact ⟨c1.trans hM, c2.trans (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg dist_nonneg _))⟩

theorem tendsto_clm_apply₂ {ι : Type*} {l : Filter ι}
    {T : ι → (E n) →L[ℝ] (E n) →L[ℝ] ℝ} {T₀ : (E n) →L[ℝ] (E n) →L[ℝ] ℝ}
    (hT : Tendsto T l (𝓝 T₀)) (v w : E n) : Tendsto (fun k => T k v w) l (𝓝 (T₀ v w)) := by
  have h1 : Tendsto (fun k => T k v) l (𝓝 (T₀ v)) :=
    ((ContinuousLinearMap.apply ℝ ((E n) →L[ℝ] ℝ) v).continuous.tendsto T₀).comp hT
  exact ((ContinuousLinearMap.apply ℝ ℝ w).continuous.tendsto (T₀ v)).comp h1

theorem tendsto_linOp {ι : Type*} {l : Filter ι} (a : (E n) → Matrix (Fin n) (Fin n) ℝ)
    (b : (E n) → E n) {w : ι → (E n) → ℝ} {v : (E n) → ℝ} {x : E n}
    (h1 : Tendsto (fun k => fderiv ℝ (w k) x) l (𝓝 (fderiv ℝ v x)))
    (h2 : Tendsto (fun k => fderiv ℝ (fderiv ℝ (w k)) x) l (𝓝 (fderiv ℝ (fderiv ℝ v) x))) :
    Tendsto (fun k => linOp a b (w k) x) l (𝓝 (linOp a b v x)) := by
  simp only [linOp_eq_stdE]
  refine Tendsto.add (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_)
    (tendsto_finsetSum _ fun i _ => ?_)
  · exact (tendsto_clm_apply₂ h2 _ _).const_mul _
  · exact (((ContinuousLinearMap.apply ℝ ℝ (stdE i)).continuous.tendsto _).comp h1).const_mul _

/-- **Limits of approximate solutions.** -/
theorem exists_solution_of_tendsto {α A : ℝ} (hα : 0 < α)
    {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {b : (E n) → E n} {h : (E n) → ℝ}
    {w : ℕ → (E n) → ℝ} (hwc : ∀ k, ContinuousOn (w k) (closedBall (0 : E n) 1))
    (hw : ∀ k, MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) (w k) α A)
    (hw0 : ∀ k, ∀ x : E n, ‖x‖ = 1 → w k x = 0)
    (hL : ∀ x ∈ ball (0 : E n) 1, Tendsto (fun k => linOp a b (w k) x) atTop (𝓝 (h x))) :
    ∃ v : (E n) → ℝ, ContinuousOn v (closedBall (0 : E n) 1) ∧
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) v α A ∧
      (∀ x : E n, ‖x‖ = 1 → v x = 0) ∧ ∀ x ∈ ball (0 : E n) 1, linOp a b v x = h x := by
  have hcl : closure (ball (0 : E n) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  obtain ⟨φ, hφ, v, hvc, hv, hunif, hder⟩ := exists_limit_of_hasC2AlphaBound isBounded_ball
    (convex_ball (0 : E n) 1) hα (w := w) (fun k => by rw [hcl]; exact hwc k) hw
  rw [hcl] at hvc hunif
  refine ⟨v, hvc, hv, fun x hx => ?_, fun x hx => ?_⟩
  · have hxB : x ∈ closedBall (0 : E n) 1 := by rw [mem_closedBall, dist_zero_right, hx]
    have h1 := hunif.tendsto_at hxB
    have e : (fun k => w (φ k) x) = fun _ => 0 := funext fun k => hw0 _ x hx
    rw [e] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · exact tendsto_nhds_unique (tendsto_linOp a b (hder x hx).1 (hder x hx).2)
      ((hL x hx).comp hφ.tendsto_atTop)

end Operator

section Laplace

theorem cAlphaBound_one_entry {s : Set (E n)} {α : ℝ} (i j : Fin n) :
    CAlphaBound s (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) i j) α 1 :=
  CAlphaBound.const (by rw [Matrix.one_apply]; split_ifs <;> norm_num)

theorem cAlphaBound_zero_entry {s : Set (E n)} {α : ℝ} (i : Fin n) :
    CAlphaBound s (fun _ => ((0 : E n) : E n) i) α 1 :=
  CAlphaBound.const (by simp)

theorem tendsto_of_abs_sub_le {f : ℕ → ℝ} {c : ℝ}
    (hf : ∀ k : ℕ, |f k - c| ≤ 1 / ((k : ℝ) + 1)) : Tendsto f atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => (Real.norm_eq_abs _).le.trans (hf k))
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- **The Laplacian with `C^α` data on the unit ball.** -/
theorem exists_laplace_dirichlet_ball [NeZero n] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : (E n) → ℝ) (K : ℝ), CAlphaBound (ball (0 : E n) 1) h α K →
      ∃ v : (E n) → ℝ, ContinuousOn v (closedBall (0 : E n) 1) ∧
        MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) v α (C * K) ∧
        (∀ x : E n, ‖x‖ = 1 → v x = 0) ∧
        ∀ x ∈ ball (0 : E n) 1,
          linOp (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0) v x = h x := by
  obtain ⟨C, hC0, hC⟩ := exists_hasC2AlphaBound_ball_global (n := n) hα₀ hα₁ one_pos
  refine ⟨2 * C, by positivity, fun h K hh => ?_⟩
  have h0 : (0 : E n) ∈ ball (0 : E n) 1 := mem_ball_self one_pos
  have hK : 0 ≤ K := hh.nonneg h0
  obtain ⟨g, hg, hgh⟩ := hh.exists_extension hα₀ hα₁.le hK
  have hgB : CAlphaBound (closedBall (0 : E n) 1) g α K := hg.mono_set (subset_univ _)
  have happ := fun k : ℕ => exists_poly_approx hα₀ hα₁.le hgB
    (ε := 1 / ((k : ℝ) + 1)) (by positivity)
  choose p hp1 hp2 using happ
  have hsol := fun k => exists_poly_dirichlet_ball (p k)
  choose q hq1 hq2 hq3 using hsol
  set w : ℕ → (E n) → ℝ := fun k => polyEval (polyRho * q k) with hw
  have hwB : ∀ k, MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) (w k) α (C * (2 * K)) := by
    intro k
    obtain ⟨A, hA⟩ := exists_hasC2AlphaBound_of_contDiffOn isOpen_univ
      ((hq1 k).of_le (by norm_num)).contDiffOn (subset_univ (closedBall (0 : E n) 1))
      (c := 0) (R := 1) hα₀.le hα₁.le
    refine hC (fun _ => 1) (fun _ => 0) (w k) (polyEval (p k)) (2 * K)
      (fun _ _ => Matrix.isSymm_one) (fun _ _ ξ => elliptic_one ξ)
      (fun i j => by rw [inv_one]; exact cAlphaBound_one_entry i j)
      (fun i => by rw [inv_one]; exact cAlphaBound_zero_entry i) ⟨A, hA⟩
      (hq1 k).continuous.continuousOn
      (fun x hx => hq3 k x (by rw [mem_sphere_zero_iff_norm]; exact hx))
      (fun x _ => by rw [linOp_one_zero]; exact hq2 k x)
      ((hp1 k).mono_set ball_subset_closedBall)
  obtain ⟨v, hvc, hv, hv0, hvL⟩ := exists_solution_of_tendsto hα₀
    (a := fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (b := fun _ => 0) (h := h) (w := w)
    (fun k => (hq1 k).continuous.continuousOn) hwB
    (fun k x hx => hq3 k x (by rw [mem_sphere_zero_iff_norm]; exact hx))
    (fun x hx => by
      refine tendsto_of_abs_sub_le fun k => ?_
      rw [linOp_one_zero, hq2 k x, hgh hx]
      exact hp2 k x (ball_subset_closedBall hx))
  exact ⟨v, hvc, hasC2AlphaBound_mono_const hv (le_of_eq (by ring)), hv0, hvL⟩

end Laplace

section Homotopy

/-- The coefficient matrix `(1 - s) I + s a x` of the homotopy `L_s = (1 - s) Δ + s linOp a b`. -/
noncomputable def homA (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (x : E n) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 - s) • (1 : Matrix (Fin n) (Fin n) ℝ) + s • a x

/-- The first-order coefficient `s b x` of the homotopy. -/
noncomputable def homB (b : (E n) → E n) (s : ℝ) (x : E n) : E n := s • b x

theorem linOp_hom (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n) (s : ℝ)
    (w : (E n) → ℝ) (x : E n) :
    linOp (homA a s) (homB b s) w x =
      (1 - s) * linOp (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0) w x +
        s * linOp a b w x := by
  rw [linOp_eq_stdE, linOp_eq_stdE, linOp_eq_stdE]
  have e1 : ∑ i, ∑ j, homA a s x i j * fderiv ℝ (fderiv ℝ w) x (stdE i) (stdE j) =
      (1 - s) * ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j *
          fderiv ℝ (fderiv ℝ w) x (stdE i) (stdE j) +
        s * ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ w) x (stdE i) (stdE j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [homA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have e2 : ∑ i, homB b s x i * fderiv ℝ w x (stdE i) =
      s * ∑ i, b x i * fderiv ℝ w x (stdE i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [homB, PiLp.smul_apply, smul_eq_mul]
    ring
  have e3 : ∑ i, ((fun _ => (0 : E n)) x) i * fderiv ℝ w x (stdE i) = 0 := by simp
  rw [e1, e2, e3]
  ring

theorem sum_homA_mul (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (x ξ : E n) :
    ∑ i, ∑ j, homA a s x i j * ξ i * ξ j =
      (1 - s) * ‖ξ‖ ^ 2 + s * ∑ i, ∑ j, a x i j * ξ i * ξ j := by
  rw [← sum_one_mul_mul ξ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [homA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The homotopy coefficients satisfy the hypotheses of L7 with `θ` replaced by `min 1 θ`. -/
theorem hom_coeff {α θ s : ℝ} (hθ : 0 < θ) (hs : s ∈ Icc (0 : ℝ) 1) {S : Set (E n)}
    {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {b : (E n) → E n}
    (hsym : ∀ x ∈ S, (a x).IsSymm)
    (hell : ∀ x ∈ S, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (ha : ∀ i j, CAlphaBound S (fun x => a x i j) α θ⁻¹)
    (hb : ∀ i, CAlphaBound S (fun x => b x i) α θ⁻¹) :
    (∀ x ∈ S, (homA a s x).IsSymm) ∧
      (∀ x ∈ S, ∀ ξ : E n, min 1 θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, homA a s x i j * ξ i * ξ j) ∧
      (∀ i j, CAlphaBound S (fun x => homA a s x i j) α (min 1 θ)⁻¹) ∧
      (∀ i, CAlphaBound S (fun x => homB b s x i) α (min 1 θ)⁻¹) := by
  obtain ⟨hs0, hs1⟩ := hs
  have hm0 : 0 < min 1 θ := lt_min one_pos hθ
  have hm1 : min 1 θ ≤ 1 := min_le_left _ _
  have hmθ : min 1 θ ≤ θ := min_le_right _ _
  have hi1 : 1 ≤ (min 1 θ)⁻¹ := (one_le_inv₀ hm0).2 hm1
  have hiθ : θ⁻¹ ≤ (min 1 θ)⁻¹ := inv_anti₀ hm0 hmθ
  have hθi : 0 ≤ θ⁻¹ := inv_nonneg.2 hθ.le
  have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs1
  refine ⟨fun x hx => (Matrix.isSymm_one.smul _).add ((hsym x hx).smul _), fun x hx ξ => ?_,
    fun i j => ?_, fun i => ?_⟩
  · rw [sum_homA_mul]
    have h1 := mul_le_mul_of_nonneg_left (hell x hx ξ) hs0
    have hX : 0 ≤ ‖ξ‖ ^ 2 := by positivity
    have h2 : (1 - s) * (min 1 θ * ‖ξ‖ ^ 2) ≤ (1 - s) * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hX hm1) h1s
    have h3 : s * (min 1 θ * ‖ξ‖ ^ 2) ≤ s * (θ * ‖ξ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmθ hX) hs0
    nlinarith
  · have e : (fun x => homA a s x i j) =
        fun x => (1 - s) * (1 : Matrix (Fin n) (Fin n) ℝ) i j + s * a x i j :=
      funext fun x => by simp only [homA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [e]
    have hc : |(1 - s) * (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 - s := by
      rw [abs_mul, abs_of_nonneg h1s]
      exact mul_le_of_le_one_right h1s (by rw [Matrix.one_apply]; split_ifs <;> norm_num)
    refine ((CAlphaBound.const (α := α) (s := S) hc).add ((ha i j).const_mul s)).mono ?_
    rw [abs_of_nonneg hs0]
    nlinarith
  · have e : (fun x => homB b s x i) = fun x => s * b x i :=
      funext fun x => by simp only [homB, PiLp.smul_apply, smul_eq_mul]
    rw [e]
    refine ((hb i).const_mul s).mono ?_
    rw [abs_of_nonneg hs0]
    exact (mul_le_of_le_one_left hθi hs1).trans hiθ

end Homotopy

section Continuity

/-- **One step of the method of continuity.** If `L_{s₀}` is solvable for all `C^α(B)` data
(zero boundary values), so is `L_s` for `|s - s₀| ≤ δ`; `δ` depends only on `n, α, θ`. -/
theorem solvable_near [NeZero n] {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n),
      (∀ x ∈ closedBall (0 : E n) 1, (a x).IsSymm) →
      (∀ x ∈ closedBall (0 : E n) 1, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (closedBall (0 : E n) 1) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (closedBall (0 : E n) 1) (fun x => b x i) α θ⁻¹) →
      ∀ s₀ s : ℝ, s₀ ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 → |s - s₀| ≤ δ →
      (∀ (h : (E n) → ℝ) (K : ℝ), CAlphaBound (ball (0 : E n) 1) h α K →
        ∃ v : (E n) → ℝ, ContinuousOn v (closedBall (0 : E n) 1) ∧
          (∃ A, MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) v α A) ∧
          (∀ x : E n, ‖x‖ = 1 → v x = 0) ∧
          ∀ x ∈ ball (0 : E n) 1, linOp (homA a s₀) (homB b s₀) v x = h x) →
      ∀ (h : (E n) → ℝ) (K : ℝ), CAlphaBound (ball (0 : E n) 1) h α K →
        ∃ v : (E n) → ℝ, ContinuousOn v (closedBall (0 : E n) 1) ∧
          (∃ A, MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) v α A) ∧
          (∀ x : E n, ‖x‖ = 1 → v x = 0) ∧
          ∀ x ∈ ball (0 : E n) 1, linOp (homA a s) (homB b s) v x = h x := by
  set m := min 1 θ with hm
  have hm0 : 0 < m := lt_min one_pos hθ
  have hi1 : 1 ≤ m⁻¹ := (one_le_inv₀ hm0).2 (min_le_left _ _)
  have hiθ : θ⁻¹ ≤ m⁻¹ := inv_anti₀ hm0 (min_le_right _ _)
  obtain ⟨C, hC0, hC⟩ := exists_hasC2AlphaBound_ball_global (n := n) hα₀ hα₁ hm0
  set M := 2 * ((2 * n * n + 3 * n) * m⁻¹) with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨1 / (2 * (C * M + 1)), by positivity, ?_⟩
  intro a b hsym hell ha hb s₀ s hs₀ hs hδ hS h K hh
  obtain ⟨sym0, ell0, ha0, hb0⟩ := hom_coeff (s := s₀) hθ hs₀ hsym hell ha hb
  have hBc : ball (0 : E n) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hmi : 0 ≤ m⁻¹ := inv_nonneg.2 hm0.le
  have haB : ∀ i j, CAlphaBound (ball (0 : E n) 1) (fun x => a x i j) α m⁻¹ :=
    fun i j => ((ha i j).mono_set hBc).mono hiθ
  have hbB : ∀ i, CAlphaBound (ball (0 : E n) 1) (fun x => b x i) α m⁻¹ :=
    fun i => ((hb i).mono_set hBc).mono hiθ
  -- the perturbation `P = linOp a b - Δ`
  set P : ((E n) → ℝ) → (E n) → ℝ := fun w x =>
    linOp a b w x - linOp (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) (fun _ => 0) w x with hP
  have hPb : ∀ w A, MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) w α A →
      CAlphaBound (ball (0 : E n) 1) (P w) α (M * A) := by
    intro w A hw
    have h1 := cAlphaBound_linOp hα₀ hα₁.le hmi haB hbB hw
    have h2 := cAlphaBound_linOp (a := fun _ => (1 : Matrix (Fin n) (Fin n) ℝ))
      (b := fun _ => 0) hα₀ hα₁.le hmi (fun i j => (cAlphaBound_one_entry i j).mono hi1)
      (fun i => (cAlphaBound_zero_entry i).mono hi1) hw
    exact (h1.sub h2).mono (le_of_eq (by rw [hM]; ring))
  have hPsub : ∀ w₁ w₂ A₁ A₂,
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) w₁ α A₁ →
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) w₂ α A₂ → ∀ x ∈ ball (0 : E n) 1,
      P (fun y => w₁ y - w₂ y) x = P w₁ x - P w₂ x := by
    intro w₁ w₂ A₁ A₂ h₁ h₂ x hx
    have c₁ := h₁.2.1.contDiffAt (isOpen_ball.mem_nhds hx)
    have c₂ := h₂.2.1.contDiffAt (isOpen_ball.mem_nhds hx)
    simp only [hP]
    rw [linOp_sub _ _ c₁ c₂, linOp_sub _ _ c₁ c₂]
    ring
  have hLs : ∀ w x, linOp (homA a s) (homB b s) w x =
      linOp (homA a s₀) (homB b s₀) w x + (s - s₀) * P w x := by
    intro w x
    rw [linOp_hom, linOp_hom]
    simp only [hP]
    ring
  -- smallness of the step
  have hq : C * (M * |s - s₀|) ≤ 1 / 2 := by
    have hCM : 0 ≤ C * M := mul_nonneg hC0 hM0
    have hd0 : 0 ≤ |s - s₀| := abs_nonneg _
    calc C * (M * |s - s₀|) = (C * M) * |s - s₀| := by ring
      _ ≤ (C * M) * (1 / (2 * (C * M + 1))) := mul_le_mul_of_nonneg_left hδ hCM
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          nlinarith
  have h0 : (0 : E n) ∈ ball (0 : E n) 1 := mem_ball_self one_pos
  have hK : 0 ≤ K := hh.nonneg h0
  set B := 2 * C * K with hB
  have hB0 : 0 ≤ B := by positivity
  choose! sol hsol using hS
  set K' := K + |s - s₀| * (M * B) with hK'
  set g : ((E n) → ℝ) → (E n) → ℝ := fun w x => h x - (s - s₀) * P w x with hg
  have hgC : ∀ w, MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) w α B →
      CAlphaBound (ball (0 : E n) 1) (g w) α K' := fun w hw =>
    hh.sub ((hPb w B hw).const_mul (s - s₀))
  -- the Picard sequence `L_{s₀} v_{k+1} = h - (s - s₀) P v_k`
  let v : ℕ → (E n) → ℝ := fun k =>
    Nat.rec (motive := fun _ => (E n) → ℝ) (sol h K) (fun _ w => sol (g w) K') k
  have hv0 : v 0 = sol h K := rfl
  have hvs : ∀ k, v (k + 1) = sol (g (v k)) K' := fun k => rfl
  have hgood : ∀ k, ContinuousOn (v k) (closedBall (0 : E n) 1) ∧
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) (v k) α B ∧
      (∀ x : E n, ‖x‖ = 1 → v k x = 0) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨c, hA, z, e⟩ := hsol h K hh
      rw [hv0]
      refine ⟨c, hasC2AlphaBound_mono_const (hC _ _ _ h K sym0 ell0 ha0 hb0 hA c z e hh) ?_, z⟩
      rw [hB]; nlinarith [mul_nonneg hC0 hK]
    | succ k ih =>
      obtain ⟨c, hA, z, e⟩ := hsol (g (v k)) K' (hgC _ ih.2.1)
      rw [hvs]
      refine ⟨c, hasC2AlphaBound_mono_const
        (hC _ _ _ _ K' sym0 ell0 ha0 hb0 hA c z e (hgC _ ih.2.1)) ?_, z⟩
      have e1 : C * K' = C * K + (C * (M * |s - s₀|)) * B := by rw [hK']; ring
      rw [e1]
      have := mul_le_mul_of_nonneg_right hq hB0
      have e2 : C * K = B / 2 := by rw [hB]; ring
      linarith
  have heq : ∀ k, ∀ x ∈ ball (0 : E n) 1,
      linOp (homA a s₀) (homB b s₀) (v (k + 1)) x = g (v k) x := fun k x hx => by
    rw [hvs]; exact (hsol (g (v k)) K' (hgC _ (hgood k).2.1)).2.2.2 x hx
  -- geometric decay of the differences
  have hdiff : ∀ k, MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1)
      (fun x => v (k + 1) x - v k x) α (2 * B * (1 / 2) ^ k) := by
    intro k
    induction k with
    | zero =>
      exact hasC2AlphaBound_mono_const (hasC2AlphaBound_sub (hgood 1).2.1 (hgood 0).2.1)
        (le_of_eq (by ring))
    | succ k ih =>
      have hc := fun x (hx : x ∈ ball (0 : E n) 1) j =>
        (hgood j).2.1.2.1.contDiffAt (isOpen_ball.mem_nhds hx)
      have hL : ∀ x ∈ ball (0 : E n) 1,
          linOp (homA a s₀) (homB b s₀) (fun y => v (k + 2) y - v (k + 1) y) x =
            -(s - s₀) * P (fun y => v (k + 1) y - v k y) x := by
        intro x hx
        rw [linOp_sub _ _ (hc x hx (k + 2)) (hc x hx (k + 1)), heq (k + 1) x hx, heq k x hx,
          hPsub _ _ _ _ (hgood (k + 1)).2.1 (hgood k).2.1 x hx]
        simp only [hg]
        ring
      have hR := (hPb _ _ ih).const_mul (-(s - s₀))
      have hbd := hC _ _ _ _ _ sym0 ell0 ha0 hb0
        ⟨B + B, hasC2AlphaBound_sub (hgood (k + 2)).2.1 (hgood (k + 1)).2.1⟩
        ((hgood (k + 2)).1.sub (hgood (k + 1)).1)
        (fun x hx => by
          simp only [(hgood (k + 2)).2.2 x hx, (hgood (k + 1)).2.2 x hx, sub_self]) hL hR
      refine hasC2AlphaBound_mono_const hbd ?_
      rw [abs_neg]
      have hX : 0 ≤ 2 * B * (1 / 2 : ℝ) ^ k := by positivity
      have := mul_le_mul_of_nonneg_right hq hX
      calc C * (|s - s₀| * (M * (2 * B * (1 / 2) ^ k))) =
            C * (M * |s - s₀|) * (2 * B * (1 / 2) ^ k) := by ring
        _ ≤ 1 / 2 * (2 * B * (1 / 2) ^ k) := this
        _ = 2 * B * (1 / 2) ^ (k + 1) := by ring
  -- `L_s v_{k+1} → h`
  have hlim : ∀ x ∈ ball (0 : E n) 1,
      Tendsto (fun k => linOp (homA a s) (homB b s) (v (k + 1)) x) atTop (𝓝 (h x)) := by
    intro x hx
    have hbd : ∀ k, |linOp (homA a s) (homB b s) (v (k + 1)) x - h x| ≤
        |s - s₀| * (M * (2 * B)) * (1 / 2) ^ k := by
      intro k
      have e : linOp (homA a s) (homB b s) (v (k + 1)) x - h x =
          (s - s₀) * P (fun y => v (k + 1) y - v k y) x := by
        rw [hLs, heq k x hx, hPsub _ _ _ _ (hgood (k + 1)).2.1 (hgood k).2.1 x hx]
        simp only [hg]
        ring
      rw [e, abs_mul]
      have := (hPb _ _ (hdiff k)).abs_le hx
      calc |s - s₀| * |P (fun y => v (k + 1) y - v k y) x| ≤
            |s - s₀| * (M * (2 * B * (1 / 2) ^ k)) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = |s - s₀| * (M * (2 * B)) * (1 / 2) ^ k := by ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun k : ℕ => |s - s₀| * (M * (2 * B)) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (|s - s₀| * (M * (2 * B)))
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun k => (Real.norm_eq_abs _).le.trans (hbd k)) ht
  obtain ⟨w, hwc, hw, hw0, hwL⟩ := exists_solution_of_tendsto hα₀ (w := fun k => v (k + 1))
    (fun k => (hgood (k + 1)).1) (fun k => (hgood (k + 1)).2.1) (fun k => (hgood (k + 1)).2.2)
    hlim
  exact ⟨w, hwc, ⟨B, hw⟩, hw0, hwL⟩

end Continuity

section Main

/-- **Existence for the linear Dirichlet problem on the unit ball (L8)**, with the global
estimate: for `a` symmetric, `θ`-elliptic, `a, b ∈ C^α(B̄)` and `h ∈ C^α(B)` there is
`v ∈ C^{2,α}(B) ∩ C(B̄)`, `v = 0` on `∂B`, with `linOp a b v = h` in `B` and
`‖v‖_{C^{2,α}(B)} ≤ C ‖h‖_{C^α(B)}`. -/
theorem exists_linear_dirichlet_ball [NeZero n] {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n)
      (h : (E n) → ℝ) (K : ℝ),
      (∀ x ∈ closedBall (0 : E n) 1, (a x).IsSymm) →
      (∀ x ∈ closedBall (0 : E n) 1, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (closedBall (0 : E n) 1) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (closedBall (0 : E n) 1) (fun x => b x i) α θ⁻¹) →
      CAlphaBound (ball (0 : E n) 1) h α K →
      ∃ v : (E n) → ℝ, ContinuousOn v (closedBall (0 : E n) 1) ∧
        MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) v α (C * K) ∧
        (∀ x : E n, ‖x‖ = 1 → v x = 0) ∧ ∀ x ∈ ball (0 : E n) 1, linOp a b v x = h x := by
  obtain ⟨C, hC0, hC⟩ := exists_hasC2AlphaBound_ball_global (n := n) hα₀ hα₁ hθ
  obtain ⟨CΔ, -, hΔ⟩ := exists_laplace_dirichlet_ball (n := n) hα₀ hα₁
  obtain ⟨δ, hδ, hstep⟩ := solvable_near (n := n) hα₀ hα₁ hθ
  refine ⟨C, hC0, fun a b h K hsym hell ha hb hh => ?_⟩
  have key : ∀ m : ℕ, ∀ s ∈ Icc (0 : ℝ) 1, s ≤ m * δ →
      ∀ (h : (E n) → ℝ) (K : ℝ), CAlphaBound (ball (0 : E n) 1) h α K →
        ∃ v : (E n) → ℝ, ContinuousOn v (closedBall (0 : E n) 1) ∧
          (∃ A, MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) v α A) ∧
          (∀ x : E n, ‖x‖ = 1 → v x = 0) ∧
          ∀ x ∈ ball (0 : E n) 1, linOp (homA a s) (homB b s) v x = h x := by
    intro m
    induction m with
    | zero =>
      intro s hs hsm h' K' hh'
      have hs0 : s = 0 := le_antisymm (by simpa using hsm) hs.1
      obtain ⟨v, hvc, hv, hv0, hvL⟩ := hΔ h' K' hh'
      refine ⟨v, hvc, ⟨_, hv⟩, hv0, fun x hx => ?_⟩
      rw [linOp_hom, hvL x hx, hs0]
      ring
    | succ m ih =>
      intro s hs hsm
      by_cases hle : s ≤ m * δ
      · exact ih s hs hle
      replace hle := not_le.1 hle
      have hs₀ : (m : ℝ) * δ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, hle.le.trans hs.2⟩
      refine hstep a b hsym hell ha hb (m * δ) s hs₀ hs ?_ (ih _ hs₀ le_rfl)
      rw [abs_of_nonneg (by linarith)]
      push_cast at hsm
      linarith
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / δ)
  have h1 : (1 : ℝ) ≤ m * δ := by
    rw [div_le_iff₀ hδ] at hm; linarith
  obtain ⟨v, hvc, ⟨A, hA⟩, hv0, hvL⟩ := key m 1 ⟨zero_le_one, le_rfl⟩ h1 h K hh
  have hvL' : ∀ x ∈ ball (0 : E n) 1, linOp a b v x = h x := fun x hx => by
    rw [← hvL x hx, linOp_hom]; ring
  exact ⟨v, hvc, hC a b v h K hsym hell ha hb ⟨A, hA⟩ hvc hv0 hvL' hh, hv0, hvL'⟩

/-- **Uniqueness (L1)** among `C(B̄) ∩ C²(B)` functions with the same boundary values. -/
theorem eqOn_linear_dirichlet_ball [NeZero n] {θ B : ℝ} (hθ : 0 < θ)
    {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {b : (E n) → E n} {u v h : (E n) → ℝ}
    (hell : ∀ x ∈ ball (0 : E n) 1, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ ball (0 : E n) 1, ∀ i, |b x i| ≤ B)
    (huc : ContinuousOn u (closedBall (0 : E n) 1)) (hu : ContDiffOn ℝ 2 u (ball (0 : E n) 1))
    (hvc : ContinuousOn v (closedBall (0 : E n) 1)) (hv : ContDiffOn ℝ 2 v (ball (0 : E n) 1))
    (hLu : ∀ x ∈ ball (0 : E n) 1, linOp a b u x = h x)
    (hLv : ∀ x ∈ ball (0 : E n) 1, linOp a b v x = h x)
    (hbd : ∀ x : E n, ‖x‖ = 1 → u x = v x) : EqOn u v (closedBall (0 : E n) 1) := by
  have hcl : closure (ball (0 : E n) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  rw [← hcl] at huc hvc ⊢
  refine eqOn_of_linOp_eq isOpen_ball isBounded_ball hθ hell hb huc hu hvc hv
    (fun x hx => by rw [hLu x hx, hLv x hx]) (fun x hx => hbd x ?_)
  rwa [frontier_ball (0 : E n) one_ne_zero, mem_sphere_zero_iff_norm] at hx

/-- **Existence with boundary data** `φ ∈ C^{2,α}(B) ∩ C(B̄)`, by subtracting `φ`. -/
theorem exists_linear_dirichlet_ball_bdry [NeZero n] {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n)
      (h φ : (E n) → ℝ) (K : ℝ),
      (∀ x ∈ closedBall (0 : E n) 1, (a x).IsSymm) →
      (∀ x ∈ closedBall (0 : E n) 1, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (closedBall (0 : E n) 1) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (closedBall (0 : E n) 1) (fun x => b x i) α θ⁻¹) →
      CAlphaBound (ball (0 : E n) 1) h α K →
      ContinuousOn φ (closedBall (0 : E n) 1) →
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) φ α K →
      ∃ v : (E n) → ℝ, ContinuousOn v (closedBall (0 : E n) 1) ∧
        MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) v α (C * K) ∧
        (∀ x : E n, ‖x‖ = 1 → v x = φ x) ∧ ∀ x ∈ ball (0 : E n) 1, linOp a b v x = h x := by
  obtain ⟨C, hC0, hC⟩ := exists_linear_dirichlet_ball (n := n) hα₀ hα₁ hθ
  set Mθ := (2 * n * n + 3 * n) * θ⁻¹ with hMθ
  have hMθ0 : 0 ≤ Mθ := by positivity
  refine ⟨C * (1 + Mθ) + 1, by positivity, fun a b h φ K hsym hell ha hb hh hφc hφ => ?_⟩
  have hBc : ball (0 : E n) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hLφ := cAlphaBound_linOp hα₀ hα₁.le (inv_nonneg.2 hθ.le)
    (fun i j => (ha i j).mono_set hBc) (fun i => (hb i).mono_set hBc) hφ
  obtain ⟨u, huc, hu, hu0, huL⟩ := hC a b (fun x => h x - linOp a b φ x) (K + Mθ * K) hsym hell
    ha hb (hh.sub (hLφ.mono (le_of_eq (by rw [hMθ]))))
  refine ⟨fun x => u x + φ x, huc.add hφc, hasC2AlphaBound_mono_const (hasC2AlphaBound_add hu hφ)
    (le_of_eq (by ring)), fun x hx => by simp only [hu0 x hx, zero_add], fun x hx => ?_⟩
  rw [linOp_add a b (hu.2.1.contDiffAt (isOpen_ball.mem_nhds hx))
    (hφ.2.1.contDiffAt (isOpen_ball.mem_nhds hx)), huL x hx]
  ring

end Main

end MongeAmpere

end
