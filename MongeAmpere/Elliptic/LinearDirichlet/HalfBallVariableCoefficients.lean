/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.BallExistence
import MongeAmpere.ModelSolution.SmoothRescaling

/-!
# The absorbed boundary estimate on the half ball with variable coefficients

Estimate (R2) of the linear Schauder theory used in the continuity method for (F7), needed by the
boundary regularity bootstrap
(`Dirichlet/Smooth/BoundaryRegularity/TangentialDifferenceQuotient.lean`). Route: Giaquinta
iteration over radii `t_i = 3/4 - 2^{-(i+2)}` of the one-step estimate
`[u]_{2,α; B_t⁺} ≤ 2^{-(γ+2)} [u]_{2,α; B_s⁺} + D (|u|₀ + ‖f‖_α) / (s - t)^γ`, itself obtained from
the frozen boundary estimate (L6c, translated along the flat boundary), the interior estimate (L7's
`exists_interior_holder`, on an arbitrary open set) and interpolation on the convex set `B_s⁺` with
explicit dependence on the parameter (`γ = 3 + 2m`, `m α ≥ 3`).

## Main results

* `exists_interior_holder_set`, `hasC2AlphaBound_translate`, `linOp_translate`,
  `exists_hasC2AlphaBound_halfBall_frozen_at` (frozen estimate at any `x₀` with `⟪x₀, e⟫ = 0`).
* `halfBall_interp`, `exists_halfBall_pairs`, `step_arith`, `step_scalars`,
  `exists_halfBall_step` (one step), `hasC2AlphaBound_of_forall_geom`.
* `exists_hasC2AlphaBound_halfBall_var` (R2) and its rescaled form
  `exists_hasC2AlphaBound_halfBall_var_ball` (on `B_r(x₀)⁺`, constant divided by `r^{2+α}`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace MongeAmpere

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

section Interior

/-- `exists_interior_holder` on an arbitrary set `V ⊇ B_r(x₀)` instead of the unit ball. -/
theorem exists_interior_holder_set [NeZero n] {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : Set (E n)) (x₀ : E n) (r : ℝ), 0 < r → r ≤ 1 → ball x₀ r ⊆ V →
      ∀ (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n) (u h : (E n) → ℝ)
        (A N0 N2 K : ℝ),
      (∀ x ∈ V, (a x).IsSymm) →
      (∀ x ∈ V, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound V (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound V (fun x => b x i) α θ⁻¹) →
      MongeAmpere.HasC2AlphaBound V u α A →
      (∀ x ∈ V, linOp a b u x = h x) → CAlphaBound V h α K →
      (∀ x ∈ V, |u x| ≤ N0) →
      (∀ x ∈ V, ‖fderiv ℝ u x‖ ≤ N2 ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ N2) →
      ∀ x ∈ ball x₀ (r / 2), ∀ y ∈ ball x₀ (r / 2),
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          C * (N0 / r ^ 3 + K + 3 * n * θ⁻¹ * N2) * dist x y ^ α := by
  set κ := θ⁻¹ with hκ
  have hκ0 : 0 < κ := inv_pos.2 hθ
  set θ' := θ / (2 * (n * n + 1)) with hθ'
  have hθ'0 : 0 < θ' := by positivity
  have hθ'inv : θ'⁻¹ = 2 * (n * n + 1) * κ := by rw [hθ', hκ]; field_simp
  have hθ'le : θ' ≤ θ := div_le_self hθ.le (by have := mul_self_nonneg (n : ℝ); linarith)
  obtain ⟨c1, c2⟩ := interior_const_le (Nat.cast_nonneg n) hκ0.le
  obtain ⟨C, hC⟩ := exists_hasC2AlphaBound_of_nondivergence_rhs_ball (n := n) hα₀ hα₁ hθ'0
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro V x₀ r hr hr1 hsub a b u h A N0 N2 K hsym hell ha hb hu heq hh hN0 hN x hx y hy
  set W := ball x₀ (3 / 4 * r) with hW
  have hWB : W ⊆ V := (ball_subset_ball (by linarith)).trans hsub
  have hWo : IsOpen W := isOpen_ball
  have hWc : Convex ℝ W := convex_ball _ _
  have hx₀ : x₀ ∈ W := mem_ball_self (by positivity)
  have hN0' : 0 ≤ N0 := (abs_nonneg _).trans (hN0 _ (hWB hx₀))
  have hN2' : 0 ≤ N2 := (norm_nonneg _).trans (hN _ (hWB hx₀)).1
  have hK0 : 0 ≤ K := hh.nonneg (hWB hx₀)
  have hdist : ∀ p ∈ W, ∀ q ∈ W, dist p q ≤ 2 := fun p hp q hq => by
    have h1 := mem_ball.1 hp; have h2 := mem_ball.1 hq
    calc dist p q ≤ dist p x₀ + dist q x₀ := dist_triangle_right _ _ _
      _ ≤ 2 := by linarith
  -- the right-hand side `f = h - b · Du`
  have hD1 : ∀ i, Holder2 W (fun p => fderiv ℝ u p (stdE i)) α N2 (2 * N2) := by
    intro i p hp q hq
    refine ⟨(abs_clm_stdE_le _ i).trans (hN p (hWB hp)).1, ?_⟩
    have := abs_clm_stdE_le (fderiv ℝ u p - fderiv ℝ u q) i
    simp only [sub_apply] at this
    refine this.trans ((norm_fderiv_sub_le_of_hess hWo hWc (hu.2.1.mono hWB)
      (fun z hz => (hN z (hWB hz)).2) hp hq).trans ?_)
    rw [← dist_eq_norm]
    have := rpow_two_mul_le dist_nonneg (hdist p hp q hq) hα₀ hα₁.le
    nlinarith
  have hT := Holder2.sum (s := W) (α := α) Finset.univ
    (F := fun i p => b p i * fderiv ℝ u p (stdE i)) (Mi := fun _ => κ * N2)
    (Hi := fun _ => κ * N2 + κ * (2 * N2))
    fun i _ => ((Holder2.of_cAlphaBound (hb i)).mono_set hWB).mul (hD1 i)
  have hf := (Holder2.of_cAlphaBound hh).mono_set hWB |>.sub hT
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hf
  set Ff := K + n * (κ * N2 + κ * (2 * N2)) with hFf
  have hFf0 : 0 ≤ Ff := by positivity
  have key := hC a u (fun p => h p - ∑ i, b p i * fderiv ℝ u p (stdE i)) N0 Ff x₀ r hr hr1
    (fun p hp => hsym p (hWB hp))
    (fun p hp ξ => ⟨(mul_le_mul_of_nonneg_right hθ'le (by positivity)).trans (hell p (hWB hp) ξ),
      (sum_mul_mul_le_of_abs_le (fun i j => (ha i j).abs_le (hWB hp)) ξ).trans (by
        rw [hθ'inv]; exact mul_le_mul_of_nonneg_right c1 (by positivity))⟩)
    (fun i j p hp q hq z hz => by
      have h1 := (ha i j).abs_le (hWB hp)
      have h2 : |a q i j - a z i j| / dist q z ^ α ≤ κ := by
        rcases (dist_nonneg (x := q) (y := z)).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow hα₀.ne', div_zero]; exact hκ0.le
        · exact div_le_of_le_mul₀ (Real.rpow_nonneg dist_nonneg _) hκ0.le
            ((ha i j).abs_sub_le (hWB hq) (hWB hz))
      rw [hθ'inv]; linarith)
    (fun s hs => ⟨A, hasC2AlphaBound_mono_set hu isOpen_ball
      ((ball_subset_ball (by linarith)).trans hsub)⟩)
    (fun p hp => by
      rw [← heq p (hWB hp), linOp]
      simp only [show ∀ i : Fin n, EuclideanSpace.single i (1 : ℝ) = stdE i from fun _ => rfl]
      ring)
    (fun p hp q hq => by
      have := (hf p hp q hq).2
      rw [dist_eq_norm] at this
      exact this)
    hFf0 (fun p hp => hN0 p (hWB hp))
  have k3 := (key x hx y hy).2.2.2
  have hρ : 0 < r ^ 2 * r ^ α := by positivity
  have hρ3 : r ^ 3 ≤ r ^ 2 * r ^ α := by
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ r ^ α := Real.rpow_le_rpow_of_exponent_ge hr hr1 hα₁.le
  have hd : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg _
  have hM : C * (N0 + r ^ 2 * r ^ α * Ff) ≤ max C 0 * (N0 + r ^ 2 * r ^ α * Ff) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have k4 : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
      max C 0 * (N0 + r ^ 2 * r ^ α * Ff) / (r ^ 2 * r ^ α) * dist x y ^ α := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    calc _ = r ^ 2 * r ^ α * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ := by ring
      _ ≤ C * (N0 + r ^ 2 * r ^ α * Ff) * dist x y ^ α := k3
      _ ≤ max C 0 * (N0 + r ^ 2 * r ^ α * Ff) * dist x y ^ α :=
          mul_le_mul_of_nonneg_right hM hd
  refine k4.trans (mul_le_mul_of_nonneg_right ?_ hd)
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
  rw [add_div, mul_div_cancel_left₀ _ hρ.ne']
  have : N0 / (r ^ 2 * r ^ α) ≤ N0 / r ^ 3 := div_le_div_of_nonneg_left hN0' (by positivity) hρ3
  rw [hFf]
  have e1 : (n : ℝ) * (κ * N2 + κ * (2 * N2)) = 3 * n * κ * N2 := by ring
  linarith

end Interior

section Translate

theorem hasC2AlphaBound_translate {V W : Set (E n)} {u : (E n) → ℝ} {α A : ℝ} (c : E n)
    (hu : MongeAmpere.HasC2AlphaBound V u α A) (hW : IsOpen W)
    (hWV : ∀ y ∈ W, c + y ∈ V) :
    MongeAmpere.HasC2AlphaBound W (fun y => u (c + y)) α A := by
  have h1 : fderiv ℝ (fun y => u (c + y)) = fun y => fderiv ℝ u (c + y) :=
    funext fun y => fderiv_comp_add_left (f := u) (x := y) c
  have h2 : ∀ y, fderiv ℝ (fderiv ℝ (fun y => u (c + y))) y = fderiv ℝ (fderiv ℝ u) (c + y) :=
    fun y => by rw [h1]; exact fderiv_comp_add_left (f := fderiv ℝ u) (x := y) c
  refine ⟨hW, hu.2.1.comp (contDiff_const.add contDiff_id).contDiffOn hWV,
    fun x hx y hy => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hu.2.2 _ (hWV x hx) _ (hWV y hy)
  rw [h2, h2, h1]
  rw [dist_add_left] at b4
  exact ⟨b1, b2, b3, b4⟩

theorem linOp_translate (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n)
    (u : (E n) → ℝ) (c y : E n) :
    linOp (fun z => a (c + z)) (fun z => b (c + z)) (fun z => u (c + z)) y =
      linOp a b u (c + y) := by
  have h1 : fderiv ℝ (fun y => u (c + y)) = fun y => fderiv ℝ u (c + y) :=
    funext fun y => fderiv_comp_add_left (f := u) (x := y) c
  rw [linOp_eq_stdE, linOp_eq_stdE, h1, fderiv_comp_add_left (f := fderiv ℝ u) (x := y) c]

theorem cAlphaBound_translate {S T : Set (E n)} {f : (E n) → ℝ} {α K : ℝ} (c : E n)
    (hf : CAlphaBound S f α K) (hT : ∀ y ∈ T, c + y ∈ S) :
    CAlphaBound T (fun y => f (c + y)) α K := fun y hy z hz => by
  have := hf _ (hT y hy) _ (hT z hz)
  rwa [dist_add_left] at this

theorem mem_ball_inter_upperH_translate {e x₀ y : E n} {R : ℝ} (hx₀ : inner ℝ x₀ e = (0 : ℝ))
    (hy : y ∈ ball (0 : E n) R ∩ upperH e) : x₀ + y ∈ ball x₀ R ∩ upperH e := by
  refine ⟨?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]; exact hy.1
  · change 0 < inner ℝ (x₀ + y) e
    rw [inner_add_left, hx₀, zero_add]; exact hy.2

/-- **The frozen boundary estimate at any point `x₀` of the flat boundary** (translate of
`exists_hasC2AlphaBound_halfBall_frozen`, frozen point `x₀ + (R/2) e`). -/
theorem exists_hasC2AlphaBound_halfBall_frozen_at [NeZero n] {α θ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ e : E n, ‖e‖ = 1 → ∀ x₀ : E n,
      inner ℝ x₀ e = (0 : ℝ) → ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n) (u g : (E n) → ℝ)
        (A M N2 K : ℝ),
      (∀ x ∈ ball x₀ R ∩ upperH e, (a x).IsSymm) →
      (∀ x ∈ ball x₀ R ∩ upperH e, ∀ ξ : E n,
        θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (ball x₀ R ∩ upperH e) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (ball x₀ R ∩ upperH e) (fun x => b x i) α θ⁻¹) →
      MongeAmpere.HasC2AlphaBound (ball x₀ R ∩ upperH e) u α A →
      ContinuousOn u (ball x₀ R ∩ {x | 0 ≤ inner ℝ x e}) →
      (∀ x ∈ ball x₀ R, inner ℝ x e = (0 : ℝ) → u x = 0) →
      (∀ x ∈ ball x₀ R ∩ upperH e, linOp a b u x = g x) →
      CAlphaBound (ball x₀ R ∩ upperH e) g α K →
      (∀ x ∈ ball x₀ R ∩ upperH e, |u x| ≤ M) →
      (∀ x ∈ ball x₀ R ∩ upperH e, ‖fderiv ℝ u x‖ ≤ N2 ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ N2) →
      MongeAmpere.HasC2AlphaBound (ball x₀ (ρ * R) ∩ upperH e) u α
        (C * (R ^ α * A + (M + N2 + K) / R ^ 3)) := by
  obtain ⟨C, ρ, hC, hρ, hρ1, hF⟩ := exists_hasC2AlphaBound_halfBall_frozen (n := n) hα₀ hα₁ hθ
  refine ⟨C, ρ, hC, hρ, hρ1, ?_⟩
  intro e he x₀ hx₀ R hR hR1 a b u g A M N2 K hsym hell ha hb hu huc hu0 heq hg hM hN
  set W0 := ball (0 : E n) R ∩ upperH e with hW0
  have hT : ∀ y ∈ W0, x₀ + y ∈ ball x₀ R ∩ upperH e := fun y hy =>
    mem_ball_inter_upperH_translate hx₀ hy
  set p : E n := (R / 2) • e with hp
  have hpW : p ∈ W0 := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, hp, norm_smul, he, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    · change 0 < inner ℝ ((R / 2) • e) e
      rw [real_inner_smul_left, real_inner_self_eq_one_of_norm_one he, mul_one]; positivity
  have hpR : ‖p‖ ≤ R := by
    rw [hp, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]; linarith
  have key := hF e he R hR hR1 W0 p (fun z => a (x₀ + z)) (fun z => b (x₀ + z))
    (fun z => u (x₀ + z)) (fun z => g (x₀ + z)) A M N2 K subset_rfl hpW hpR
    (hsym _ (hT p hpW)) (hell _ (hT p hpW))
    (fun i j => Holder2.of_cAlphaBound (cAlphaBound_translate x₀ (ha i j) hT))
    (fun i => Holder2.of_cAlphaBound (cAlphaBound_translate x₀ (hb i) hT))
    (hasC2AlphaBound_translate x₀ hu ((isOpen_ball).inter (isOpen_upperH e)) hT)
    (huc.comp (continuous_const.add continuous_id).continuousOn fun y hy => by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]; exact hy.1
      · change 0 ≤ inner ℝ (x₀ + y) e
        rw [inner_add_left, hx₀, zero_add]; exact hy.2)
    (fun y hy hye => hu0 _ (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]; exact hy)
      (by rw [inner_add_left, hx₀, hye, add_zero]))
    (fun y hy => by rw [linOp_translate]; exact heq _ (hT y hy))
    (Holder2.of_cAlphaBound (cAlphaBound_translate x₀ hg hT))
    (fun y hy => hM _ (hT y hy))
    (fun y hy => by
      have h1 : fderiv ℝ (fun y => u (x₀ + y)) = fun y => fderiv ℝ u (x₀ + y) :=
        funext fun y => fderiv_comp_add_left (f := u) (x := y) x₀
      have h2 : fderiv ℝ (fderiv ℝ (fun y => u (x₀ + y))) y =
          fderiv ℝ (fderiv ℝ u) (x₀ + y) := by
        rw [h1]; exact fderiv_comp_add_left (f := fderiv ℝ u) (x := y) x₀
      rw [h2, h1]; exact hN _ (hT y hy))
  have hback := hasC2AlphaBound_translate (-x₀) key ((isOpen_ball).inter (isOpen_upperH e))
    (W := ball x₀ (ρ * R) ∩ upperH e) fun y hy => by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right, neg_add_eq_sub, ← dist_eq_norm]; exact hy.1
      · change 0 < inner ℝ (-x₀ + y) e
        rw [inner_add_left, inner_neg_left, hx₀, neg_zero, zero_add]; exact hy.2
  have e1 : (fun y => (fun z => u (x₀ + z)) (-x₀ + y)) = u := funext fun y => by
    simp only [add_neg_cancel_left]
  rwa [e1] at hback

end Translate

section Step

/-- The arithmetic of one step of the iteration. -/
theorem step_arith {A M K N2 S T τα P H Q CF Rα ε0 X : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hε0 : 0 ≤ ε0) (hQ : 0 ≤ Q) (hH : 1 ≤ H)
    (hN2 : N2 = 8 * M + 3 * S) (hS : S = 512 * M * T + 6 * A * τα)
    (hτ1 : 18 * Q * τα * P ≤ ε0 / 4) (hτ2 : 18 * τα ≤ ε0 / 4)
    (hX : X ≤ CF * Rα * A + Q * (M + N2 + K) * P) (hCF : CF * Rα ≤ ε0 / 2)
    (hP : P ≤ H) (hT : T ≤ H) (hPT : P * T ≤ H) :
    X ≤ ε0 * A + 1545 * (Q + 1) * H * (M + K) ∧
      N2 ≤ ε0 * A + 1545 * (Q + 1) * H * (M + K) ∧
      M ≤ ε0 * A + 1545 * (Q + 1) * H * (M + K) := by
  have hY : 0 ≤ H * (M + K) := by positivity
  have hY1 : M + K ≤ H * (M + K) := le_mul_of_one_le_left (by linarith) hH
  have e1 : Q * (M + N2 + K) * P =
      Q * (9 * M + K) * P + 1536 * Q * M * (P * T) + 18 * Q * τα * P * A := by
    rw [hN2, hS]; ring
  have i1 : Q * (9 * M + K) * P ≤ Q * (9 * M + K) * H :=
    mul_le_mul_of_nonneg_left hP (by positivity)
  have i1' : Q * (9 * M + K) * H ≤ 9 * Q * (H * (M + K)) := by
    have : Q * (9 * M + K) * H = 9 * Q * (H * M) + Q * (H * K) := by ring
    rw [this, mul_add]
    have : Q * (H * K) ≤ 9 * Q * (H * K) := by
      have : 0 ≤ Q * (H * K) := by positivity
      linarith
    nlinarith
  have i2 : 1536 * Q * M * (P * T) ≤ 1536 * Q * M * H :=
    mul_le_mul_of_nonneg_left hPT (by positivity)
  have i2' : 1536 * Q * M * H ≤ 1536 * Q * (H * (M + K)) := by
    have : 0 ≤ Q * (H * K) := by positivity
    have e : 1536 * Q * (H * (M + K)) = 1536 * Q * M * H + 1536 * (Q * (H * K)) := by ring
    rw [e]; linarith
  have i3 : 18 * Q * τα * P * A ≤ ε0 / 4 * A := mul_le_mul_of_nonneg_right hτ1 hA
  have i4 : CF * Rα * A ≤ ε0 / 2 * A := mul_le_mul_of_nonneg_right hCF hA
  have i6 : 18 * τα * A ≤ ε0 / 4 * A := mul_le_mul_of_nonneg_right hτ2 hA
  have i7 : 512 * M * T ≤ 512 * M * H := mul_le_mul_of_nonneg_left hT (by positivity)
  have i8 : M * H ≤ H * (M + K) := by
    have : 0 ≤ H * K := by positivity
    rw [mul_add, mul_comm M H]; linarith
  have i9 : M ≤ M * H := le_mul_of_one_le_right hM hH
  have hQY : 0 ≤ Q * (H * (M + K)) := by positivity
  have hεA : 0 ≤ ε0 * A := mul_nonneg hε0 hA
  have eD : 1545 * (Q + 1) * H * (M + K) = 1545 * (Q * (H * (M + K))) + 1545 * (H * (M + K)) := by
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e1] at hX
    rw [eD]
    nlinarith
  · rw [hN2, hS, eD]
    nlinarith
  · rw [eD]
    nlinarith

/-- Interpolation on `B_s⁺` (`1/2 ≤ s ≤ 1`) with explicit dependence on the parameter `τ`. -/
theorem halfBall_interp {e : E n} (he : ‖e‖ = 1) {s α A M τ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hs : 1 / 2 ≤ s) (hs1 : s ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) {u : (E n) → ℝ}
    (hA : MongeAmpere.HasC2AlphaBound (ball (0 : E n) s ∩ upperH e) u α A)
    (hM : ∀ x ∈ ball (0 : E n) s ∩ upperH e, |u x| ≤ M) :
    ∀ x ∈ ball (0 : E n) s ∩ upperH e,
      ‖fderiv ℝ u x‖ ≤ 8 * M + 3 * (512 * M * (1 / τ ^ 2) + 6 * A * τ ^ α) ∧
      ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ 8 * M + 3 * (512 * M * (1 / τ ^ 2) + 6 * A * τ ^ α) := by
  set Vs := ball (0 : E n) s ∩ upperH e with hVs
  have hVso : IsOpen Vs := isOpen_ball.inter (isOpen_upperH e)
  have hVsc : Convex ℝ Vs := convex_ball_zero_inter_upperH e s
  have habs : ∀ z : E n, |inner ℝ z e| ≤ ‖z‖ := fun z => by
    have := abs_real_inner_le_norm z e; rwa [he, mul_one] at this
  set c : E n := (1 / 4 : ℝ) • e with hc
  have hce : inner ℝ c e = (1 / 4 : ℝ) := by
    rw [hc, real_inner_smul_left, real_inner_self_eq_one_of_norm_one he, mul_one]
  have hcn : ‖c‖ = 1 / 4 := by rw [hc, norm_smul, he, mul_one]; norm_num
  have hcV : ball c (1 / 4) ⊆ Vs := by
    intro z hz
    have hz' : ‖z - c‖ < 1 / 4 := by rw [← dist_eq_norm]; exact hz
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right]
      calc ‖z‖ ≤ ‖z - c‖ + ‖c‖ := norm_le_norm_sub_add z c
        _ < s := by rw [hcn]; linarith
    · change 0 < inner ℝ z e
      have e1 : inner ℝ z e = inner ℝ (z - c) e + inner ℝ c e := by
        rw [inner_sub_left]; ring
      have h1 := neg_abs_le (inner ℝ (z - c) e)
      have h2 := habs (z - c)
      rw [e1, hce]; linarith
  have hxc : ∀ x ∈ Vs, ‖x - c‖ ≤ 2 := fun x hx => by
    have h1 : ‖x‖ < s := by have := hx.1; rwa [mem_ball, dist_zero_right] at this
    calc ‖x - c‖ ≤ ‖x‖ + ‖c‖ := norm_sub_le x c
      _ ≤ 2 := by rw [hcn]; linarith
  have hy₀ : c ∈ Vs := hcV (mem_ball_self (by norm_num))
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA.2.2 c hy₀ c hy₀).1
  have hKs : ∀ p ∈ Vs, ∀ q ∈ Vs,
      ‖fderiv ℝ (fderiv ℝ u) p - fderiv ℝ (fderiv ℝ u) q‖ ≤ A * ‖p - q‖ ^ α :=
    fun p hp q hq => by
      have := (hA.2.2 p hp q hq).2.2.2; rwa [dist_eq_norm] at this
  set S := 512 * M * (1 / τ ^ 2) + 6 * A * τ ^ α with hS
  have hess : ∀ x ∈ Vs, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ S := by
    intro x hx
    have h := norm_hess_le_interp_convex hVso hVsc (by norm_num : (0 : ℝ) < 1 / 4) hcV hA.2.1
      hα₀.le hA0 hM hKs hx (hxc x hx) hτ0 hτ1
    have e1 : 4 * M / (τ * (1 / 4) / 2) ^ 2 = 256 * M * (1 / τ ^ 2) := by
      field_simp; ring
    have e2 : (τ * (1 / 4) / 2) ^ α ≤ τ ^ α :=
      Real.rpow_le_rpow (by positivity) (by linarith) hα₀.le
    have e3 : (τ * 2) ^ α ≤ 2 * τ ^ α := by
      rw [Real.mul_rpow hτ0.le (by norm_num), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (2 : ℝ) ^ α ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα₁.le
        _ = 2 := Real.rpow_one 2
    rw [e1] at h
    have h2 := mul_le_mul_of_nonneg_left e2 hA0
    have h3 := mul_le_mul_of_nonneg_left e3 hA0
    rw [hS]; linarith
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM c hy₀)
  have hS0 : 0 ≤ S := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ u) c)) (hess c hy₀)
  intro x hx
  have h := norm_fderiv_le_interp_convex hVso hVsc (by norm_num : (0 : ℝ) < 1 / 4) hcV
    hA.2.1 hM hess hx (hxc x hx) one_pos le_rfl
  have e1 : M / (1 * (1 / 4) / 2) = 8 * M := by ring
  rw [e1] at h
  exact ⟨by linarith, (hess x hx).trans (by linarith)⟩

/-- Covering of pairs of `B_t⁺` by far pairs, interior balls inside `B_s⁺` and translated
frozen boundary estimates at scale `R`, `R (1 + ρ/2) ≤ s - t`. -/
theorem exists_halfBall_pairs [NeZero n] {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ CF ρ CI : ℝ, 0 ≤ CF ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 ≤ CI ∧ ∀ e : E n, ‖e‖ = 1 →
      ∀ (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n) (u f : (E n) → ℝ) (M K : ℝ),
      (∀ x ∈ unitHalfBall e, (a x).IsSymm) →
      (∀ x ∈ unitHalfBall e, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (unitHalfBall e) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (unitHalfBall e) (fun x => b x i) α θ⁻¹) →
      ContinuousOn u (ball (0 : E n) 1 ∩ {x | 0 ≤ inner ℝ x e}) →
      (∀ x ∈ ball (0 : E n) 1, inner ℝ x e = (0 : ℝ) → u x = 0) →
      (∀ x ∈ unitHalfBall e, linOp a b u x = f x) → CAlphaBound (unitHalfBall e) f α K →
      (∀ x ∈ unitHalfBall e, |u x| ≤ M) →
      ∀ t s R : ℝ, 1 / 2 ≤ t → s ≤ 1 → 0 < R → R + ρ * R / 2 ≤ s - t → ∀ A N2 : ℝ,
        MongeAmpere.HasC2AlphaBound (ball (0 : E n) s ∩ upperH e) u α A →
        (∀ x ∈ ball (0 : E n) s ∩ upperH e,
          ‖fderiv ℝ u x‖ ≤ N2 ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ N2) →
        ∀ x ∈ ball (0 : E n) t ∩ upperH e, ∀ y ∈ ball (0 : E n) t ∩ upperH e,
          ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
            (2 * N2 / (ρ * R / 4) ^ α +
              CI * (M / (2 * (ρ * R / 4)) ^ 3 + K + 3 * n * θ⁻¹ * N2) +
              CF * (R ^ α * A + (M + N2 + K) / R ^ 3)) * dist x y ^ α := by
  obtain ⟨CF, ρ, hCF, hρ, hρ1, hFr⟩ :=
    exists_hasC2AlphaBound_halfBall_frozen_at (n := n) hα₀ hα₁ hθ
  obtain ⟨CI, hCI, hInt⟩ := exists_interior_holder_set (n := n) hα₀ hα₁ hθ
  refine ⟨CF, ρ, CI, hCF, hρ, hρ1, hCI, ?_⟩
  intro e he a b u f M K hsym hell ha hb huc hu0 heq hf hM t s R ht hs1 hR0 hRst A N2 hA hN
    x hx y hy
  set Vs := ball (0 : E n) s ∩ upperH e with hVs
  have hVsH : Vs ⊆ unitHalfBall e := fun x hx => ⟨ball_subset_ball hs1 hx.1, hx.2⟩
  have habs : ∀ z : E n, |inner ℝ z e| ≤ ‖z‖ := fun z => by
    have := abs_real_inner_le_norm z e; rwa [he, mul_one] at this
  set δ := ρ * R / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hρR : 0 ≤ ρ * R := by positivity
  have hR1 : R ≤ 1 := by linarith
  have hδ1 : 2 * δ ≤ 1 := by
    rw [hδ]; have := mul_le_mul hρ1 hR1 hR0.le zero_le_one; linarith
  have hMs : ∀ p ∈ Vs, |u p| ≤ M := fun p hp => hM p (hVsH hp)
  have hd0 : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg α
  have hxs : x ∈ Vs := ⟨ball_subset_ball (by linarith) hx.1, hx.2⟩
  have hys : y ∈ Vs := ⟨ball_subset_ball (by linarith) hy.1, hy.2⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hMs x hxs)
  have hK0 : 0 ≤ K := hf.nonneg (hVsH hxs)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA.2.2 x hxs x hxs).1
  have hN20 : 0 ≤ N2 := le_trans (norm_nonneg (fderiv ℝ u x)) (hN x hxs).1
  have hT1 : 0 ≤ 2 * N2 / δ ^ α := by positivity
  have hT2 : 0 ≤ CI * (M / (2 * δ) ^ 3 + K + 3 * n * θ⁻¹ * N2) := by positivity
  have hT3 : 0 ≤ CF * (R ^ α * A + (M + N2 + K) / R ^ 3) := by positivity
  have hxt : ‖x‖ < t := by have := hx.1; rwa [mem_ball, dist_zero_right] at this
  rcases le_or_gt δ (dist x y) with hfar | hnear
  · have h1 : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ 2 * N2 :=
      (norm_sub_le (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) y)).trans
        (by linarith [(hN x hxs).2, (hN y hys).2])
    have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ0 _
    have h2 : δ ^ α ≤ dist x y ^ α := Real.rpow_le_rpow hδ0.le hfar hα₀.le
    have h3 : 2 * N2 ≤ 2 * N2 / δ ^ α * dist x y ^ α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδα]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (2 * N2 / δ ^ α) * dist x y ^ α ≤
        (2 * N2 / δ ^ α + CI * (M / (2 * δ) ^ 3 + K + 3 * n * θ⁻¹ * N2) +
          CF * (R ^ α * A + (M + N2 + K) / R ^ 3)) * dist x y ^ α :=
      mul_le_mul_of_nonneg_right (by linarith) hd0
    linarith
  set tx := inner ℝ x e with htx
  have htx0 : 0 < tx := hx.2
  rcases le_or_gt (2 * δ) tx with hin | hbd
  · have hsub : ball x (2 * δ) ⊆ Vs := by
      intro z hz
      have hz' : ‖z - x‖ < 2 * δ := by rw [← dist_eq_norm]; exact hz
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right]
        calc ‖z‖ ≤ ‖z - x‖ + ‖x‖ := norm_le_norm_sub_add z x
          _ < s := by linarith
      · change 0 < inner ℝ z e
        have e1 : inner ℝ z e = inner ℝ (z - x) e + tx := by rw [inner_sub_left]; ring
        have h1 := neg_abs_le (inner ℝ (z - x) e)
        have h2 := habs (z - x)
        rw [e1]; linarith
    have h := hInt Vs x (2 * δ) (by positivity) hδ1 hsub a b u f A M N2 K
      (fun z hz => hsym z (hVsH hz)) (fun z hz => hell z (hVsH hz))
      (fun i j => (ha i j).mono_set hVsH) (fun i => (hb i).mono_set hVsH) hA
      (fun z hz => heq z (hVsH hz)) (hf.mono_set hVsH) hMs hN x
      (mem_ball_self (by positivity)) y (by rw [mem_ball, dist_comm]; linarith)
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hd0)
    linarith
  · set x₀ : E n := x - tx • e with hx₀d
    have hx₀ : inner ℝ x₀ e = (0 : ℝ) := by
      rw [hx₀d, inner_sub_left, real_inner_smul_left, real_inner_self_eq_one_of_norm_one he,
          mul_one, sub_self]
    have hxx₀ : dist x x₀ = tx := by
      rw [dist_eq_norm, hx₀d, sub_sub_cancel, norm_smul, he, mul_one,
        Real.norm_of_nonneg htx0.le]
    have hfar0 : ∀ z ∈ ball x₀ R, dist z 0 < s := by
      intro z hz
      have h1 := mem_ball.1 hz
      have h2 := dist_triangle z x₀ 0
      have h3 := dist_triangle x₀ x 0
      rw [dist_comm x₀ x, hxx₀, dist_zero_right x] at h3
      linarith
    have hBR : ball x₀ R ∩ upperH e ⊆ Vs := fun z hz => ⟨mem_ball.2 (hfar0 z hz.1), hz.2⟩
    have hB1 : ball x₀ R ⊆ ball (0 : E n) 1 := fun z hz =>
      mem_ball.2 (lt_of_lt_of_le (hfar0 z hz) hs1)
    have hW : IsOpen (ball x₀ R ∩ upperH e) := isOpen_ball.inter (isOpen_upperH e)
    have h := hFr e he x₀ hx₀ R hR0 hR1 a b u f A M N2 K
      (fun z hz => hsym z (hVsH (hBR hz))) (fun z hz => hell z (hVsH (hBR hz)))
      (fun i j => (ha i j).mono_set (hBR.trans hVsH))
      (fun i => (hb i).mono_set (hBR.trans hVsH)) (hasC2AlphaBound_mono_set hA hW hBR)
      (huc.mono fun z hz => ⟨hB1 hz.1, hz.2⟩) (fun z hz hze => hu0 z (hB1 hz) hze)
      (fun z hz => heq z (hVsH (hBR hz))) (hf.mono_set (hBR.trans hVsH))
      (fun z hz => hMs z (hBR hz)) (fun z hz => hN z (hBR hz))
    have hxm : x ∈ ball x₀ (ρ * R) ∩ upperH e := ⟨by rw [mem_ball, hxx₀]; linarith, hx.2⟩
    have hym : y ∈ ball x₀ (ρ * R) ∩ upperH e := ⟨by
      rw [mem_ball]
      have := dist_triangle y x x₀
      rw [dist_comm y x, hxx₀] at this
      linarith, hy.2⟩
    refine (h.2.2 x hxm y hym).2.2.2.trans (mul_le_mul_of_nonneg_right ?_ hd0)
    linarith

theorem pairs_arith {N2 M K A CI CF Rα c i1 i2 i4 P : ℝ} (hN2 : 0 ≤ N2) (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hCI : 0 ≤ CI) (hCF : 0 ≤ CF) (hc : 0 ≤ c) (hP : 1 ≤ P) (hi1 : i1 ≤ P)
    (hi2 : i2 ≤ P) (hi4 : i4 ≤ P) :
    2 * N2 * i1 + CI * (M * i2 + K + c * N2) + CF * (Rα * A + (M + N2 + K) * i4) ≤
      CF * Rα * A + (2 + CI * (1 + c) + CF) * (M + N2 + K) * P := by
  have a1 := mul_le_mul_of_nonneg_left hi1 (by positivity : (0 : ℝ) ≤ 2 * N2)
  have a2 := mul_le_mul_of_nonneg_left hi2 (by positivity : (0 : ℝ) ≤ CI * M)
  have a3 := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ CI * K)
  have a4 := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ CI * c * N2)
  have a5 := mul_le_mul_of_nonneg_left hi4 (by positivity : (0 : ℝ) ≤ CF * (M + N2 + K))
  have b1 : 0 ≤ (2 * M + 2 * K + CI * N2 + CI * c * M + CI * c * K) * P := by positivity
  nlinarith

/-- The scalar bookkeeping of one step (all quantities explicit reals). -/
theorem step_scalars {α CF Q ρ κ0 ι ε0 : ℝ} {m : ℕ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hmα : (3 : ℝ) ≤ m * α)
    (hCF : 0 ≤ CF) (hQ : 0 ≤ Q) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hε0 : 0 < ε0) (hε01 : ε0 ≤ 1)
    (hκ00 : 0 < κ0) (hκ01 : κ0 ≤ 1) (hκ0α : κ0 ^ α = ε0 / (2 * (CF + 1)))
    (hι0 : 0 < ι) (hι1 : ι ≤ 1) :
    0 < κ0 * ι / 2 ∧ κ0 * ι / 2 + ρ * (κ0 * ι / 2) / 2 ≤ ι ∧
      0 < (ρ * κ0 / 8 * (ε0 / (72 * (Q + 1))) * ι) ^ m ∧
      (ρ * κ0 / 8 * (ε0 / (72 * (Q + 1))) * ι) ^ m ≤ 1 ∧
      1 / (ρ * (κ0 * ι / 2) / 4) ^ α ≤ 1 / (ρ * (κ0 * ι / 2) / 4) ^ 3 ∧
      1 / (2 * (ρ * (κ0 * ι / 2) / 4)) ^ 3 ≤ 1 / (ρ * (κ0 * ι / 2) / 4) ^ 3 ∧
      1 / (κ0 * ι / 2) ^ 3 ≤ 1 / (ρ * (κ0 * ι / 2) / 4) ^ 3 ∧
      1 ≤ 1 / (ρ * (κ0 * ι / 2) / 4) ^ 3 ∧
      1 ≤ 1 / ((ρ * κ0 / 8 * (ε0 / (72 * (Q + 1))) * ι) ^ m) ^ 2 ∧
      CF * (κ0 * ι / 2) ^ α ≤ ε0 / 2 ∧
      18 * Q * ((ρ * κ0 / 8 * (ε0 / (72 * (Q + 1))) * ι) ^ m) ^ α *
        (1 / (ρ * (κ0 * ι / 2) / 4) ^ 3) ≤ ε0 / 4 ∧
      18 * ((ρ * κ0 / 8 * (ε0 / (72 * (Q + 1))) * ι) ^ m) ^ α ≤ ε0 / 4 ∧
      1 / (ρ * (κ0 * ι / 2) / 4) ^ 3 * (1 / ((ρ * κ0 / 8 * (ε0 / (72 * (Q + 1))) * ι) ^ m) ^ 2) =
        (ρ * κ0 / 8)⁻¹ ^ 3 * (ρ * κ0 / 8 * (ε0 / (72 * (Q + 1))))⁻¹ ^ (2 * m) /
          ι ^ (3 + 2 * m) := by
  obtain ⟨R, hR⟩ : ∃ R, R = κ0 * ι / 2 := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = ε0 / (72 * (Q + 1)) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = ρ * κ0 / 8 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = c₁ * lam := ⟨_, rfl⟩
  rw [← hR, ← hlam, ← hc₁, ← hc₂]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ρ * R / 4 := ⟨_, rfl⟩
  rw [← hδ]
  have hR0 : 0 < R := by rw [hR]; positivity
  have hRι : R ≤ ι / 2 := by
    have := mul_le_mul_of_nonneg_right hκ01 hι0.le; rw [hR]; linarith
  have hρR : ρ * R ≤ R := by have := mul_le_mul_of_nonneg_right hρ1 hR0.le; linarith
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδR : δ ≤ R := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 := by linarith
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlam1 : lam ≤ 1 := by
    rw [hlam, div_le_one (by positivity)]; linarith
  have hc₁0 : 0 < c₁ := by rw [hc₁]; positivity
  have hc₁1 : c₁ ≤ 1 := by
    have := mul_le_mul hρ1 hκ01 hκ00.le zero_le_one; rw [hc₁]; linarith
  have hc₂0 : 0 < c₂ := by rw [hc₂]; positivity
  have hc₂1 : c₂ ≤ 1 := by
    have := mul_le_mul hc₁1 hlam1 hlam0.le zero_le_one; rw [hc₂]; linarith
  have hδc : δ = c₁ * ι := by rw [hδ, hR, hc₁]; ring
  have hc₂ι0 : 0 < c₂ * ι := by positivity
  have hc₂ι1 : c₂ * ι ≤ 1 := by
    have := mul_le_mul hc₂1 hι1 hι0.le zero_le_one; linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (c₂ * ι) ^ m := ⟨_, rfl⟩
  rw [← hτ]
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : τ ≤ 1 := by rw [hτ]; exact pow_le_one₀ hc₂ι0.le hc₂ι1
  have hδ3 : δ ^ 3 ≤ δ ^ α := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by push_cast; linarith)
  have hP1 : 1 ≤ 1 / δ ^ 3 := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hδ0.le hδ1
  have hT1 : 1 ≤ 1 / τ ^ 2 := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact pow_le_one₀ hτ0.le hτ1
  have hCFR : CF * R ^ α ≤ ε0 / 2 := by
    have h1 : R ^ α ≤ κ0 ^ α := by
      refine Real.rpow_le_rpow hR0.le ?_ hα₀.le
      have := mul_le_mul_of_nonneg_left hι1 hκ00.le; rw [hR]; linarith
    have h2 : CF * (ε0 / (2 * (CF + 1))) ≤ ε0 / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [hκ0α] at h1
    exact (mul_le_mul_of_nonneg_left h1 hCF).trans h2
  have hτα : τ ^ α ≤ δ ^ 3 * lam := by
    have h1 : τ ^ α = (c₂ * ι) ^ ((m : ℝ) * α) := by
      rw [hτ, Real.rpow_natCast_mul hc₂ι0.le]
    have h2 : (c₂ * ι) ^ ((m : ℝ) * α) ≤ (c₂ * ι) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hc₂ι0 hc₂ι1 hmα
    have h3 : (c₂ * ι) ^ (3 : ℝ) = δ ^ 3 * lam ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hδc, hc₂]; ring
    have h4 : lam ^ 3 ≤ lam := pow_le_of_le_one hlam0.le hlam1 (by norm_num)
    rw [h1]
    exact h2.trans (h3 ▸ mul_le_mul_of_nonneg_left h4 (by positivity))
  have hlamQ : 18 * (Q + 1) * lam = ε0 / 4 := by rw [hlam]; field_simp; ring
  have hταP : τ ^ α * (1 / δ ^ 3) ≤ lam := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hτα0 : 0 ≤ τ ^ α := Real.rpow_nonneg hτ0.le _
  refine ⟨hR0, by linarith, hτ0, hτ1, one_div_le_one_div_of_le (by positivity) hδ3,
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hδ0.le (by linarith) 3),
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hδ0.le hδR 3), hP1, hT1, hCFR,
    ?_, ?_, ?_⟩
  · have e : 18 * Q * τ ^ α * (1 / δ ^ 3) = 18 * Q * (τ ^ α * (1 / δ ^ 3)) := by ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hταP (by positivity : (0 : ℝ) ≤ 18 * Q)
    have h2 : 18 * Q * lam ≤ 18 * (Q + 1) * lam :=
      mul_le_mul_of_nonneg_right (by linarith) hlam0.le
    linarith
  · have h1 : δ ^ 3 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    have h2 : δ ^ 3 * lam ≤ lam := mul_le_of_le_one_left hlam0.le h1
    have h3 : 18 * lam ≤ 18 * (Q + 1) * lam := by
      have := mul_le_mul_of_nonneg_right (by linarith : (18 : ℝ) ≤ 18 * (Q + 1)) hlam0.le
      linarith
    linarith
  · rw [hτ, hδc, inv_pow, inv_pow]
    field_simp
    ring

/-- **One step of the iteration**: from a `C^{2,α}` bound `A` on `B_s⁺` to the bound
`2^{-(γ+2)} A + D (M + K) / (s - t)^γ` on `B_t⁺`, `1/2 ≤ t < s ≤ 1`. -/
theorem exists_halfBall_step [NeZero n] {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ (γ : ℕ) (D : ℝ), 0 ≤ D ∧ ∀ e : E n, ‖e‖ = 1 →
      ∀ (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n) (u f : (E n) → ℝ) (M K : ℝ),
      (∀ x ∈ unitHalfBall e, (a x).IsSymm) →
      (∀ x ∈ unitHalfBall e, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (unitHalfBall e) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (unitHalfBall e) (fun x => b x i) α θ⁻¹) →
      ContinuousOn u (ball (0 : E n) 1 ∩ {x | 0 ≤ inner ℝ x e}) →
      (∀ x ∈ ball (0 : E n) 1, inner ℝ x e = (0 : ℝ) → u x = 0) →
      (∀ x ∈ unitHalfBall e, linOp a b u x = f x) → CAlphaBound (unitHalfBall e) f α K →
      (∀ x ∈ unitHalfBall e, |u x| ≤ M) →
      ∀ t s : ℝ, 1 / 2 ≤ t → t < s → s ≤ 1 → ∀ A : ℝ,
        MongeAmpere.HasC2AlphaBound (ball (0 : E n) s ∩ upperH e) u α A →
        MongeAmpere.HasC2AlphaBound (ball (0 : E n) t ∩ upperH e) u α
          ((1 / 2) ^ (γ + 2) * A + D * (M + K) / (s - t) ^ γ) := by
  obtain ⟨CF, ρ, CI, hCF, hρ, hρ1, hCI, hPair⟩ := exists_halfBall_pairs (n := n) hα₀ hα₁ hθ
  obtain ⟨m, hmα⟩ : ∃ m : ℕ, (3 : ℝ) ≤ m * α :=
    ⟨⌈3 / α⌉₊, by have := Nat.le_ceil (3 / α); rwa [div_le_iff₀ hα₀] at this⟩
  obtain ⟨ε0, hε0⟩ : ∃ ε0 : ℝ, ε0 = (1 / 2) ^ (3 + 2 * m + 2) := ⟨_, rfl⟩
  have hε00 : 0 < ε0 := by rw [hε0]; positivity
  have hε01 : ε0 ≤ 1 := by rw [hε0]; exact pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 + CI * (1 + 3 * n * θ⁻¹) + CF := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨κ0, hκ0⟩ : ∃ κ0 : ℝ, κ0 = (ε0 / (2 * (CF + 1))) ^ α⁻¹ := ⟨_, rfl⟩
  have hκb0 : 0 < ε0 / (2 * (CF + 1)) := by positivity
  have hκ00 : 0 < κ0 := by rw [hκ0]; exact Real.rpow_pos_of_pos hκb0 _
  have hκ01 : κ0 ≤ 1 := by
    rw [hκ0]
    exact Real.rpow_le_one hκb0.le (by rw [div_le_one (by positivity)]; linarith)
      (inv_nonneg.2 hα₀.le)
  have hκ0α : κ0 ^ α = ε0 / (2 * (CF + 1)) := by
    rw [hκ0]; exact Real.rpow_inv_rpow hκb0.le hα₀.ne'
  obtain ⟨H0, hH0⟩ : ∃ H0 : ℝ, H0 = (ρ * κ0 / 8)⁻¹ ^ 3 *
      (ρ * κ0 / 8 * (ε0 / (72 * (Q + 1))))⁻¹ ^ (2 * m) := ⟨_, rfl⟩
  have hH00 : 0 ≤ H0 := by rw [hH0]; positivity
  refine ⟨3 + 2 * m, 1545 * (Q + 1) * H0, by positivity, ?_⟩
  intro e he a b u f M K hsym hell ha hb huc hu0 heq hf hM t s ht hts hs1 A hA
  have hι0 : 0 < s - t := by linarith
  have hι1 : s - t ≤ 1 := by linarith
  obtain ⟨hR0, hRst, hτ0, hτ1, i1, i2, i4, hP1, hT1, hCFR, hτ1', hτ2', eH⟩ :=
    step_scalars (m := m) hα₀ hα₁.le hmα hCF hQ0 hρ hρ1 hε00 hε01 hκ00 hκ01 hκ0α hι0 hι1
  generalize (ρ * κ0 / 8 * (ε0 / (72 * (Q + 1))) * (s - t)) ^ m = τ at *
  generalize hδdef : ρ * (κ0 * (s - t) / 2) / 4 = δ at *
  generalize κ0 * (s - t) / 2 = R at *
  have hVsH : ball (0 : E n) s ∩ upperH e ⊆ unitHalfBall e :=
    fun x hx => ⟨ball_subset_ball hs1 hx.1, hx.2⟩
  have hMs : ∀ p ∈ ball (0 : E n) s ∩ upperH e, |u p| ≤ M := fun p hp => hM p (hVsH hp)
  have hp₀ : (1 / 4 : ℝ) • e ∈ ball (0 : E n) t ∩ upperH e := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, he, mul_one]; norm_num; linarith
    · change 0 < inner ℝ ((1 / 4 : ℝ) • e) e
      rw [real_inner_smul_left, real_inner_self_eq_one_of_norm_one he]; norm_num
  have hp₀s : (1 / 4 : ℝ) • e ∈ ball (0 : E n) s ∩ upperH e :=
    ⟨ball_subset_ball (by linarith) hp₀.1, hp₀.2⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hMs _ hp₀s)
  have hK0 : 0 ≤ K := hf.nonneg (hVsH hp₀s)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA.2.2 _ hp₀s _ hp₀s).1
  have hN := halfBall_interp he hα₀ hα₁ (by linarith) hs1 hτ0 hτ1 hA hMs
  obtain ⟨N2, hN2⟩ : ∃ N2 : ℝ, N2 = 8 * M + 3 * (512 * M * (1 / τ ^ 2) + 6 * A * τ ^ α) :=
    ⟨_, rfl⟩
  rw [← hN2] at hN
  have hN20 : 0 ≤ N2 := by rw [hN2]; positivity
  have hpair := hPair e he a b u f M K hsym hell ha hb huc hu0 heq hf hM t s R ht hs1 hR0 hRst
    A N2 hA hN
  have hθi : 0 ≤ 3 * (n : ℝ) * θ⁻¹ := by positivity
  have hXle := pairs_arith (A := A) (Rα := R ^ α) hN20 hM0 hK0 hCI hCF hθi hP1 i1 i2 i4
  rw [← hQ] at hXle
  have hH1 : 1 ≤ 1 / δ ^ 3 * (1 / τ ^ 2) := one_le_mul_of_one_le_of_one_le hP1 hT1
  have hPT : 1 / δ ^ 3 ≤ 1 / δ ^ 3 * (1 / τ ^ 2) := le_mul_of_one_le_right (by linarith) hT1
  have hTP : 1 / τ ^ 2 ≤ 1 / δ ^ 3 * (1 / τ ^ 2) := le_mul_of_one_le_left (by linarith) hP1
  obtain ⟨hXZ, hNZ, hMZ⟩ := step_arith hA0 hM0 hK0 hε00.le hQ0 hH1 hN2 rfl hτ1' hτ2'
    hXle hCFR hPT hTP le_rfl
  have hconst : ε0 * A + 1545 * (Q + 1) * (1 / δ ^ 3 * (1 / τ ^ 2)) * (M + K) =
      (1 / 2) ^ (3 + 2 * m + 2) * A + 1545 * (Q + 1) * H0 * (M + K) / (s - t) ^ (3 + 2 * m) := by
    rw [eH, hH0, hε0]; ring
  rw [hconst] at hXZ hNZ hMZ
  have hVt : ball (0 : E n) t ∩ upperH e ⊆ ball (0 : E n) s ∩ upperH e :=
    fun x hx => ⟨ball_subset_ball (by linarith) hx.1, hx.2⟩
  refine ⟨isOpen_ball.inter (isOpen_upperH e), hA.2.1.mono hVt, fun x hx y hy => ?_⟩
  refine ⟨(hMs x (hVt hx)).trans hMZ, (hN x (hVt hx)).1.trans hNZ, (hN x (hVt hx)).2.trans hNZ,
    (hpair x hx y hy).trans (mul_le_mul_of_nonneg_right ((le_of_eq ?_).trans hXZ)
      (Real.rpow_nonneg dist_nonneg _))⟩
  rw [← hδdef]; ring

end Step

section Main

theorem hasC2AlphaBound_of_forall_geom {V : Set (E n)} {u : (E n) → ℝ} {α c A₀ : ℝ}
    (h : ∀ k : ℕ, MongeAmpere.HasC2AlphaBound V u α (c + A₀ * (1 / 2) ^ k)) :
    MongeAmpere.HasC2AlphaBound V u α c := by
  refine ⟨(h 0).1, (h 0).2.1, fun x hx y hy => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact le_of_forall_geom fun k => ((h k).2.2 x hx y hy).1
  · exact le_of_forall_geom fun k => ((h k).2.2 x hx y hy).2.1
  · exact le_of_forall_geom fun k => ((h k).2.2 x hx y hy).2.2.1
  · exact le_of_forall_geom (A₀ := A₀ * dist x y ^ α) fun k =>
      ((h k).2.2 x hx y hy).2.2.2.trans (le_of_eq (by ring))

theorem geom_identities (γ i : ℕ) :
    (1 / 2 : ℝ) ^ (γ + 2) * 2 ^ γ = 1 / 4 ∧
      ((1 / 2 : ℝ) ^ (i + 3)) ^ γ * ((2 : ℝ) ^ γ) ^ (i + 3) = 1 ∧
      (3 / 4 - (1 / 2 : ℝ) ^ (i + 1 + 2)) - (3 / 4 - (1 / 2) ^ (i + 2)) = (1 / 2) ^ (i + 3) := by
  refine ⟨?_, ?_, by ring⟩
  · rw [pow_add, mul_right_comm, ← mul_pow]; norm_num
  · rw [← pow_mul, ← pow_mul, mul_comm (i + 3) γ, ← mul_pow]; norm_num

/-- **The absorbed boundary estimate on the half ball (R2)**, variable `C^α` coefficients with a
first-order term, zero data on the flat boundary, `u ∈ C^{2,α}` qualitatively:
`‖u‖_{C^{2,α}(B_{1/2}⁺)} ≤ C (|u|₀ + ‖f‖_{C^α})`. -/
theorem exists_hasC2AlphaBound_halfBall_var [NeZero n] {e : E n} (he : ‖e‖ = 1) {α θ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧
      ∀ (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n) (u f : (E n) → ℝ) (M K : ℝ),
      (∀ x ∈ unitHalfBall e, (a x).IsSymm) →
      (∀ x ∈ unitHalfBall e, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (unitHalfBall e) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (unitHalfBall e) (fun x => b x i) α θ⁻¹) →
      (∃ C', MongeAmpere.HasC2AlphaBound (unitHalfBall e) u α C') →
      ContinuousOn u (ball (0 : E n) 1 ∩ {x | 0 ≤ inner ℝ x e}) →
      (∀ x ∈ ball (0 : E n) 1, inner ℝ x e = (0 : ℝ) → u x = 0) →
      (∀ x ∈ unitHalfBall e, linOp a b u x = f x) → CAlphaBound (unitHalfBall e) f α K →
      (∀ x ∈ unitHalfBall e, |u x| ≤ M) →
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) ρ ∩ upperH e) u α (C * (M + K)) := by
  obtain ⟨γ, D, hD, hstep⟩ := exists_halfBall_step (n := n) hα₀ hα₁ hθ
  refine ⟨2 * (D * ((2 : ℝ) ^ γ) ^ 3), 1 / 2, by positivity, by norm_num, ?_⟩
  intro a b u f M K hsym hell ha hb ⟨C', hC'⟩ huc hu0 heq hf hM
  have hst := hstep e he a b u f M K hsym hell ha hb huc hu0 heq hf hM
  -- nonnegativity
  have hp : (1 / 4 : ℝ) • e ∈ unitHalfBall e := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, he, mul_one]; norm_num
    · change 0 < inner ℝ ((1 / 4 : ℝ) • e) e
      rw [real_inner_smul_left, real_inner_self_eq_one_of_norm_one he]; norm_num
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ hp)
  have hK0 : 0 ≤ K := hf.nonneg hp
  have hC'0 : 0 ≤ C' := (abs_nonneg _).trans (hC'.2.2 _ hp _ hp).1
  set r : ℝ := (2 : ℝ) ^ γ with hr
  have hr0 : 0 ≤ r := by positivity
  set E0 : ℝ := D * (M + K) * r ^ 3 with hE0
  have hE00 : 0 ≤ E0 := by positivity
  set ε0 : ℝ := (1 / 2) ^ (γ + 2) with hε0
  have hε00 : 0 ≤ ε0 := by positivity
  set t : ℕ → ℝ := fun i => 3 / 4 - (1 / 2) ^ (i + 2) with ht
  have ht12 : ∀ i, 1 / 2 ≤ t i := fun i => by
    have : (1 / 2 : ℝ) ^ (i + 2) ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (by omega)
    simp only [ht]; norm_num at this ⊢; linarith
  have ht1 : ∀ i, t i ≤ 1 := fun i => by
    have : (0 : ℝ) ≤ (1 / 2) ^ (i + 2) := by positivity
    simp only [ht]; linarith
  have hV : ∀ i, ball (0 : E n) (t i) ∩ upperH e ⊆ unitHalfBall e :=
    fun i x hx => ⟨ball_subset_ball (ht1 i) hx.1, hx.2⟩
  have claim : ∀ k : ℕ, ∀ i : ℕ, MongeAmpere.HasC2AlphaBound (ball (0 : E n) (t i) ∩ upperH e)
      u α (ε0 ^ k * C' + 2 * E0 * r ^ i) := by
    intro k
    induction k with
    | zero =>
      intro i
      refine hasC2AlphaBound_mono_const
        (hasC2AlphaBound_mono_set hC' (isOpen_ball.inter (isOpen_upperH e)) (hV i)) ?_
      have : 0 ≤ 2 * E0 * r ^ i := by positivity
      simp only [pow_zero, one_mul]; linarith
    | succ k ih =>
      intro i
      obtain ⟨g1, g2, g3⟩ := geom_identities γ i
      have hlt : t i < t (i + 1) := by
        have := g3; simp only [ht] at this ⊢; have : (0 : ℝ) < (1 / 2) ^ (i + 3) := by positivity
        linarith
      have h := hst (t i) (t (i + 1)) (ht12 i) hlt (ht1 (i + 1)) _ (ih (i + 1))
      refine hasC2AlphaBound_mono_const h ?_
      have e3 : t (i + 1) - t i = (1 / 2) ^ (i + 3) := by simp only [ht]; exact g3
      rw [e3]
      have e4 : D * (M + K) / ((1 / 2 : ℝ) ^ (i + 3)) ^ γ = E0 * r ^ i := by
        rw [div_eq_iff (by positivity), hE0, hr]
        have : ((2 : ℝ) ^ γ) ^ (i + 3) = ((2 : ℝ) ^ γ) ^ i * ((2 : ℝ) ^ γ) ^ 3 := pow_add _ _ _
        calc D * (M + K) =
            D * (M + K) * (((1 / 2 : ℝ) ^ (i + 3)) ^ γ * ((2 : ℝ) ^ γ) ^ (i + 3)) := by
              rw [g2, mul_one]
          _ = _ := by rw [this]; ring
      rw [e4]
      have e5 : ε0 * r = 1 / 4 := by rw [hε0, hr]; exact g1
      have e6 : ε0 * (ε0 ^ k * C' + 2 * E0 * r ^ (i + 1)) + E0 * r ^ i =
          ε0 ^ (k + 1) * C' + (2 * (ε0 * r) + 1) * E0 * r ^ i := by ring
      rw [e6, e5]
      have : 0 ≤ E0 * r ^ i := by positivity
      linarith
  have hgeom : ∀ k : ℕ, MongeAmpere.HasC2AlphaBound (ball (0 : E n) (1 / 2) ∩ upperH e) u α
      (2 * E0 + C' * (1 / 2) ^ k) := by
    intro k
    have h := claim k 0
    have ht0 : t 0 = 1 / 2 := by simp only [ht]; norm_num
    rw [ht0] at h
    refine hasC2AlphaBound_mono_const h ?_
    have hε : ε0 ^ k ≤ (1 / 2) ^ k := pow_le_pow_left₀ hε00 (by
      rw [hε0]; exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)) k
    have := mul_le_mul_of_nonneg_right hε hC'0
    simp only [pow_zero, mul_one]; linarith
  refine hasC2AlphaBound_mono_const (hasC2AlphaBound_of_forall_geom hgeom) (le_of_eq ?_)
  rw [hE0]; ring

end Main

section Rescaled

theorem mem_affine_upperH {e x₀ z : E n} {r : ℝ} (hx₀ : inner ℝ x₀ e = (0 : ℝ)) :
    inner ℝ (x₀ + r • z) e = r * inner ℝ z e := by
  rw [inner_add_left, hx₀, zero_add, real_inner_smul_left]

theorem linOp_affine {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {b : (E n) → E n} {u : (E n) → ℝ}
    {U : Set (E n)} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) {x₀ z : E n} {r : ℝ}
    (hz : x₀ + r • z ∈ U) :
    linOp (fun y => a (x₀ + r • y)) (fun y => r • b (x₀ + r • y)) (fun y => u (x₀ + r • y)) z =
      r ^ 2 * linOp a b u (x₀ + r • z) := by
  have hd : DifferentiableAt ℝ u (x₀ + r • z) :=
    (hu.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
  rw [linOp_eq_stdE, linOp_eq_stdE, fderiv_comp_affine_model hd,
    fderiv_fderiv_comp_affine_model hU hu hz]
  simp only [smul_apply, smul_eq_mul, PiLp.smul_apply, mul_add,
    Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem exists_hasC2AlphaBound_affine_halfBall {e x₀ : E n} {r α C' : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) (hx₀ : inner ℝ x₀ e = (0 : ℝ)) {u : (E n) → ℝ}
    (hC' : MongeAmpere.HasC2AlphaBound (ball x₀ r ∩ upperH e) u α C') :
    ∃ C'', MongeAmpere.HasC2AlphaBound (unitHalfBall e) (fun z => u (x₀ + r • z)) α C'' := by
  have h1 := hasC2AlphaBound_translate x₀ hC' (W := ball (0 : E n) r ∩ upperH e)
    (isOpen_ball.inter (isOpen_upperH e)) fun y hy => mem_ball_inter_upperH_translate hx₀ hy
  have h2 := hasC2AlphaBound_comp_clm hα₀ hα₁ (isOpen_unitHalfBall e) (convex_unitHalfBall e)
    (D := 2) (fun y hy z hz => dist_le_two_of_mem_ball le_rfl hy.1 hz.1) h1
    (r • ContinuousLinearMap.id ℝ (E n)) (fun z hz => by
      refine ⟨?_, ?_⟩
      · have := mem_ball_affine (x₀ := (0 : E n)) hr hz.1
        rw [one_mul, zero_add] at this; exact this
      · change 0 < inner ℝ (r • z) e
        rw [real_inner_smul_left]; exact mul_pos hr hz.2) zero_le_one (by
      refine (norm_smul_le r (ContinuousLinearMap.id ℝ (E n))).trans ?_
      rw [Real.norm_of_nonneg hr.le]
      have : ‖ContinuousLinearMap.id ℝ (E n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      nlinarith)
  exact ⟨_, h2⟩

theorem hasC2AlphaBound_unscale_translate {e x₀ : E n} {r ρ α B : ℝ} (hα₀ : 0 < α)
    (hr : 0 < r) (hr1 : r ≤ 1) (hx₀ : inner ℝ x₀ e = (0 : ℝ)) {u : (E n) → ℝ}
    (hR : MongeAmpere.HasC2AlphaBound (ball (0 : E n) ρ ∩ upperH e)
      (fun z => u (x₀ + r • z)) α B) :
    MongeAmpere.HasC2AlphaBound (ball x₀ (ρ * r) ∩ upperH e) u α (B / (r ^ 2 * r ^ α)) := by
  have hU := hasC2AlphaBound_unscale (w := fun y => u (x₀ + y)) hα₀.le hr hr1
    (S := ball (0 : E n) ρ ∩ upperH e) (T := ball (0 : E n) (ρ * r) ∩ upperH e)
    (isOpen_ball.inter (isOpen_upperH e)) (fun x hx => by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
        have := mem_ball.1 hx.1; rw [dist_zero_right] at this
        rw [inv_mul_lt_iff₀ hr]; linarith
      · change 0 < inner ℝ (r⁻¹ • x) e
        rw [real_inner_smul_left]; exact mul_pos (inv_pos.2 hr) hx.2) hR
  have hT := hasC2AlphaBound_translate (-x₀) hU (W := ball x₀ (ρ * r) ∩ upperH e)
    (isOpen_ball.inter (isOpen_upperH e)) fun y hy => by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right, neg_add_eq_sub, ← dist_eq_norm]; exact hy.1
      · change 0 < inner ℝ (-x₀ + y) e
        rw [inner_add_left, inner_neg_left, hx₀, neg_zero, zero_add]; exact hy.2
  have e1 : (fun y => (fun y => u (x₀ + y)) (-x₀ + y)) = u := funext fun y => by
    simp only [add_neg_cancel_left]
  rwa [e1] at hT

theorem continuousOn_affine_upper {e x₀ : E n} {r : ℝ} (hr : 0 < r)
    (hx₀ : inner ℝ x₀ e = (0 : ℝ)) {u : (E n) → ℝ}
    (huc : ContinuousOn u (ball x₀ r ∩ {x | 0 ≤ inner ℝ x e})) :
    ContinuousOn (fun z => u (x₀ + r • z)) (ball (0 : E n) 1 ∩ {x | 0 ≤ inner ℝ x e}) := by
  have hmaps : MapsTo (fun z : E n => x₀ + r • z) (ball (0 : E n) 1 ∩ {x | 0 ≤ inner ℝ x e})
      (ball x₀ r ∩ {x | 0 ≤ inner ℝ x e}) := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have := mem_ball_affine (x₀ := x₀) hr hz.1; rwa [one_mul] at this
    · change 0 ≤ inner ℝ (x₀ + r • z) e
      rw [mem_affine_upperH hx₀]; exact mul_nonneg hr.le hz.2
  have hc : Continuous (fun z : E n => x₀ + r • z) := by fun_prop
  exact huc.comp hc.continuousOn hmaps

/-- **R2 rescaled** to `B_r(x₀) ∩ {⟪x, e⟫ > 0}`, `x₀` on the flat boundary, `0 < r ≤ 1`:
`‖u‖_{C^{2,α}(B_{ρr}(x₀)⁺)} ≤ C (|u|₀ + r² ‖f‖_{C^α}) / r^{2+α}`. -/
theorem exists_hasC2AlphaBound_halfBall_var_ball [NeZero n] {e : E n} (he : ‖e‖ = 1)
    {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ x₀ : E n, inner ℝ x₀ e = (0 : ℝ) → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n) (u f : (E n) → ℝ) (M K : ℝ),
      (∀ x ∈ ball x₀ r ∩ upperH e, (a x).IsSymm) →
      (∀ x ∈ ball x₀ r ∩ upperH e, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (ball x₀ r ∩ upperH e) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (ball x₀ r ∩ upperH e) (fun x => b x i) α θ⁻¹) →
      (∃ C', MongeAmpere.HasC2AlphaBound (ball x₀ r ∩ upperH e) u α C') →
      ContinuousOn u (ball x₀ r ∩ {x | 0 ≤ inner ℝ x e}) →
      (∀ x ∈ ball x₀ r, inner ℝ x e = (0 : ℝ) → u x = 0) →
      (∀ x ∈ ball x₀ r ∩ upperH e, linOp a b u x = f x) →
      CAlphaBound (ball x₀ r ∩ upperH e) f α K →
      (∀ x ∈ ball x₀ r ∩ upperH e, |u x| ≤ M) →
      MongeAmpere.HasC2AlphaBound (ball x₀ (ρ * r) ∩ upperH e) u α
        (C * (M + r ^ 2 * K) / (r ^ 2 * r ^ α)) := by
  obtain ⟨C, ρ, hC, hρ, hR2⟩ := exists_hasC2AlphaBound_halfBall_var (n := n) he hα₀ hα₁ hθ
  refine ⟨C, ρ, hC, hρ, ?_⟩
  intro x₀ hx₀ r hr hr1 a b u f M K hsym hell ha hb ⟨C', hC'0⟩ huc hu0 heq hf hM
  have hmapH : ∀ z ∈ unitHalfBall e, x₀ + r • z ∈ ball x₀ r ∩ upperH e := fun z hz => by
    refine ⟨?_, ?_⟩
    · have := mem_ball_affine (x₀ := x₀) hr hz.1; rwa [one_mul] at this
    · change 0 < inner ℝ (x₀ + r • z) e
      rw [mem_affine_upperH hx₀]; exact mul_pos hr hz.2
  have hdist : ∀ y z : E n, dist (x₀ + r • y) (x₀ + r • z) ≤ 1 * dist y z := fun y z => by
    rw [dist_affine x₀ hr.le]; exact mul_le_mul_of_nonneg_right hr1 dist_nonneg
  have hrα : max 1 ((1 : ℝ) ^ α) = 1 := by rw [Real.one_rpow, max_self]
  have hcomp : ∀ {g : (E n) → ℝ} {L : ℝ}, CAlphaBound (ball x₀ r ∩ upperH e) g α L →
      CAlphaBound (unitHalfBall e) (fun z => g (x₀ + r • z)) α L := fun {g L} hg => by
    have := hg.comp_lipschitz (t :=
        unitHalfBall e) hα₀.le zero_le_one hmapH fun y _ z _ => hdist y z
    rwa [hrα, mul_one] at this
  have hw := exists_hasC2AlphaBound_affine_halfBall hα₀ hα₁.le hr hr1 hx₀ hC'0
  have hA' : ∀ i j, CAlphaBound (unitHalfBall e) (fun z => a (x₀ + r • z) i j) α θ⁻¹ :=
    fun i j => hcomp (ha i j)
  have hB' : ∀ i, CAlphaBound (unitHalfBall e) (fun z => (r • b (x₀ + r • z)) i) α θ⁻¹ := by
    intro i
    have h1 := (hcomp (hb i)).const_mul r
    rw [abs_of_pos hr] at h1
    have h2 := h1.mono (mul_le_of_le_one_left (inv_nonneg.2 hθ.le) hr1)
    intro y hy z hz
    simpa only [PiLp.smul_apply, smul_eq_mul] using h2 y hy z hz
  have hF' : CAlphaBound (unitHalfBall e) (fun z => r ^ 2 * f (x₀ + r • z)) α (r ^ 2 * K) := by
    have := (hcomp hf).const_mul (r ^ 2)
    rwa [abs_of_pos (by positivity)] at this
  have hC' := continuousOn_affine_upper hr hx₀ huc
  have h0' : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = (0 : ℝ) → u (x₀ + r • z) = 0 :=
    fun z hz hze => hu0 _ (by have := mem_ball_affine (x₀ := x₀) hr hz; rwa [one_mul] at this)
      (by rw [mem_affine_upperH hx₀, hze, mul_zero])
  have hL' : ∀ z ∈ unitHalfBall e, linOp (fun z => a (x₀ + r • z)) (fun z => r • b (x₀ + r • z))
      (fun z => u (x₀ + r • z)) z = r ^ 2 * f (x₀ + r • z) := fun z hz => by
    rw [linOp_affine (isOpen_ball.inter (isOpen_upperH e)) hC'0.2.1 (hmapH z hz),
      heq _ (hmapH z hz)]
  have hR := hR2 _ _ _ _ M (r ^ 2 * K) (fun z hz => hsym _ (hmapH z hz))
    (fun z hz => hell _ (hmapH z hz)) hA' hB' hw hC' h0' hL' hF' (fun z hz => hM _ (hmapH z hz))
  exact hasC2AlphaBound_mono_const (hasC2AlphaBound_unscale_translate hα₀ hr hr1 hx₀ hR)
    (le_of_eq (by ring))

end Rescaled

end MongeAmpere

end
