/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.HalfBallVariableCoefficients
public import MongeAmpere.Elliptic.LinearDirichlet.InteriorSchauderScaled
public import MongeAmpere.Elliptic.LinearDirichlet.Interpolation
public import MongeAmpere.Elliptic.LinearDirichlet.GlobalBallEstimate

/-!
# Scaled boundary and interior Schauder estimates with exact weights

Adapters for `exists_holderNormLE_two_halfBall_of_elliptic`. The library's rescaled half-ball
estimate `exists_hasC2AlphaBound_halfBall_var_ball` bounds all four `C^{2,α}` quantities by one
constant `C (M + r² K) / r^{2+α}`; the absorption of the lower-order terms below needs the exact
scaling `r |Du|, r² |D²u|, r^{2+α} [D²u]_α ≤ C (|u|₀ + r² |F|₀ + r^{2+α} [F]_α)`. We therefore
rescale the unit estimate `exists_hasC2AlphaBound_halfBall_var` ourselves.

* `exists_bdry_scaled`: the half-ball estimate on `B_s(x₀)⁺`, `x₀` on the flat boundary.
* `exists_interior_scaled`: the interior estimate on `B_R(x)` for `linOp a b u + c u = f`,
  from `exists_hasC2AlphaBound_of_nondivergence_rhs_ball` with `b · Du + c u` moved to the
  right-hand side.
-/

public section

open Set Metric
open MongeAmpere

namespace MongeAmpere.BoundarySchauder

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- Exact unscaling of `v z = u (x₀ + s z)`: first derivative. -/
theorem norm_fderiv_unscale {u : (E d) → ℝ} {x₀ z : E d} {s : ℝ} (hs : 0 < s)
    (hd : DifferentiableAt ℝ u (x₀ + s • z)) :
    ‖fderiv ℝ (fun z => u (x₀ + s • z)) z‖ = s * ‖fderiv ℝ u (x₀ + s • z)‖ := by
  rw [fderiv_comp_affine x₀ s hd, norm_smul, Real.norm_of_nonneg hs.le]

/-- Exact unscaling of `v z = u (x₀ + s z)`: second derivative. -/
theorem fderiv_fderiv_unscale {U : Set (E d)} (hU : IsOpen U) {u : (E d) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) {x₀ z : E d} {s : ℝ} (hz : x₀ + s • z ∈ U) :
    fderiv ℝ (fderiv ℝ (fun z => u (x₀ + s • z))) z =
      (s ^ 2) • fderiv ℝ (fderiv ℝ u) (x₀ + s • z) :=
  fderiv_fderiv_comp_affine hU hu x₀ s hz

/-- The scaled boundary estimate with exact weights: for `linOp a b u = F` on `B_s(x₀)⁺`,
`x₀` on the flat boundary, `0 < s ≤ 1`, `u = 0` on the flat part,
`s |Du|, s² |D²u|, s^{2+α} [D²u]_α ≤ C (M + s² K + s^{2+α} H)` on `B_{ρ s}(x₀)⁺`, where `M`
bounds `|u|`, `K` bounds `|F|` and `H` is the Hölder constant of `F`. -/
theorem exists_bdry_scaled [NeZero d] {e : E d} (he : ‖e‖ = 1) {α θ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ x₀ : E d, inner ℝ x₀ e = (0 : ℝ) →
      ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d) (u F : (E d) → ℝ)
        (M K H : ℝ),
      (∀ x ∈ ball x₀ s ∩ upperH e, (a x).IsSymm) →
      (∀ x ∈ ball x₀ s ∩ upperH e, ∀ ξ : E d, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (ball x₀ s ∩ upperH e) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (ball x₀ s ∩ upperH e) (fun x => b x i) α θ⁻¹) →
      (∃ A, MongeAmpere.HasC2AlphaBound (ball x₀ s ∩ upperH e) u α A) →
      ContinuousOn u (ball x₀ s ∩ {x | 0 ≤ inner ℝ x e}) →
      (∀ x ∈ ball x₀ s, inner ℝ x e = (0 : ℝ) → u x = 0) →
      (∀ x ∈ ball x₀ s ∩ upperH e, linOp a b u x = F x) →
      Holder2 (ball x₀ s ∩ upperH e) F α K H → 0 ≤ H →
      (∀ x ∈ ball x₀ s ∩ upperH e, |u x| ≤ M) →
      ∀ y ∈ ball x₀ (ρ * s) ∩ upperH e, ∀ z ∈ ball x₀ (ρ * s) ∩ upperH e,
        s * ‖fderiv ℝ u y‖ ≤ C * (M + s ^ 2 * K + s ^ 2 * s ^ α * H) ∧
        s ^ 2 * ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ C * (M + s ^ 2 * K + s ^ 2 * s ^ α * H) ∧
        s ^ 2 * s ^ α * ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖ ≤
          C * (M + s ^ 2 * K + s ^ 2 * s ^ α * H) * dist y z ^ α := by
  obtain ⟨C, ρ₀, hC, hρ₀, hR2⟩ := exists_hasC2AlphaBound_halfBall_var (n := d) he hα₀ hα₁ hθ
  set ρ := min ρ₀ 1 with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ one_pos
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  refine ⟨C, ρ, hC, hρ, hρ1, ?_⟩
  intro x₀ hx₀ s hs hs1 a b u F M K H hsym hell ha hb ⟨C', hC'0⟩ huc hu0 heq hF hH hM
  set B := ball x₀ s ∩ upperH e with hBdef
  have hBo : IsOpen B := isOpen_ball.inter (isOpen_upperH e)
  have hmapH : ∀ z ∈ unitHalfBall e, x₀ + s • z ∈ B := fun z hz => by
    refine ⟨?_, ?_⟩
    · have := mem_ball_affine (x₀ := x₀) hs hz.1; rwa [one_mul] at this
    · change 0 < inner ℝ (x₀ + s • z) e
      rw [mem_affine_upperH hx₀]; exact mul_pos hs hz.2
  have hdist : ∀ y z : E d, dist (x₀ + s • y) (x₀ + s • z) ≤ 1 * dist y z := fun y z => by
    rw [dist_affine x₀ hs.le]; exact mul_le_mul_of_nonneg_right hs1 dist_nonneg
  have hrα : max 1 ((1 : ℝ) ^ α) = 1 := by rw [Real.one_rpow, max_self]
  have hcomp : ∀ {g : (E d) → ℝ} {L : ℝ}, CAlphaBound B g α L →
      CAlphaBound (unitHalfBall e) (fun z => g (x₀ + s • z)) α L := fun {g L} hg => by
    have := hg.comp_lipschitz (t :=
        unitHalfBall e) hα₀.le zero_le_one hmapH fun y _ z _ => hdist y z
    rwa [hrα, mul_one] at this
  have hw := exists_hasC2AlphaBound_affine_halfBall hα₀ hα₁.le hs hs1 hx₀ hC'0
  have hA' : ∀ i j, CAlphaBound (unitHalfBall e) (fun z => a (x₀ + s • z) i j) α θ⁻¹ :=
    fun i j => hcomp (ha i j)
  have hB' : ∀ i, CAlphaBound (unitHalfBall e) (fun z => (s • b (x₀ + s • z)) i) α θ⁻¹ := by
    intro i
    have h1 := (hcomp (hb i)).const_mul s
    rw [abs_of_pos hs] at h1
    have h2 := h1.mono (mul_le_of_le_one_left (inv_nonneg.2 hθ.le) hs1)
    intro y hy z hz
    simpa only [PiLp.smul_apply, smul_eq_mul] using h2 y hy z hz
  have hsα : 0 < s ^ α := Real.rpow_pos_of_pos hs α
  set K' := s ^ 2 * K + s ^ 2 * s ^ α * H with hK'def
  have hF' : CAlphaBound (unitHalfBall e) (fun z => s ^ 2 * F (x₀ + s • z)) α K' := by
    intro p hp q hq
    obtain ⟨h1, h2⟩ := hF _ (hmapH p hp) _ (hmapH q hq)
    have hK0 : 0 ≤ K := (abs_nonneg _).trans h1
    have hH' : 0 ≤ s ^ 2 * s ^ α * H := by positivity
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    have hdα : 0 ≤ dist p q ^ α := Real.rpow_nonneg dist_nonneg α
    refine ⟨?_, ?_⟩
    · rw [abs_mul, abs_of_nonneg hs2]
      have := mul_le_mul_of_nonneg_left h1 hs2
      linarith
    · rw [dist_affine x₀ hs.le, Real.mul_rpow hs.le dist_nonneg] at h2
      rw [← mul_sub, abs_mul, abs_of_nonneg hs2]
      have := mul_le_mul_of_nonneg_left h2 hs2
      have hK2 : 0 ≤ s ^ 2 * K * dist p q ^ α := by positivity
      calc s ^ 2 * |F (x₀ + s • p) - F (x₀ + s • q)| ≤ s ^ 2 * (H * (s ^ α * dist p q ^ α)) :=
            this
        _ ≤ K' * dist p q ^ α := by rw [hK'def]; nlinarith
  have hC' := continuousOn_affine_upper hs hx₀ huc
  have h0' : ∀ z ∈ ball (0 : E d) 1, inner ℝ z e = (0 : ℝ) → u (x₀ + s • z) = 0 :=
    fun z hz hze => hu0 _ (by have := mem_ball_affine (x₀ := x₀) hs hz; rwa [one_mul] at this)
      (by rw [mem_affine_upperH hx₀, hze, mul_zero])
  have hL' : ∀ z ∈ unitHalfBall e, linOp (fun z => a (x₀ + s • z)) (fun z => s • b (x₀ + s • z))
      (fun z => u (x₀ + s • z)) z = s ^ 2 * F (x₀ + s • z) := fun z hz => by
    rw [linOp_affine hBo hC'0.2.1 (hmapH z hz), heq _ (hmapH z hz)]
  have hR := hR2 _ _ _ _ M K' (fun z hz => hsym _ (hmapH z hz))
    (fun z hz => hell _ (hmapH z hz)) hA' hB' hw hC' h0' hL' hF' (fun z hz => hM _ (hmapH z hz))
  have hR' := hasC2AlphaBound_mono_set hR (isOpen_ball.inter (isOpen_upperH e))
    (inter_subset_inter_left _ (ball_subset_ball (min_le_left ρ₀ 1)))
  -- unscaling
  have hpre : ∀ y ∈ ball x₀ (ρ * s) ∩ upperH e,
      s⁻¹ • (y - x₀) ∈ ball (0 : E d) ρ ∩ upperH e ∧ x₀ + s • (s⁻¹ • (y - x₀)) = y ∧ y ∈ B := by
    intro y hy
    have e1 : x₀ + s • (s⁻¹ • (y - x₀)) = y := by
      rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
    have hyb := mem_ball.1 hy.1
    rw [dist_eq_norm] at hyb
    refine ⟨⟨?_, ?_⟩, e1, ⟨?_, hy.2⟩⟩
    · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
        inv_mul_lt_iff₀ hs]
      linarith
    · change 0 < inner ℝ (s⁻¹ • (y - x₀)) e
      rw [real_inner_smul_left, inner_sub_left, hx₀, sub_zero]
      exact mul_pos (inv_pos.2 hs) hy.2
    · rw [mem_ball, dist_eq_norm]
      calc ‖y - x₀‖ < ρ * s := hyb
        _ ≤ 1 * s := mul_le_mul_of_nonneg_right hρ1 hs.le
        _ = s := one_mul s
  intro y hy z hz
  obtain ⟨hyz, ey, hyB⟩ := hpre y hy
  obtain ⟨hzz, ez, hzB⟩ := hpre z hz
  obtain ⟨-, k1, k2, k3⟩ := hR'.2.2 _ hyz _ hzz
  have hdy : DifferentiableAt ℝ u (x₀ + s • (s⁻¹ • (y - x₀))) := by
    rw [ey]
    exact (hC'0.2.1.differentiableOn (by norm_num)).differentiableAt (hBo.mem_nhds hyB)
  have hyB' : x₀ + s • (s⁻¹ • (y - x₀)) ∈ B := by rw [ey]; exact hyB
  have hzB' : x₀ + s • (s⁻¹ • (z - x₀)) ∈ B := by rw [ez]; exact hzB
  rw [norm_fderiv_unscale hs hdy, ey] at k1
  rw [fderiv_fderiv_unscale hBo hC'0.2.1 hyB', ey, norm_smul_bilin,
    Real.norm_of_nonneg (sq_nonneg s)] at k2
  rw [fderiv_fderiv_unscale hBo hC'0.2.1 hyB', fderiv_fderiv_unscale hBo hC'0.2.1 hzB', ey, ez,
    ← smul_sub, norm_smul_bilin, Real.norm_of_nonneg (sq_nonneg s)] at k3
  have hdd : dist (s⁻¹ • (y - x₀)) (s⁻¹ • (z - x₀)) = s⁻¹ * dist y z := by
    rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hs.le), dist_sub_right]
  rw [hdd, Real.mul_rpow (inv_nonneg.2 hs.le) dist_nonneg, Real.inv_rpow hs.le] at k3
  have hMK : M + K' = M + s ^ 2 * K + s ^ 2 * s ^ α * H := by rw [hK'def]; ring
  rw [hMK] at k1 k2 k3
  refine ⟨k1, k2, ?_⟩
  calc s ^ 2 * s ^ α * ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖ =
      s ^ α * (s ^ 2 * ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖) := by ring
    _ ≤ s ^ α * (C * (M + s ^ 2 * K + s ^ 2 * s ^ α * H) * ((s ^ α)⁻¹ * dist y z ^ α)) :=
        mul_le_mul_of_nonneg_left k3 hsα.le
    _ = C * (M + s ^ 2 * K + s ^ 2 * s ^ α * H) * dist y z ^ α := by field_simp

/-- Arithmetic of `exists_interior_scaled`. -/
theorem interior_arith {M K N1 N2 κ P R2 m : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) (hN1 : 0 ≤ N1)
    (hN2 : 0 ≤ N2) (hκ : 0 ≤ κ) (hP : 0 ≤ P) (hm : 0 ≤ m) (hP1 : P ≤ 1) (hP2 : P ≤ R2) :
    M + P * (K + (κ * M + κ * (2 * N1)) + m * (κ * N1 + κ * (2 * N2))) ≤
      (1 + κ * (3 + 3 * m)) * (M + R2 * K + P * (N1 + N2)) := by
  have h1 : P * K ≤ R2 * K := mul_le_mul_of_nonneg_right hP2 hK
  have h2 := mul_nonneg (mul_nonneg hκ hM) (sub_nonneg.2 hP1)
  have hR2 : 0 ≤ R2 := hP.trans hP2
  have h3 := mul_nonneg (mul_nonneg hκ hP) hN1
  have h4 := mul_nonneg (mul_nonneg hκ hP) hN2
  have h5 := mul_nonneg (mul_nonneg (mul_nonneg hκ hP) hm) hN1
  have h6 := mul_nonneg (mul_nonneg (mul_nonneg hκ hP) hm) hN2
  have h7 := mul_nonneg hκ hM
  have h8 := mul_nonneg (mul_nonneg hκ hm) hM
  have h9 := mul_nonneg (mul_nonneg hκ hR2) hK
  have h10 := mul_nonneg (mul_nonneg (mul_nonneg hκ hm) hR2) hK
  have h11 := mul_nonneg hP hN1
  have h12 := mul_nonneg hP hN2
  nlinarith

/-- The scaled interior estimate for `linOp a b u + c u = f` on `B_R(x)`, `0 < R ≤ 1`, with
`b · Du + c u` moved to the right-hand side: `R |Du(x)|`, `R² |D²u(x)|` and the `α`-Hölder
quotient of `D²u` between `x` and `B_{R/2}(x)` times `R^{2+α}` are
`≤ C (M + R² K + R^{2+α} (N1 + N2))`, where `M, N1, N2` bound `|u|, ‖Du‖, ‖D²u‖` on `B_R(x)`. -/
theorem exists_interior_scaled [NeZero d] {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : E d) (R : ℝ), 0 < R → R ≤ 1 →
      ∀ (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d) (c u f : (E d) → ℝ)
        (M N1 N2 K : ℝ),
      (∀ y ∈ ball x R, (a y).IsSymm) →
      (∀ y ∈ ball x R, ∀ ξ : E d, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a y i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (ball x R) (fun y => a y i j) α θ⁻¹) →
      (∀ i, CAlphaBound (ball x R) (fun y => b y i) α θ⁻¹) →
      CAlphaBound (ball x R) c α θ⁻¹ →
      (∃ A, MongeAmpere.HasC2AlphaBound (ball x R) u α A) →
      (∀ y ∈ ball x R, linOp a b u y + c y * u y = f y) → CAlphaBound (ball x R) f α K →
      (∀ y ∈ ball x R, |u y| ≤ M) → (∀ y ∈ ball x R, ‖fderiv ℝ u y‖ ≤ N1) →
      (∀ y ∈ ball x R, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ N2) →
      ∀ y ∈ ball x (R / 2),
        R * ‖fderiv ℝ u x‖ ≤ C * (M + R ^ 2 * K + R ^ 2 * R ^ α * (N1 + N2)) ∧
        R ^ 2 * ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C * (M + R ^ 2 * K + R ^ 2 * R ^ α * (N1 + N2)) ∧
        R ^ 2 * R ^ α * ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          C * (M + R ^ 2 * K + R ^ 2 * R ^ α * (N1 + N2)) * dist x y ^ α := by
  set κ := θ⁻¹ with hκ
  have hκ0 : 0 < κ := inv_pos.2 hθ
  set θ' := θ / (2 * (d * d + 1)) with hθ'
  have hθ'0 : 0 < θ' := by positivity
  have hθ'inv : θ'⁻¹ = 2 * (d * d + 1) * κ := by rw [hθ', hκ]; field_simp
  have hθ'le : θ' ≤ θ := div_le_self hθ.le (by have := mul_self_nonneg (d : ℝ); linarith)
  obtain ⟨c1, c2⟩ := interior_const_le (Nat.cast_nonneg d) hκ0.le
  obtain ⟨C₀, hC₀⟩ := exists_hasC2AlphaBound_of_nondivergence_rhs_ball (n := d) hα₀ hα₁ hθ'0
  set C₁ : ℝ := 1 + κ * (3 + 3 * d) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  refine ⟨max C₀ 0 * C₁, mul_nonneg (le_max_right _ _) hC₁0, ?_⟩
  intro x R hR hR1 a b c u f M N1 N2 K hsym hell ha hb hc ⟨A, hA⟩ heq hf hM hN1 hN2 y hy
  set W := ball x (3 / 4 * R) with hW
  have hWB : W ⊆ ball x R := ball_subset_ball (by linarith)
  have hWo : IsOpen W := isOpen_ball
  have hWc : Convex ℝ W := convex_ball _ _
  have hx : x ∈ W := mem_ball_self (by positivity)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (hWB hx))
  have hN10 : 0 ≤ N1 := (norm_nonneg _).trans (hN1 _ (hWB hx))
  have hN20 : 0 ≤ N2 := (norm_nonneg _).trans (hN2 _ (hWB hx))
  have hK0 : 0 ≤ K := hf.nonneg (hWB hx)
  have hdist : ∀ p ∈ W, ∀ q ∈ W, dist p q ≤ 2 := fun p hp q hq => by
    have h1 := mem_ball.1 hp; have h2 := mem_ball.1 hq
    calc dist p q ≤ dist p x + dist q x := dist_triangle_right _ _ _
      _ ≤ 2 := by linarith
  have huC : ContDiffOn ℝ 2 u W := hA.2.1.mono hWB
  have hud : ∀ p ∈ W, DifferentiableAt ℝ u p := fun p hp =>
    (huC.differentiableOn (by norm_num)).differentiableAt (hWo.mem_nhds hp)
  have hU : Holder2 W u α M (2 * N1) := by
    intro p hp q hq
    refine ⟨hM p (hWB hp), ?_⟩
    have h1 := hWc.norm_image_sub_le_of_norm_fderiv_le hud (fun z hz => hN1 z (hWB hz)) hq hp
    rw [Real.norm_eq_abs, ← dist_eq_norm] at h1
    have := rpow_two_mul_le dist_nonneg (hdist p hp q hq) hα₀ hα₁.le
    nlinarith
  have hD1 : ∀ i, Holder2 W (fun p => fderiv ℝ u p (stdE i)) α N1 (2 * N2) := by
    intro i p hp q hq
    refine ⟨(abs_clm_stdE_le _ i).trans (hN1 p (hWB hp)), ?_⟩
    have := abs_clm_stdE_le (fderiv ℝ u p - fderiv ℝ u q) i
    simp only [sub_apply] at this
    refine this.trans ((norm_fderiv_sub_le_of_hess hWo hWc huC
      (fun z hz => hN2 z (hWB hz)) hp hq).trans ?_)
    rw [← dist_eq_norm]
    have := rpow_two_mul_le dist_nonneg (hdist p hp q hq) hα₀ hα₁.le
    nlinarith
  have hT := Holder2.sum (s := W) (α := α) Finset.univ
    (F := fun i p => b p i * fderiv ℝ u p (stdE i)) (Mi := fun _ => κ * N1)
    (Hi := fun _ => κ * N1 + κ * (2 * N2))
    fun i _ => ((Holder2.of_cAlphaBound (hb i)).mono_set hWB).mul (hD1 i)
  have hcu := ((Holder2.of_cAlphaBound hc).mono_set hWB).mul hU
  have hg := (((Holder2.of_cAlphaBound hf).mono_set hWB).sub hcu).sub hT
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hg
  set Ff := K + (κ * M + κ * (2 * N1)) + d * (κ * N1 + κ * (2 * N2)) with hFf
  have hFf0 : 0 ≤ Ff := by positivity
  have key := hC₀ a u (fun p => f p - c p * u p - ∑ i, b p i * fderiv ℝ u p (stdE i)) M Ff x R
    hR hR1 (fun p hp => hsym p (hWB hp))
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
    (fun s hs => ⟨A, hasC2AlphaBound_mono_set hA isOpen_ball (ball_subset_ball (by linarith))⟩)
    (fun p hp => by
      have := heq p (hWB hp)
      rw [linOp_eq_stdE] at this
      linarith)
    (fun p hp q hq => by
      have := (hg p hp q hq).2
      rw [dist_eq_norm] at this
      exact this)
    hFf0 (fun p hp => hM p (hWB hp))
  have hxh : x ∈ ball x (R / 2) := mem_ball_self (by positivity)
  obtain ⟨-, k1, k2, -⟩ := key x hxh x hxh
  obtain ⟨-, -, -, k3⟩ := key x hxh y hy
  have hRα : R ^ α ≤ 1 := Real.rpow_le_one hR.le hR1 hα₀.le
  have hP : 0 ≤ R ^ 2 * R ^ α := by positivity
  have hP1 : R ^ 2 * R ^ α ≤ 1 :=
    (mul_le_mul (pow_le_one₀ hR.le hR1) hRα (by positivity) zero_le_one).trans_eq (one_mul 1)
  have hP2 : R ^ 2 * R ^ α ≤ R ^ 2 := mul_le_of_le_one_right (sq_nonneg R) hRα
  have hX := interior_arith hM0 hK0 hN10 hN20 hκ0.le hP (Nat.cast_nonneg d) hP1 hP2
  have hX0 : 0 ≤ M + R ^ 2 * R ^ α * Ff := by positivity
  have hC : C₀ * (M + R ^ 2 * R ^ α * Ff) ≤
      max C₀ 0 * C₁ * (M + R ^ 2 * K + R ^ 2 * R ^ α * (N1 + N2)) := by
    calc C₀ * (M + R ^ 2 * R ^ α * Ff) ≤ max C₀ 0 * (M + R ^ 2 * R ^ α * Ff) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
      _ ≤ max C₀ 0 * (C₁ * (M + R ^ 2 * K + R ^ 2 * R ^ α * (N1 + N2))) :=
          mul_le_mul_of_nonneg_left hX (le_max_right _ _)
      _ = _ := by ring
  refine ⟨k1.trans hC, k2.trans hC, k3.trans
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg dist_nonneg _))⟩

end MongeAmpere.BoundarySchauder

end
