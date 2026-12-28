/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.BoundaryFlattening
public import MongeAmpere.Elliptic.LinearDirichlet.Interpolation

/-!
# The global a priori `C^{2,α}` estimate on the unit ball

Step L7 of the linear Schauder theory used in the continuity method for (F7).
No weighted norms: the absorption is done on the whole ball with the plain constant `A` of
`HasC2AlphaBound B u α A`, and closed by iteration (`A ↦ A / 2 + D K`).

## Main results

* `hasC2AlphaBound_of_contract`: absorption by iteration.
* `exists_interior_holder`: `[D²u]_{α, B_{r/2}(x₀)} ≤ C (|u|₀ / r³ + ‖h‖_α + n θ⁻¹ ‖Du‖₀)` from
  the rescaled L5a, for `B_r(x₀) ⊆ B`.
* `holder_pair_cover`: covering of pairs of points of `B` (far / interior / boundary).
* `exists_hasC2AlphaBound_ball_global`: `‖u‖_{C^{2,α}(B)} ≤ C ‖h‖_{C^α(B)}` for
  `linOp a b u = h` in `B`, `u = 0` on `∂B`, `u ∈ C^{2,α}(B)` qualitatively.
-/

@[expose] public section

open Set Metric Filter Topology

namespace MongeAmpere

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

section Contract

theorem le_of_forall_geom {X c A₀ : ℝ} (h : ∀ k : ℕ, X ≤ c + A₀ * (1 / 2) ^ k) : X ≤ c := by
  have ht : Tendsto (fun k : ℕ => c + A₀ * (1 / 2 : ℝ) ^ k) atTop (𝓝 (c + A₀ * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  rw [mul_zero, add_zero] at ht
  exact ge_of_tendsto' ht h

/-- **Absorption by iteration**: if every `C^{2,α}` constant `A` of `u` on `V` improves to
`A / 2 + D`, then `2 D` is a constant. -/
theorem hasC2AlphaBound_of_contract {V : Set (E n)} {u : (E n) → ℝ} {α A₀ D : ℝ}
    (hD : 0 ≤ D) (h0 : MongeAmpere.HasC2AlphaBound V u α A₀)
    (hstep : ∀ A, MongeAmpere.HasC2AlphaBound V u α A →
      MongeAmpere.HasC2AlphaBound V u α (A / 2 + D)) :
    MongeAmpere.HasC2AlphaBound V u α (2 * D) := by
  have hk : ∀ k : ℕ, MongeAmpere.HasC2AlphaBound V u α (2 * D + A₀ * (1 / 2) ^ k) := by
    intro k
    induction k with
    | zero =>
      refine hasC2AlphaBound_mono_const h0 ?_
      simp only [pow_zero, mul_one]; linarith
    | succ k ih =>
      have := hstep _ ih
      refine hasC2AlphaBound_mono_const this (le_of_eq ?_)
      rw [pow_succ]; ring
  obtain ⟨hV, hu, -⟩ := h0
  refine ⟨hV, hu, fun x hx y hy => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact le_of_forall_geom fun k => ((hk k).2.2 x hx y hy).1
  · exact le_of_forall_geom fun k => ((hk k).2.2 x hx y hy).2.1
  · exact le_of_forall_geom fun k => ((hk k).2.2 x hx y hy).2.2.1
  · refine le_of_forall_geom (A₀ := A₀ * dist x y ^ α) fun k => ?_
    have := ((hk k).2.2 x hx y hy).2.2.2
    calc _ ≤ (2 * D + A₀ * (1 / 2) ^ k) * dist x y ^ α := this
      _ = 2 * D * dist x y ^ α + A₀ * dist x y ^ α * (1 / 2) ^ k := by ring

end Contract

section Interior

theorem interior_const_le {m κ : ℝ} (hm : 0 ≤ m) (hκ : 0 ≤ κ) :
    m * m * κ ≤ 2 * (m * m + 1) * κ ∧ κ + κ ≤ 2 * (m * m + 1) * κ := by
  have hmm : 0 ≤ m * m := mul_nonneg hm hm
  constructor <;> nlinarith [mul_nonneg hmm hκ]

/-- **Interior Hölder bound of `D²u` at scale `r`** (from the rescaled L5a), for `linOp a b u = h`
on `B`, `B_r(x₀) ⊆ B`: `[D²u]_{α, B_{r/2}(x₀)} ≤ C (|u|₀ / r³ + ‖h‖_α + ‖Du‖₀ + ‖D²u‖₀)`. -/
theorem exists_interior_holder [NeZero n] {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : E n) (r : ℝ), 0 < r → r ≤ 1 → ball x₀ r ⊆ ball (0 : E n) 1 →
      ∀ (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n) (u h : (E n) → ℝ)
        (A N0 N2 K : ℝ),
      (∀ x ∈ ball (0 : E n) 1, (a x).IsSymm) →
      (∀ x ∈ ball (0 : E n) 1, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (ball (0 : E n) 1) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (ball (0 : E n) 1) (fun x => b x i) α θ⁻¹) →
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) u α A →
      (∀ x ∈ ball (0 : E n) 1, linOp a b u x = h x) → CAlphaBound (ball (0 : E n) 1) h α K →
      (∀ x ∈ ball (0 : E n) 1, |u x| ≤ N0) →
      (∀ x ∈ ball (0 : E n) 1, ‖fderiv ℝ u x‖ ≤ N2 ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ N2) →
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
  intro x₀ r hr hr1 hsub a b u h A N0 N2 K hsym hell ha hb hu heq hh hN0 hN x hx y hy
  set W := ball x₀ (3 / 4 * r) with hW
  have hWB : W ⊆ ball (0 : E n) 1 := (ball_subset_ball (by linarith)).trans hsub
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

section Global

/-- Covering of pairs: far pairs by the sup bound, near interior pairs by the interior estimate,
near boundary pairs by the boundary estimate at `e = x / ‖x‖`. -/
theorem holder_pair_cover {u : (E n) → ℝ} {α N2 r c CI Bc : ℝ} (hα₀ : 0 < α)
    (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 < c) (hc1 : c ≤ 1) (hCI : 0 ≤ CI) (hBc : 0 ≤ Bc)
    (hN : ∀ x ∈ ball (0 : E n) 1, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ N2)
    (hint : ∀ x₀ : E n, ball x₀ (2 * (c * r / 3)) ⊆ ball (0 : E n) 1 →
      ∀ x ∈ ball x₀ (2 * (c * r / 3) / 2), ∀ y ∈ ball x₀ (2 * (c * r / 3) / 2),
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ CI * dist x y ^ α)
    (hbd : ∀ e : E n, ‖e‖ = 1 →
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1 ∩ ball e (c * r)) u α Bc) :
    ∀ x ∈ ball (0 : E n) 1, ∀ y ∈ ball (0 : E n) 1,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
        (2 * N2 / (c * r / 3) ^ α + CI + Bc) * dist x y ^ α := by
  intro x hx y hy
  set δ := c * r / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ3 : δ ≤ 1 / 3 := by
    rw [hδ]
    have : c * r ≤ 1 := by
      calc c * r ≤ 1 * 1 := mul_le_mul hc1 hr1 hr.le zero_le_one
        _ = 1 := one_mul 1
    linarith
  have hd0 : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg _
  have hN20 : 0 ≤ N2 := (norm_nonneg (fderiv ℝ (fderiv ℝ u) x)).trans (hN x hx)
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ0 _
  have hT1 : 0 ≤ 2 * N2 / δ ^ α * dist x y ^ α := by positivity
  rcases le_or_gt δ (dist x y) with hfar | hnear
  · -- far pairs
    have h1 : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ 2 * N2 :=
      (norm_sub_le (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) y)).trans
        (by linarith [hN x hx, hN y hy])
    have h2 : δ ^ α ≤ dist x y ^ α := Real.rpow_le_rpow hδ0.le hfar hα₀.le
    have h3 : 2 * N2 ≤ 2 * N2 / δ ^ α * dist x y ^ α := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδα]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have : 0 ≤ (CI + Bc) * dist x y ^ α := by positivity
    calc _ ≤ 2 * N2 / δ ^ α * dist x y ^ α := h1.trans h3
      _ ≤ _ := by rw [add_mul, add_mul]; linarith [mul_nonneg hCI hd0, mul_nonneg hBc hd0]
  have hxn : ‖x‖ < 1 := by simpa using hx
  rcases le_or_gt ‖x‖ (1 - 2 * δ) with hin | hout
  · -- interior pairs
    have hsub : ball x (2 * δ) ⊆ ball (0 : E n) 1 := fun z hz => by
      rw [mem_ball, dist_zero_right]
      have := mem_ball.1 hz
      calc ‖z‖ ≤ ‖x‖ + dist z x := by
            rw [dist_eq_norm]; linarith [norm_sub_norm_le z x, norm_le_insert' z x]
        _ < 1 := by linarith
    have hxm : x ∈ ball x (2 * δ / 2) := mem_ball_self (by positivity)
    have hym : y ∈ ball x (2 * δ / 2) := by
      rw [mem_ball, dist_comm]; linarith
    have := hint x hsub x hxm y hym
    calc _ ≤ CI * dist x y ^ α := this
      _ ≤ _ := by
          rw [add_mul, add_mul]; linarith [mul_nonneg hBc hd0]
  · -- boundary pairs
    have hx0 : 0 < ‖x‖ := by linarith
    set e : E n := ‖x‖⁻¹ • x with he
    have he1 : ‖e‖ = 1 := by
      rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hx0.le), inv_mul_cancel₀ hx0.ne']
    have hxe : ‖x - e‖ = 1 - ‖x‖ := by
      have : x - e = (1 - ‖x‖⁻¹) • x := by rw [he, sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonpos]
      · field_simp; ring
      · have : 1 ≤ ‖x‖⁻¹ := (one_le_inv₀ hx0).2 hxn.le
        linarith
    have hcr : c * r = 3 * δ := by rw [hδ]; ring
    have hxb : x ∈ ball (0 : E n) 1 ∩ ball e (c * r) := ⟨hx, by
      rw [mem_ball, dist_eq_norm, hxe, hcr]; linarith⟩
    have hyb : y ∈ ball (0 : E n) 1 ∩ ball e (c * r) := ⟨hy, by
      rw [mem_ball, hcr]
      calc dist y e ≤ dist y x + dist x e := dist_triangle _ _ _
        _ < δ + 2 * δ := by
            rw [dist_comm, dist_eq_norm x e, hxe]; exact add_lt_add hnear (by linarith)
        _ = 3 * δ := by ring⟩
    have := ((hbd e he1).2.2 x hxb y hyb).2.2.2
    calc _ ≤ Bc * dist x y ^ α := this
      _ ≤ _ := by
          rw [add_mul, add_mul]; linarith [mul_nonneg hCI hd0]

theorem global_arith {A K C0 ε Cε p q t m w β : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hC0 : 0 ≤ C0)
    (hε : 0 ≤ ε) (hCε : 0 ≤ Cε) (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (hm : 0 ≤ m) (hw : 0 ≤ w) (hβ : β ≤ 1 / 8) (hQε : (p + q * (t + 1 + m) + w) * ε ≤ 1 / 8) :
    p * (ε * A + Cε * (C0 * K)) +
        q * (t * (C0 * K) + K + m * (ε * A + Cε * (C0 * K))) +
        (β * A + w * (C0 * K + (ε * A + Cε * (C0 * K)) + K)) ≤
      A / 2 + (((p + q * (t + 1 + m) + w) * (1 + Cε) + Cε + 1) * C0 +
        (p + q * (t + 1 + m) + w)) * K := by
  set N0 := C0 * K with hN0
  set N2 := ε * A + Cε * N0 with hN2
  set Q := p + q * (t + 1 + m) + w with hQ
  have hN00 : 0 ≤ N0 := by positivity
  have hN20 : 0 ≤ N2 := by positivity
  set X := N0 + N2 + K with hX
  have h1 : p * N2 ≤ p * X := mul_le_mul_of_nonneg_left (by linarith) hp
  have h2 : q * (t * N0 + K + m * N2) ≤ q * ((t + 1 + m) * X) := by
    refine mul_le_mul_of_nonneg_left ?_ hq
    have a1 : t * N0 ≤ t * X := mul_le_mul_of_nonneg_left (by linarith) ht
    have a2 : m * N2 ≤ m * X := mul_le_mul_of_nonneg_left (by linarith) hm
    nlinarith
  have hQX : Q * X = Q * N0 + (Q * ε) * A + Q * Cε * N0 + Q * K := by
    rw [hX, hN2]; ring
  have h3 : (Q * ε) * A ≤ 1 / 8 * A := mul_le_mul_of_nonneg_right hQε hA
  have h4 : β * A ≤ 1 / 8 * A := mul_le_mul_of_nonneg_right hβ hA
  have hQ0 : 0 ≤ Q := by positivity
  have hD : ((Q * (1 + Cε) + Cε + 1) * C0 + Q) * K = Q * N0 + Q * Cε * N0 + (Cε + 1) * N0 +
      Q * K := by rw [hN0]; ring
  have h5 : 0 ≤ (Cε + 1) * N0 := by positivity
  have e1 : p * X + q * ((t + 1 + m) * X) + w * X = Q * X := by rw [hQ]; ring
  rw [hD]
  nlinarith

theorem D_bounds {Q Cε C0 : ℝ} (hQ : 0 ≤ Q) (hCε : 0 ≤ Cε) (hC0 : 0 ≤ C0) :
    Cε * C0 ≤ (Q * (1 + Cε) + Cε + 1) * C0 + Q ∧ C0 ≤ (Q * (1 + Cε) + Cε + 1) * C0 + Q := by
  have h1 : 0 ≤ Q * (1 + Cε) * C0 := by positivity
  constructor <;> nlinarith

/-- **Global a priori `C^{2,α}` estimate on the unit ball (L7)**: for `linOp a b u = h` in `B`,
`u = 0` on `∂B`, `a` symmetric, `θ`-elliptic, `a, b` in `C^α(B̄)` with constants `θ⁻¹`, and
`u ∈ C^{2,α}(B)` qualitatively: `‖u‖_{C^{2,α}(B)} ≤ C ‖h‖_{C^α(B)}`. Proof: `C⁰` bound (L1),
interpolation (L2), interior (L5a) and boundary (L6) local estimates at a fixed scale `r` with
`C_B r^α ≤ 1/8`, covering of pairs (`holder_pair_cover`), and absorption by iteration
(`hasC2AlphaBound_of_contract`). -/
theorem exists_hasC2AlphaBound_ball_global [NeZero n] {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n)
      (u h : (E n) → ℝ) (K : ℝ),
      (∀ x ∈ closedBall (0 : E n) 1, (a x).IsSymm) →
      (∀ x ∈ closedBall (0 : E n) 1, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (closedBall (0 : E n) 1) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (closedBall (0 : E n) 1) (fun x => b x i) α θ⁻¹) →
      (∃ A : ℝ, MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) u α A) →
      ContinuousOn u (closedBall (0 : E n) 1) → (∀ x : E n, ‖x‖ = 1 → u x = 0) →
      (∀ x ∈ ball (0 : E n) 1, linOp a b u x = h x) → CAlphaBound (ball (0 : E n) 1) h α K →
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) u α (C * K) := by
  obtain ⟨CB, c, hCB, hc, hc1, hBd⟩ := exists_hasC2AlphaBound_ball_bdry_local (n := n) hα₀ hα₁ hθ
  obtain ⟨CI, hCI, hInt⟩ := exists_interior_holder (n := n) hα₀ hα₁ hθ
  set κ := θ⁻¹ with hκ
  have hκ0 : 0 < κ := inv_pos.2 hθ
  set C0 := κ * Real.exp (2 * (|κ| / θ + 1) * 1) with hC0
  have hC00 : 0 ≤ C0 := by positivity
  -- the scale
  set r := ((8 * CB + 1)⁻¹) ^ α⁻¹ with hr
  have hb0 : 0 < (8 * CB + 1)⁻¹ := by positivity
  have hb1 : (8 * CB + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hr0 : 0 < r := Real.rpow_pos_of_pos hb0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one hb0.le hb1 (inv_nonneg.2 hα₀.le)
  have hrα : r ^ α = (8 * CB + 1)⁻¹ := Real.rpow_inv_rpow hb0.le hα₀.ne'
  have hβ : CB * r ^ α ≤ 1 / 8 := by
    rw [hrα, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith
  set δ := c * r / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  have hcr : c * r ≤ 1 := by
    calc c * r ≤ 1 * 1 := mul_le_mul hc1 hr1 hr0.le zero_le_one
      _ = 1 := one_mul 1
  set ri := 2 * δ with hri
  have hri0 : 0 < ri := by positivity
  have hri1 : ri ≤ 1 := by rw [hri, hδ]; linarith
  set p := 2 / δ ^ α with hp
  set t := 1 / ri ^ 3 with ht
  set m := 3 * (n : ℝ) * κ with hm
  set w := CB / r ^ 3 with hw
  have hp0 : 0 ≤ p := by positivity
  have ht0 : 0 ≤ t := by positivity
  have hm0 : 0 ≤ m := by positivity
  have hw0 : 0 ≤ w := by positivity
  set Q := p + CI * (t + 1 + m) + w with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set ε := 1 / (8 * (Q + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hQε : Q * ε ≤ 1 / 8 := by
    rw [hε, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hε2 : ε ≤ 1 / 2 := by
    rw [hε, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨Cε, hCε0, hI⟩ := exists_interp_convex (n := n) (r := 1) (R := 1) (β := α) one_pos
    zero_le_one hα₀ hε0
  set D := (Q * (1 + Cε) + Cε + 1) * C0 + Q with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨2 * D, by positivity, ?_⟩
  intro a b u h K hsym hell ha hb ⟨A₀, hA₀⟩ huc hu0 heq hh
  have h0B : (0 : E n) ∈ ball (0 : E n) 1 := by simp
  have hK0 : 0 ≤ K := hh.nonneg h0B
  have hBc : ball (0 : E n) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  -- the `C⁰` bound
  have hC0bd : ∀ x ∈ ball (0 : E n) 1, |u x| ≤ C0 * K := by
    intro x hx
    have := abs_le_of_abs_linOp_le (M := 0) (R := 1) (c := 0) (B := κ) isOpen_ball hθ hK0
      ball_subset_closedBall (fun y hy => hell y (hBc hy))
      (fun y hy i => (hb i).abs_le (hBc hy)) (by rwa [closure_ball _ one_ne_zero])
      hA₀.2.1 (fun y hy => by rw [heq y hy]; exact hh.abs_le hy)
      (fun y hy => by
        rw [frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right] at hy
        rw [hu0 y hy, abs_zero]) x (subset_closure hx)
    refine this.trans (le_of_eq ?_)
    rw [hC0, hκ]; ring
  have hstep : ∀ A, MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) u α A →
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) u α (A / 2 + D * K) := by
    intro A hA
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA.2.2 0 h0B 0 h0B).1
    have hIx := hI (ball (0 : E n) 1) 0 u (C0 * K) A isOpen_ball (convex_ball 0 1) subset_rfl
      (fun x hx => by rw [sub_zero]; exact (mem_ball_zero_iff.1 hx).le) hA.2.1 hA0 hC0bd
      (fun p hp q hq => by
        have := (hA.2.2 p hp q hq).2.2.2; rwa [dist_eq_norm p q] at this)
    set N2 := ε * A + Cε * (C0 * K) with hN2
    have hN : ∀ x ∈ ball (0 : E n) 1,
        ‖fderiv ℝ u x‖ ≤ N2 ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ N2 := fun x hx =>
      ⟨(hIx x hx).2, (hIx x hx).1⟩
    have hint := fun x₀ hsub => hInt x₀ ri hri0 hri1 hsub a b u h A (C0 * K) N2 K
      (fun x hx => hsym x (hBc hx)) (fun x hx => hell x (hBc hx))
      (fun i j => (ha i j).mono_set hBc) (fun i => (hb i).mono_set hBc) hA heq hh hC0bd hN
    have hbd := fun e he => hBd e he r hr0 hr1 a b u h A (C0 * K) N2 K hsym hell ha hb hA huc
      hu0 heq hh hC0bd hN
    have hN20 : 0 ≤ N2 := by positivity
    have claim := holder_pair_cover hα₀ hr0 hr1 hc hc1
      (CI := CI * (C0 * K / ri ^ 3 + K + 3 * n * θ⁻¹ * N2)) (by positivity) (by positivity)
      (fun x hx => (hN x hx).2) hint hbd
    have hfin : 2 * N2 / (c * r / 3) ^ α + CI * (C0 * K / ri ^ 3 + K + 3 * n * θ⁻¹ * N2) +
        CB * (r ^ α * A + (C0 * K + N2 + K) / r ^ 3) ≤ A / 2 + D * K := by
      have e1 : 2 * N2 / (c * r / 3) ^ α + CI * (C0 * K / ri ^ 3 + K + 3 * n * θ⁻¹ * N2) +
          CB * (r ^ α * A + (C0 * K + N2 + K) / r ^ 3) =
          p * (ε * A + Cε * (C0 * K)) +
            CI * (t * (C0 * K) + K + m * (ε * A + Cε * (C0 * K))) +
            ((CB * r ^ α) * A + w * (C0 * K + (ε * A + Cε * (C0 * K)) + K)) := by
        rw [hp, ht, hm, hw, hN2, hδ, hκ]; ring
      rw [e1, hD]
      exact global_arith hA0 hK0 hC00 hε0.le hCε0 hp0 hCI ht0 hm0 hw0 hβ hQε
    obtain ⟨d1, d2⟩ := D_bounds hQ0 hCε0 hC00
    have hDK : Cε * (C0 * K) ≤ D * K := by
      rw [hD, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right d1 hK0
    have hN2le : N2 ≤ A / 2 + D * K := by
      have := mul_le_mul_of_nonneg_right hε2 hA0
      rw [hN2]; linarith
    refine ⟨isOpen_ball, hA.2.1, fun x hx y hy => ⟨?_, (hN x hx).1.trans hN2le,
      (hN x hx).2.trans hN2le, ?_⟩⟩
    · refine (hC0bd x hx).trans ?_
      have : C0 * K ≤ D * K := mul_le_mul_of_nonneg_right (hD ▸ d2) hK0
      linarith
    · exact (claim x hx y hy).trans
        (mul_le_mul_of_nonneg_right hfin (Real.rpow_nonneg dist_nonneg _))
  have := hasC2AlphaBound_of_contract (by positivity) hA₀ hstep
  exact hasC2AlphaBound_mono_const this (le_of_eq (by ring))

end Global

end MongeAmpere

end
