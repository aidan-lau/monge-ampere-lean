/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Perron.UnitBallEstimate

/-!
# Dirichlet problem on the unit ball with `c ≤ 0`

Part of the proof of `existsUnique_dirichlet_of_elliptic`. Method of continuity from the
`MongeAmpere` library's `c = 0` result (`exists_linear_dirichlet_ball`) along
`L_s = linOp a b + s c`, `s ∈ [0, 1]`, following the library's `solvable_near`: no Banach space is
built; each step is a Picard iteration `L_{s₀} v_{k+1} = h - (s - s₀) c v_k` with the uniform
estimate `exists_hasC2AlphaBound_ball_global_c`, and the limit is taken by Arzelà–Ascoli in
`C^{2,α}` (`exists_limit_of_hasC2AlphaBound`).

## Main results

* `SolvableC`: `L_s` is solvable with zero boundary values for all `C^α(B)` data.
* `exists_solution_of_tendsto_c`: limits of approximate solutions.
* `solvable_near_c`: one step of the method of continuity.
* `exists_dirichlet_ball_c`: existence with `‖v‖_{C^{2,α}(B)} ≤ C ‖h‖_{C^α(B)}`, `v = 0` on `∂B`.
* `exists_dirichlet_ball_c_bdry`: boundary data `φ ∈ C^{2,α}(B) ∩ C(B̄)`.
* `eqOn_dirichlet_ball_c`: uniqueness.
-/

@[expose] public section

open Set Metric Filter Topology
open MongeAmpere

namespace MongeAmpere.LinearDirichlet

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `L_s = linOp a b + s c` is solvable on the unit ball, with zero boundary values and a
`C^{2,α}` solution, for every `C^α(B)` right-hand side. -/
def SolvableC (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d) (c : (E d) → ℝ)
    (α s : ℝ) : Prop :=
  ∀ (h : (E d) → ℝ) (K : ℝ), CAlphaBound (ball (0 : E d) 1) h α K →
    ∃ v : (E d) → ℝ, ContinuousOn v (closedBall (0 : E d) 1) ∧
      (∃ A, MongeAmpere.HasC2AlphaBound (ball (0 : E d) 1) v α A) ∧
      (∀ x : E d, ‖x‖ = 1 → v x = 0) ∧
      ∀ x ∈ ball (0 : E d) 1, linOp a b v x + s * c x * v x = h x

/-- **Limits of approximate solutions** of `linOp a b v + s c v = h`. -/
theorem exists_solution_of_tendsto_c {α A s : ℝ} (hα : 0 < α)
    {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d} {c h : (E d) → ℝ}
    {w : ℕ → (E d) → ℝ} (hwc : ∀ k, ContinuousOn (w k) (closedBall (0 : E d) 1))
    (hw : ∀ k, MongeAmpere.HasC2AlphaBound (ball (0 : E d) 1) (w k) α A)
    (hw0 : ∀ k, ∀ x : E d, ‖x‖ = 1 → w k x = 0)
    (hL : ∀ x ∈ ball (0 : E d) 1,
      Tendsto (fun k => linOp a b (w k) x + s * c x * w k x) atTop (𝓝 (h x))) :
    ∃ v : (E d) → ℝ, ContinuousOn v (closedBall (0 : E d) 1) ∧
      MongeAmpere.HasC2AlphaBound (ball (0 : E d) 1) v α A ∧
      (∀ x : E d, ‖x‖ = 1 → v x = 0) ∧
      ∀ x ∈ ball (0 : E d) 1, linOp a b v x + s * c x * v x = h x := by
  have hcl : closure (ball (0 : E d) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  obtain ⟨φ, hφ, v, hvc, hv, hunif, hder⟩ := exists_limit_of_hasC2AlphaBound isBounded_ball
    (convex_ball (0 : E d) 1) hα (w := w) (fun k => by rw [hcl]; exact hwc k) hw
  rw [hcl] at hvc hunif
  refine ⟨v, hvc, hv, fun x hx => ?_, fun x hx => ?_⟩
  · have hxB : x ∈ closedBall (0 : E d) 1 := by rw [mem_closedBall, dist_zero_right, hx]
    have h1 := hunif.tendsto_at hxB
    have e : (fun k => w (φ k) x) = fun _ => 0 := funext fun k => hw0 _ x hx
    rw [e] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · have hpt : Tendsto (fun k => w (φ k) x) atTop (𝓝 (v x)) :=
      hunif.tendsto_at (ball_subset_closedBall hx)
    exact tendsto_nhds_unique ((tendsto_linOp a b (hder x hx).1 (hder x hx).2).add
      (hpt.const_mul (s * c x))) ((hL x hx).comp hφ.tendsto_atTop)

/-- The coefficient `s c` for `s ∈ [0, 1]` keeps the hypotheses on `c`. -/
theorem smul_coeff {α θ s : ℝ} (hθ : 0 < θ) (hs : s ∈ Icc (0 : ℝ) 1) {c : (E d) → ℝ}
    (hc : CAlphaBound (ball (0 : E d) 1) c α θ⁻¹) (hc0 : ∀ x ∈ ball (0 : E d) 1, c x ≤ 0) :
    CAlphaBound (ball (0 : E d) 1) (fun x => s * c x) α θ⁻¹ ∧
      ∀ x ∈ ball (0 : E d) 1, s * c x ≤ 0 := by
  refine ⟨(hc.const_mul s).mono ?_, fun x hx => mul_nonpos_of_nonneg_of_nonpos hs.1 (hc0 x hx)⟩
  rw [abs_of_nonneg hs.1]
  exact mul_le_of_le_one_left (inv_nonneg.2 hθ.le) hs.2

/-- **One step of the method of continuity** for `L_s = linOp a b + s c`: if `L_{s₀}` is
solvable, so is `L_s` for `|s - s₀| ≤ δ`, `δ = δ(d, α, θ)`. -/
theorem solvable_near_c [NeZero d] {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d)
      (c : (E d) → ℝ),
      (∀ x ∈ closedBall (0 : E d) 1, (a x).IsSymm) →
      (∀ x ∈ closedBall (0 : E d) 1, ∀ ξ : E d, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (closedBall (0 : E d) 1) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (closedBall (0 : E d) 1) (fun x => b x i) α θ⁻¹) →
      CAlphaBound (ball (0 : E d) 1) c α θ⁻¹ → (∀ x ∈ ball (0 : E d) 1, c x ≤ 0) →
      ∀ s₀ s : ℝ, s₀ ∈ Icc (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 → |s - s₀| ≤ δ →
      SolvableC a b c α s₀ → SolvableC a b c α s := by
  obtain ⟨C, hC0, hC⟩ := exists_hasC2AlphaBound_ball_global_c (d := d) hα₀ hα₁ hθ
  set M := 6 * θ⁻¹ with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨1 / (2 * (C * M + 1)), by positivity, ?_⟩
  intro a b c hsym hell ha hb hc hc0 s₀ s hs₀ hs hδ hS
  unfold SolvableC at hS ⊢
  intro h K hh
  obtain ⟨hc₀, hc₀0⟩ := smul_coeff hθ hs₀ hc hc0
  -- the perturbation `P w = c w`
  set P : ((E d) → ℝ) → (E d) → ℝ := fun w x => c x * w x with hP
  have hPb : ∀ w A, MongeAmpere.HasC2AlphaBound (ball (0 : E d) 1) w α A →
      CAlphaBound (ball (0 : E d) 1) (P w) α (M * A) := fun w A hw =>
    (hc.mul (cAlphaBound_of_hasC2AlphaBound_ball hα₀ hα₁.le hw)).mono
      (le_of_eq (by rw [hM]; ring))
  have hq : C * (M * |s - s₀|) ≤ 1 / 2 := by
    have hCM : 0 ≤ C * M := mul_nonneg hC0 hM0
    calc C * (M * |s - s₀|) = (C * M) * |s - s₀| := by ring
      _ ≤ (C * M) * (1 / (2 * (C * M + 1))) := mul_le_mul_of_nonneg_left hδ hCM
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          nlinarith
  have h0 : (0 : E d) ∈ ball (0 : E d) 1 := mem_ball_self one_pos
  have hK : 0 ≤ K := hh.nonneg h0
  set B := 2 * C * K with hB
  have hB0 : 0 ≤ B := by positivity
  choose! sol hsol using hS
  set K' := K + |s - s₀| * (M * B) with hK'
  set g : ((E d) → ℝ) → (E d) → ℝ := fun w x => h x - (s - s₀) * P w x with hg
  have hgC : ∀ w, MongeAmpere.HasC2AlphaBound (ball (0 : E d) 1) w α B →
      CAlphaBound (ball (0 : E d) 1) (g w) α K' := fun w hw =>
    hh.sub ((hPb w B hw).const_mul (s - s₀))
  -- the Picard sequence `L_{s₀} v_{k+1} = h - (s - s₀) c v_k`
  let v : ℕ → (E d) → ℝ := fun k =>
    Nat.rec (motive := fun _ => (E d) → ℝ) (sol h K) (fun _ w => sol (g w) K') k
  have hv0 : v 0 = sol h K := rfl
  have hvs : ∀ k, v (k + 1) = sol (g (v k)) K' := fun k => rfl
  have hgood : ∀ k, ContinuousOn (v k) (closedBall (0 : E d) 1) ∧
      MongeAmpere.HasC2AlphaBound (ball (0 : E d) 1) (v k) α B ∧
      (∀ x : E d, ‖x‖ = 1 → v k x = 0) := by
    intro k
    induction k with
    | zero =>
      obtain ⟨hc', hA, z, e⟩ := hsol h K hh
      rw [hv0]
      refine ⟨hc', hasC2AlphaBound_mono_const
        (hC a b (fun x => s₀ * c x) _ h K hsym hell ha hb hc₀ hc₀0 hA hc' z e hh) ?_, z⟩
      rw [hB]; nlinarith [mul_nonneg hC0 hK]
    | succ k ih =>
      obtain ⟨hc', hA, z, e⟩ := hsol (g (v k)) K' (hgC _ ih.2.1)
      rw [hvs]
      refine ⟨hc', hasC2AlphaBound_mono_const
        (hC a b (fun x => s₀ * c x) _ _ K' hsym hell ha hb hc₀ hc₀0 hA hc' z e
          (hgC _ ih.2.1)) ?_, z⟩
      have e1 : C * K' = C * K + (C * (M * |s - s₀|)) * B := by rw [hK']; ring
      rw [e1]
      have := mul_le_mul_of_nonneg_right hq hB0
      have e2 : C * K = B / 2 := by rw [hB]; ring
      linarith
  have heq : ∀ k, ∀ x ∈ ball (0 : E d) 1,
      linOp a b (v (k + 1)) x + s₀ * c x * v (k + 1) x = g (v k) x := fun k x hx => by
    rw [hvs]; exact (hsol (g (v k)) K' (hgC _ (hgood k).2.1)).2.2.2 x hx
  -- geometric decay of the differences
  have hdiff : ∀ k, MongeAmpere.HasC2AlphaBound (ball (0 : E d) 1)
      (fun x => v (k + 1) x - v k x) α (2 * B * (1 / 2) ^ k) := by
    intro k
    induction k with
    | zero =>
      exact hasC2AlphaBound_mono_const (hasC2AlphaBound_sub (hgood 1).2.1 (hgood 0).2.1)
        (le_of_eq (by ring))
    | succ k ih =>
      have hc := fun x (hx : x ∈ ball (0 : E d) 1) j =>
        (hgood j).2.1.2.1.contDiffAt (isOpen_ball.mem_nhds hx)
      have hL : ∀ x ∈ ball (0 : E d) 1,
          linOp a b (fun y => v (k + 2) y - v (k + 1) y) x +
              s₀ * c x * (v (k + 2) x - v (k + 1) x) =
            -(s - s₀) * P (fun y => v (k + 1) y - v k y) x := by
        intro x hx
        rw [linOp_sub _ _ (hc x hx (k + 2)) (hc x hx (k + 1))]
        have e1 := heq (k + 1) x hx
        have e2 := heq k x hx
        simp only [hg, hP] at e1 e2 ⊢
        linear_combination e1 - e2
      have hR := (hPb _ _ ih).const_mul (-(s - s₀))
      have hbd := hC a b (fun x => s₀ * c x) _ _ _ hsym hell ha hb hc₀ hc₀0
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
  have hlim : ∀ x ∈ ball (0 : E d) 1,
      Tendsto (fun k => linOp a b (v (k + 1)) x + s * c x * v (k + 1) x) atTop (𝓝 (h x)) := by
    intro x hx
    have hbd : ∀ k, |linOp a b (v (k + 1)) x + s * c x * v (k + 1) x - h x| ≤
        |s - s₀| * (M * (2 * B)) * (1 / 2) ^ k := by
      intro k
      have e : linOp a b (v (k + 1)) x + s * c x * v (k + 1) x - h x =
          (s - s₀) * P (fun y => v (k + 1) y - v k y) x := by
        have e1 := heq k x hx
        simp only [hg, hP] at e1 ⊢
        linear_combination e1
      rw [e, abs_mul]
      have := (hPb _ _ (hdiff k)).abs_le hx
      calc |s - s₀| * |P (fun y => v (k + 1) y - v k y) x| ≤
            |s - s₀| * (M * (2 * B * (1 / 2) ^ k)) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = |s - s₀| * (M * (2 * B)) * (1 / 2) ^ k := by ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun k : ℕ => |s - s₀| * (M * (2 * B)) * (1 / 2 : ℝ) ^ k) atTop
        (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (|s - s₀| * (M * (2 * B)))
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun k => (Real.norm_eq_abs _).le.trans (hbd k)) ht
  obtain ⟨w, hwc, hw, hw0, hwL⟩ := exists_solution_of_tendsto_c hα₀ (w := fun k => v (k + 1))
    (fun k => (hgood (k + 1)).1) (fun k => (hgood (k + 1)).2.1) (fun k => (hgood (k + 1)).2.2)
    hlim
  exact ⟨w, hwc, ⟨B, hw⟩, hw0, hwL⟩

/-- **Dirichlet problem on the unit ball with `c ≤ 0`**, zero boundary values: for `a`
symmetric, `θ`-elliptic, `a, b ∈ C^α(B̄)`, `c ≤ 0` with `‖c‖_{C^α(B)} ≤ θ⁻¹` (constants `θ⁻¹`)
and `h ∈ C^α(B)` there is `v ∈ C^{2,α}(B) ∩ C(B̄)`, `v = 0` on `∂B`, with
`linOp a b v + c v = h` in `B` and `‖v‖_{C^{2,α}(B)} ≤ C ‖h‖_{C^α(B)}`. -/
theorem exists_dirichlet_ball_c [NeZero d] {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d)
      (c h : (E d) → ℝ) (K : ℝ),
      (∀ x ∈ closedBall (0 : E d) 1, (a x).IsSymm) →
      (∀ x ∈ closedBall (0 : E d) 1, ∀ ξ : E d, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (closedBall (0 : E d) 1) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (closedBall (0 : E d) 1) (fun x => b x i) α θ⁻¹) →
      CAlphaBound (ball (0 : E d) 1) c α θ⁻¹ → (∀ x ∈ ball (0 : E d) 1, c x ≤ 0) →
      CAlphaBound (ball (0 : E d) 1) h α K →
      ∃ v : (E d) → ℝ, ContinuousOn v (closedBall (0 : E d) 1) ∧
        MongeAmpere.HasC2AlphaBound (ball (0 : E d) 1) v α (C * K) ∧
        (∀ x : E d, ‖x‖ = 1 → v x = 0) ∧
        ∀ x ∈ ball (0 : E d) 1, linOp a b v x + c x * v x = h x := by
  obtain ⟨C, hC0, hC⟩ := exists_hasC2AlphaBound_ball_global_c (d := d) hα₀ hα₁ hθ
  obtain ⟨C₁, -, h₁⟩ := exists_linear_dirichlet_ball (n := d) hα₀ hα₁ hθ
  obtain ⟨δ, hδ, hstep⟩ := solvable_near_c (d := d) hα₀ hα₁ hθ
  refine ⟨C, hC0, fun a b c h K hsym hell ha hb hc hc0 hh => ?_⟩
  have key : ∀ m : ℕ, ∀ s ∈ Icc (0 : ℝ) 1, s ≤ m * δ → SolvableC a b c α s := by
    intro m
    induction m with
    | zero =>
      intro s hs hsm h' K' hh'
      have hs0 : s = 0 := le_antisymm (by simpa using hsm) hs.1
      obtain ⟨v, hvc, hv, hv0, hvL⟩ := h₁ a b h' K' hsym hell ha hb hh'
      refine ⟨v, hvc, ⟨_, hv⟩, hv0, fun x hx => ?_⟩
      rw [hvL x hx, hs0]
      ring
    | succ m ih =>
      intro s hs hsm
      by_cases hle : s ≤ m * δ
      · exact ih s hs hle
      replace hle := not_le.1 hle
      have hs₀ : (m : ℝ) * δ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, hle.le.trans hs.2⟩
      refine hstep a b c hsym hell ha hb hc hc0 (m * δ) s hs₀ hs ?_ (ih _ hs₀ le_rfl)
      rw [abs_of_nonneg (by linarith)]
      push_cast at hsm
      linarith
  obtain ⟨m, hm⟩ := exists_nat_ge (1 / δ)
  have h1 : (1 : ℝ) ≤ m * δ := by
    rw [div_le_iff₀ hδ] at hm; linarith
  obtain ⟨v, hvc, hA, hv0, hvL⟩ := key m 1 ⟨zero_le_one, le_rfl⟩ h1 h K hh
  have hvL' : ∀ x ∈ ball (0 : E d) 1, linOp a b v x + c x * v x = h x := fun x hx => by
    rw [← hvL x hx]; ring
  exact ⟨v, hvc, hC a b c v h K hsym hell ha hb hc hc0 hA hvc hv0 hvL' hh, hv0, hvL'⟩

/-- **Dirichlet problem on the unit ball with `c ≤ 0` and boundary data**
`φ ∈ C^{2,α}(B) ∩ C(B̄)` (subtract `φ`). -/
theorem exists_dirichlet_ball_c_bdry [NeZero d] {α θ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d)
      (c h φ : (E d) → ℝ) (K : ℝ),
      (∀ x ∈ closedBall (0 : E d) 1, (a x).IsSymm) →
      (∀ x ∈ closedBall (0 : E d) 1, ∀ ξ : E d, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (closedBall (0 : E d) 1) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (closedBall (0 : E d) 1) (fun x => b x i) α θ⁻¹) →
      CAlphaBound (ball (0 : E d) 1) c α θ⁻¹ → (∀ x ∈ ball (0 : E d) 1, c x ≤ 0) →
      CAlphaBound (ball (0 : E d) 1) h α K →
      ContinuousOn φ (closedBall (0 : E d) 1) →
      MongeAmpere.HasC2AlphaBound (ball (0 : E d) 1) φ α K →
      ∃ v : (E d) → ℝ, ContinuousOn v (closedBall (0 : E d) 1) ∧
        MongeAmpere.HasC2AlphaBound (ball (0 : E d) 1) v α (C * K) ∧
        (∀ x : E d, ‖x‖ = 1 → v x = φ x) ∧
        ∀ x ∈ ball (0 : E d) 1, linOp a b v x + c x * v x = h x := by
  obtain ⟨C, hC0, hC⟩ := exists_dirichlet_ball_c (d := d) hα₀ hα₁ hθ
  set Mθ := (2 * d * d + 3 * d) * θ⁻¹ + 6 * θ⁻¹ with hMθ
  have hMθ0 : 0 ≤ Mθ := by positivity
  refine ⟨C * (1 + Mθ) + 1, by positivity,
    fun a b c h φ K hsym hell ha hb hc hc0 hh hφc hφ => ?_⟩
  have hBc : ball (0 : E d) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  have hLφ := cAlphaBound_linOp hα₀ hα₁.le (inv_nonneg.2 hθ.le)
    (fun i j => (ha i j).mono_set hBc) (fun i => (hb i).mono_set hBc) hφ
  have hcφ := hc.mul (cAlphaBound_of_hasC2AlphaBound_ball hα₀ hα₁.le hφ)
  obtain ⟨u, huc, hu, hu0, huL⟩ := hC a b c (fun x => h x - (linOp a b φ x + c x * φ x))
    (K + Mθ * K) hsym hell ha hb hc hc0 ((hh.sub (hLφ.add hcφ)).mono (le_of_eq (by
      rw [hMθ]; ring)))
  refine ⟨fun x => u x + φ x, huc.add hφc, hasC2AlphaBound_mono_const (hasC2AlphaBound_add hu hφ)
    (le_of_eq (by ring)), fun x hx => by simp only [hu0 x hx, zero_add], fun x hx => ?_⟩
  rw [linOp_add a b (hu.2.1.contDiffAt (isOpen_ball.mem_nhds hx))
    (hφ.2.1.contDiffAt (isOpen_ball.mem_nhds hx))]
  have := huL x hx
  linear_combination this

/-- **Uniqueness on the unit ball** for `linOp a b u + c u = h`, `c ≤ 0`. -/
theorem eqOn_dirichlet_ball_c [NeZero d] {θ B : ℝ} (hθ : 0 < θ)
    {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d} {c u v h : (E d) → ℝ}
    (hell : ∀ x ∈ ball (0 : E d) 1, ∀ ξ : E d, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hb : ∀ x ∈ ball (0 : E d) 1, ∀ i, |b x i| ≤ B) (hc0 : ∀ x ∈ ball (0 : E d) 1, c x ≤ 0)
    (huc : ContinuousOn u (closedBall (0 : E d) 1)) (hu : ContDiffOn ℝ 2 u (ball (0 : E d) 1))
    (hvc : ContinuousOn v (closedBall (0 : E d) 1)) (hv : ContDiffOn ℝ 2 v (ball (0 : E d) 1))
    (hLu : ∀ x ∈ ball (0 : E d) 1, linOp a b u x + c x * u x = h x)
    (hLv : ∀ x ∈ ball (0 : E d) 1, linOp a b v x + c x * v x = h x)
    (hbd : ∀ x : E d, ‖x‖ = 1 → u x = v x) : EqOn u v (closedBall (0 : E d) 1) := by
  have hcl : closure (ball (0 : E d) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  rw [← hcl] at huc hvc ⊢
  refine eqOn_of_ellOp_eq isOpen_ball isBounded_ball hθ hell hb hc0 huc hu hvc hv
    (fun x hx => by rw [ellOp_eq_linOp, ellOp_eq_linOp, hLu x hx, hLv x hx])
    (fun x hx => hbd x ?_)
  rwa [frontier_ball (0 : E d) one_ne_zero, mem_sphere_zero_iff_norm] at hx

end MongeAmpere.LinearDirichlet

end
