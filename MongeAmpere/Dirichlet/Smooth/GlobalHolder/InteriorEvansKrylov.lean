/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.Directions
public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.Convex.Function
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.ConcaveLinearization
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.OscillationDecay
import MongeAmpere.Elliptic.EvansKrylov.InteriorEstimate
import MongeAmpere.Elliptic.EvansKrylov.GaussianBarrier
import MongeAmpere.Elliptic.EvansKrylov.InteriorC11
import MongeAmpere.Elliptic.EvansKrylov.MeasureEstimate
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Interior Evans–Krylov estimate with a right-hand side

Step E1c of the global `C^{2,α}` estimate along the continuity path.

`holder_hessian_of_concave_rhs`: for a concave uniformly elliptic `F` and a classical solution
`v ∈ C⁴(B_r(z))` of `F (D²v) = h(x)` with `|h(x) - h(y)| ≤ H₁ |x - y|`, `D²h ≥ -H₂` and
`osc_{B_r(z)} D²v ≤ Θ`:
`‖D²v(x) - D²v(y)‖ ≤ C (Θ + r H₁ + r² H₂) (|x - y| / r)^α` on `B_{r/2}(z)`.

Proof: as `holder_hessian_of_concave`, with the linearization `exists_coeff_linearized_rhs`, the
functions `w̃ₖ = ⟪D²v eₖ, eₖ⟫ + (κ H₂) |· - x|²` (exact subsolutions thanks to the quadratic
correction) and the oscillation decay with error `osc_decay_of_error`,
`η(ρ) = 10 H₁ ρ + N Lam' κ H₂ ρ²`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin n)

/-- `n lam ≤ tr a` for an elliptic coefficient `a`. -/
theorem le_traceComp_id {lam Lam : ℝ} {a : Eu →L[ℝ] Eu} (ha : EllipticCoeff lam Lam a) :
    n * lam ≤ traceComp a (ContinuousLinearMap.id ℝ Eu) := by
  rw [traceComp_eq_sum_inner a _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  calc (n : ℝ) * lam = ∑ _k : Fin n, lam := by simp
    _ ≤ ∑ k, ⟪EuclideanSpace.basisFun (Fin n) ℝ k,
        a ((ContinuousLinearMap.id ℝ _) (EuclideanSpace.basisFun (Fin n) ℝ k))⟫ :=
      Finset.sum_le_sum fun k _ => by
        have h := (ha (EuclideanSpace.basisFun (Fin n) ℝ k)).1
        rw [(EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 k, one_pow, mul_one] at h
        rw [ContinuousLinearMap.id_apply, real_inner_comm]
        exact h

theorem radius_succ_le {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    r / 4 * (1 / 9 : ℝ) ^ (j + 1) ≤ r * (1 / 9) ^ j := by
  have h : (0 : ℝ) ≤ (1 / 9) ^ j := by positivity
  rw [pow_succ]
  nlinarith

theorem radius_succ_sq_le {r : ℝ} (j : ℕ) :
    (r / 4 * (1 / 9 : ℝ) ^ (j + 1)) ^ 2 ≤ r ^ 2 * (1 / 9) ^ j := by
  have h0 : (0 : ℝ) ≤ (1 / 9) ^ j := by positivity
  have h1 : (1 / 9 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : ((1 / 9 : ℝ) ^ j) ^ 2 ≤ (1 / 9) ^ j := by nlinarith
  have h3 : (r / 4 * (1 / 9 : ℝ) ^ (j + 1)) ^ 2 = r ^ 2 * ((1 / 9) ^ j) ^ 2 / 1296 := by
    rw [pow_succ]; ring
  rw [h3]
  have h4 : 0 ≤ r ^ 2 := sq_nonneg r
  have h5 : r ^ 2 * ((1 / 9 : ℝ) ^ j) ^ 2 ≤ r ^ 2 * (1 / 9) ^ j := mul_le_mul_of_nonneg_left h2 h4
  have h6 : 0 ≤ r ^ 2 * ((1 / 9 : ℝ) ^ j) ^ 2 := by positivity
  linarith

theorem radius_sq_le {r : ℝ} (j : ℕ) :
    (r / 4 * (1 / 9 : ℝ) ^ j) ^ 2 ≤ r ^ 2 * (1 / 9) ^ j := by
  have h0 : (0 : ℝ) ≤ (1 / 9) ^ j := by positivity
  have h1 : (1 / 9 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : ((1 / 9 : ℝ) ^ j) ^ 2 ≤ (1 / 9) ^ j := by nlinarith
  have h3 : (r / 4 * (1 / 9 : ℝ) ^ j) ^ 2 = r ^ 2 * ((1 / 9) ^ j) ^ 2 / 16 := by ring
  rw [h3]
  have h4 : 0 ≤ r ^ 2 := sq_nonneg r
  have h5 : r ^ 2 * ((1 / 9 : ℝ) ^ j) ^ 2 ≤ r ^ 2 * (1 / 9) ^ j := mul_le_mul_of_nonneg_left h2 h4
  have h6 : 0 ≤ r ^ 2 * ((1 / 9 : ℝ) ^ j) ^ 2 := by positivity
  linarith

/-- Iteration of a one-step oscillation decay with geometrically decaying errors. -/
theorem dyadic_iteration {N : ℕ} {S : ℕ → Set Eu} {f : Fin N → Eu → ℝ}
    {θ θ' Cη G Q : ℝ} (hθ0 : 0 ≤ θ) (hθ'0 : 0 ≤ θ') (h9 : 1 / 9 ≤ θ')
    (hCη : 0 ≤ Cη) (hG : 0 ≤ G) (hCG : Cη * G ≤ (θ' - θ) * Q)
    (h0 : ∃ A a : Fin N → ℝ, (∀ k, ∀ p ∈ S 0, a k ≤ f k p ∧ f k p ≤ A k) ∧
      ∑ k, (A k - a k) ≤ Q)
    (hstep : ∀ (j : ℕ) (A a : Fin N → ℝ), (∀ k, ∀ p ∈ S j, a k ≤ f k p ∧ f k p ≤ A k) →
      ∃ B b : Fin N → ℝ, (∀ k, ∀ p ∈ S (j + 1), b k ≤ f k p ∧ f k p ≤ B k) ∧
        ∑ k, (B k - b k) ≤ θ * ∑ k, (A k - a k) + Cη * (G * (1 / 9) ^ j)) :
    ∀ j : ℕ, ∃ A a : Fin N → ℝ, (∀ k, ∀ p ∈ S j, a k ≤ f k p ∧ f k p ≤ A k) ∧
      ∑ k, (A k - a k) ≤ θ' ^ j * Q := by
  intro j
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    obtain ⟨A, a, hAa, hsum⟩ := ih
    obtain ⟨B, b, hBb, hsumB⟩ := hstep j A a hAa
    refine ⟨B, b, hBb, ?_⟩
    have h9j : (1 / 9 : ℝ) ^ j ≤ θ' ^ j := pow_le_pow_left₀ (by norm_num) h9 j
    have hθj : 0 ≤ θ' ^ j := pow_nonneg hθ'0 j
    have h1 := mul_le_mul_of_nonneg_left hsum hθ0
    have h2 : Cη * (G * (1 / 9) ^ j) ≤ Cη * G * θ' ^ j := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h9j (by positivity)
    have h3 := mul_le_mul_of_nonneg_right hCG hθj
    calc ∑ k, (B k - b k) ≤ θ * ∑ k, (A k - a k) + Cη * (G * (1 / 9) ^ j) := hsumB
      _ ≤ θ * (θ' ^ j * Q) + (θ' - θ) * Q * θ' ^ j := by linarith
      _ = θ' ^ (j + 1) * Q := by ring

/-- From dyadic decay to a Hölder bound: if `V ≤ K θ'^j` whenever `t ≤ r/4 · 9^{-j}`, and
`V ≤ B`, then `V ≤ (36 K + 4 B) (t / r)^α` (`θ' ≤ 9^{-α}`). -/
theorem le_of_dyadic {α θ' r K B t V : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ'0 : 0 ≤ θ')
    (hθα : θ' ≤ (1 / 9) ^ α) (hr : 0 < r) (hK : 0 ≤ K) (hB : 0 ≤ B) (ht : 0 < t)
    (hdy : ∀ j : ℕ, t ≤ r / 4 * (1 / 9) ^ j → V ≤ K * θ' ^ j) (hfar : V ≤ B) :
    V ≤ (36 * K + 4 * B) * (t / r) ^ α := by
  have htr0 : 0 ≤ t / r := by positivity
  have htα : 0 ≤ (t / r) ^ α := Real.rpow_nonneg htr0 _
  by_cases hsmall : t ≤ r / 4
  · have hex : ∃ j : ℕ, r / 4 * (1 / 9 : ℝ) ^ (j + 1) < t := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < 4 * t / r by positivity)
        (show (1 / 9 : ℝ) < 1 by norm_num)
      refine ⟨m, ?_⟩
      have h1 : (1 / 9 : ℝ) ^ (m + 1) ≤ (1 / 9) ^ m :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ m)
      have hm' : r * (1 / 9 : ℝ) ^ m < 4 * t := by
        rw [lt_div_iff₀ hr] at hm; linarith
      calc r / 4 * (1 / 9 : ℝ) ^ (m + 1) ≤ r / 4 * (1 / 9) ^ m :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ < t := by linarith
    classical
    set j := Nat.find hex with hj
    have hj1 : r / 4 * (1 / 9 : ℝ) ^ (j + 1) < t := Nat.find_spec hex
    have hj2 : t ≤ r / 4 * (1 / 9) ^ j := by
      rcases Nat.eq_zero_or_eq_succ_pred j with h0 | hjs
      · rw [h0, pow_zero, mul_one]; exact hsmall
      · have := Nat.find_min hex (show j.pred < j by omega)
        have hj' : j.pred + 1 = j := by omega
        rw [hj'] at this
        exact not_lt.1 this
    have hθj : θ' ^ j ≤ 36 * (t / r) ^ α := by
      have hj9 : (1 / 9 : ℝ) ^ j = 36 * (r / 4 * (1 / 9) ^ (j + 1)) / r := by
        rw [pow_succ]; field_simp; ring
      calc θ' ^ j ≤ ((1 / 9 : ℝ) ^ α) ^ j := pow_le_pow_left₀ hθ'0 hθα j
        _ = ((1 / 9 : ℝ) ^ j) ^ α := Real.rpow_pow_comm (by norm_num) α j
        _ ≤ (36 * (t / r)) ^ α := by
            refine Real.rpow_le_rpow (by positivity) ?_ hα0.le
            rw [hj9, mul_div_assoc]
            exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hj1.le hr.le)
              (by norm_num)
        _ = 36 ^ α * (t / r) ^ α := Real.mul_rpow (by norm_num) htr0
        _ ≤ 36 * (t / r) ^ α := by
            gcongr
            calc (36 : ℝ) ^ α ≤ 36 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
              _ = 36 := Real.rpow_one _
    have h1 := hdy j hj2
    have h2 : K * θ' ^ j ≤ K * (36 * (t / r) ^ α) := mul_le_mul_of_nonneg_left hθj hK
    have h3 : 0 ≤ 4 * B * (t / r) ^ α := by positivity
    have h4 : (36 * K + 4 * B) * (t / r) ^ α = K * (36 * (t / r) ^ α) + 4 * B * (t / r) ^ α := by
      ring
    linarith
  · push Not at hsmall
    have htα4 : 1 / 4 ≤ (t / r) ^ α := by
      have h14 : (1 / 4 : ℝ) ≤ t / r := by rw [le_div_iff₀ hr]; linarith
      calc (1 / 4 : ℝ) = (1 / 4) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (1 / 4) ^ α :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hα1.le
        _ ≤ (t / r) ^ α := Real.rpow_le_rpow (by norm_num) h14 hα0.le
    have h1 : B ≤ 4 * B * (t / r) ^ α := by nlinarith
    have h2 : 0 ≤ 36 * K * (t / r) ^ α := by positivity
    have h4 : (36 * K + 4 * B) * (t / r) ^ α = 36 * K * (t / r) ^ α + 4 * B * (t / r) ^ α := by
      ring
    linarith

/-- The corrected pure second derivative `⟪D²v e, e⟫ + (k₂ / 2) |· - x|²` is an exact
subsolution when `k₂ n lam ≥ H₂ |e|²`. -/
theorem pucciSub_corrected {lam Lam : ℝ} {F : (EuclideanSpace ℝ (Fin n) →L[ℝ]
    EuclideanSpace ℝ (Fin n)) → ℝ} (hlam : 0 ≤ lam) (hLam : 0 ≤ Lam)
    (hconc : ConcaveOn ℝ {A | IsSelfAdjoint A} F)
    (hell : ∀ A P : Eu →L[ℝ] Eu, IsSelfAdjoint A → P.IsPositive →
      lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖)
    {U : Set Eu} (hU : IsOpen U) {v h : Eu → ℝ} (hv : ContDiffOn ℝ 4 v U)
    (hh : ContDiffOn ℝ 2 h U) (hF : ∀ y ∈ U, F (hessian v y) = h y) {H₂ k₂ : ℝ} (e x : Eu)
    (hk0 : 0 ≤ k₂) (hk : H₂ * ‖e‖ ^ 2 ≤ k₂ * (n * lam))
    (hH₂b : ∀ p ∈ U, -(H₂ * ‖e‖ ^ 2) ≤ ⟪hessian h p e, e⟫) :
    ∀ p ∈ U, PucciSub lam Lam
      (hessian (fun y => ⟪hessian v y e, e⟫ + (k₂ / 2 * ‖y - x‖ ^ 2 + ⟪(0 : Eu), y⟫ + 0)) p) 0 := by
  intro p hp
  obtain ⟨a, ha, -, hsub⟩ := exists_coeff_linearized_rhs hlam hLam hconc hell hU hv hh hF hp
  refine ⟨a, ha, ?_⟩
  have hwc : ContDiffOn ℝ 2 (fun y => ⟪hessian v y e, e⟫) U := contDiffOn_inner_hessian hU hv e
  have hadd := hessian_add (hwc.contDiffAt (hU.mem_nhds hp))
    (contDiff_quadratic (n := n) (m := 2) k₂ 0 0 x).contDiffAt (x := p)
  rw [hadd, traceComp_add_right, hessian_quadratic, traceComp_smul_right]
  have h1 := hsub e
  have h2 := hH₂b p hp
  have h6 : k₂ * (n * lam) ≤ k₂ * traceComp a (ContinuousLinearMap.id ℝ Eu) :=
    mul_le_mul_of_nonneg_left (le_traceComp_id ha) hk0
  linarith

/-- **E1c** (interior Evans–Krylov estimate with a right-hand side, oscillation form). -/
theorem holder_hessian_of_concave_rhs [NeZero n] {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ C ∧
      ∀ (F : (Eu →L[ℝ] Eu) → ℝ) (v h : Eu → ℝ) (z : Eu) (r Θ H₁ H₂ : ℝ),
        ConcaveOn ℝ {A | IsSelfAdjoint A} F →
        (∀ A P : Eu →L[ℝ] Eu, IsSelfAdjoint A → P.IsPositive →
          lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖) →
        0 < r → 0 ≤ H₁ → 0 ≤ H₂ →
        ContDiffOn ℝ 4 v (ball z r) → ContDiffOn ℝ 2 h (ball z r) →
        (∀ x ∈ ball z r, F (hessian v x) = h x) →
        (∀ x ∈ ball z r, ∀ y ∈ ball z r, |h x - h y| ≤ H₁ * dist x y) →
        (∀ x ∈ ball z r, ∀ e : Eu, -(H₂ * ‖e‖ ^ 2) ≤ ⟪hessian h x e, e⟫) →
        (∀ x ∈ ball z r, ∀ y ∈ ball z r, ‖hessian v x - hessian v y‖ ≤ Θ) →
        ∀ x ∈ ball z (r / 2), ∀ y ∈ ball z (r / 2),
          ‖hessian v x - hessian v y‖ ≤
            C * (Θ + r * H₁ + r ^ 2 * H₂) * (dist x y / r) ^ α := by
  obtain ⟨N, e, lam', Lam', Cd, hlam', hCd, hdec, hnorm⟩ := exists_directions (n := n) hlam hLam
  obtain ⟨θ, Cη, hθ0, hθ1, hCη, hosc⟩ :=
    osc_decay_of_error (n := n) (Lam := Lam) hlam N (Lam' := Lam') hlam'
  set θ'' : ℝ := (1 + θ) / 2 with hθ''
  have hθ''1 : θ'' < 1 := by rw [hθ'']; linarith
  obtain ⟨α, hα0, hα1, hθα⟩ := exists_holder_exponent hθ''1
  set θ' : ℝ := max θ'' (1 / 2) with hθ'
  have hθ'0 : 0 ≤ θ' := le_trans (by norm_num) (le_max_right _ _)
  have hθθ' : (1 - θ) / 2 ≤ θ' - θ := by
    have := le_max_left θ'' (1 / 2); rw [hθ''] at this; linarith
  have h9θ' : (1 / 9 : ℝ) ≤ θ' := le_trans (by norm_num) (le_max_right θ'' (1 / 2))
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  set E2 : ℝ := ∑ k, ‖e k‖ ^ 2 with hE2
  have hE20 : 0 ≤ E2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  have hek : ∀ k, ‖e k‖ ^ 2 ≤ E2 := fun k =>
    Finset.single_le_sum (f := fun k => ‖e k‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  set κ : ℝ := E2 / (2 * n * lam) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set c₁ : ℝ := 2 * Cη / (1 - θ) with hc₁
  have hc₁0 : 0 ≤ c₁ := div_nonneg (by positivity) (by linarith)
  set P : ℝ := 2 * E2 + N * κ + κ + c₁ * (10 + N * |Lam'| * κ) with hP
  have hP0 : 0 ≤ P := by positivity
  set C : ℝ := 36 * (Cd * (N * P)) + 4 with hC
  refine ⟨α, C, hα0, hα1, by positivity, ?_⟩
  intro F v h z r Θ H₁ H₂ hconc hell hr hH₁ hH₂ hv hh hF hH₁b hH₂b hΘ x hx y hy
  have hΘ0 : 0 ≤ Θ := by
    have := hΘ z (mem_ball_self hr) z (mem_ball_self hr); rwa [sub_self, norm_zero] at this
  have hLam0 : 0 ≤ Lam := hlam.le.trans hLam
  have hU : IsOpen (ball z r) := isOpen_ball
  have hv2 : ContDiffOn ℝ 2 v (ball z r) := hv.of_le (by norm_num)
  have hsad : ∀ p ∈ ball z r, ∀ p' ∈ ball z r,
      IsSelfAdjoint (hessian v p - hessian v p') := fun p hp p' hp' =>
    IsSelfAdjoint.sub (R := Eu →L[ℝ] Eu) (isSelfAdjoint_hessian (hv2.contDiffAt (hU.mem_nhds hp)))
      (isSelfAdjoint_hessian (hv2.contDiffAt (hU.mem_nhds hp')))
  -- the corrected second derivatives
  have hk₂0 : 0 ≤ 2 * (κ * H₂) := by positivity
  have hqv : ∀ p : Eu, 2 * (κ * H₂) / 2 * ‖p - x‖ ^ 2 + ⟪(0 : Eu), p⟫ + 0 =
      κ * H₂ * ‖p - x‖ ^ 2 := fun p => by rw [inner_zero_left, add_zero, add_zero]; ring
  let wt : Fin N → Eu → ℝ := fun k p => ⟪hessian v p (e k), e k⟫ +
    (2 * (κ * H₂) / 2 * ‖p - x‖ ^ 2 + ⟪(0 : Eu), p⟫ + 0)
  have hwt : ∀ k p, wt k p = ⟪hessian v p (e k), e k⟫ + κ * H₂ * ‖p - x‖ ^ 2 := fun k p => by
    simp only [wt, hqv]
  have hwtc : ∀ k, ContDiffOn ℝ 2 (wt k) (ball z r) := fun k =>
    ContDiffOn.add (contDiffOn_inner_hessian hU hv (e k))
      (contDiff_quadratic (2 * (κ * H₂)) 0 0 x).contDiffOn
  have hwtsub : ∀ k, ∀ p ∈ ball z r, PucciSub lam Lam (hessian (wt k) p) 0 := fun k =>
    pucciSub_corrected hlam.le hLam0 hconc hell hU hv hh hF (e k) x hk₂0 (by
      have h4 : 2 * (κ * H₂) * (n * lam) = H₂ * E2 := by rw [hκ]; field_simp
      rw [h4]; exact mul_le_mul_of_nonneg_left (hek k) hH₂) fun p hp => hH₂b p hp (e k)
  -- radii
  let R : ℕ → ℝ := fun j => r / 4 * (1 / 9) ^ j
  have hRpos : ∀ j, 0 < R j := fun j => by positivity
  have hRs : ∀ j, R j = 9 * R (j + 1) := fun j => by simp only [R, pow_succ]; ring
  have hRle : ∀ j, R j ≤ r / 4 := fun j =>
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hball : ∀ j, closedBall x (R j) ⊆ ball z r := by
    intro j p hp
    rw [mem_closedBall] at hp
    rw [mem_ball] at hx ⊢
    calc dist p z ≤ dist p x + dist x z := dist_triangle _ _ _
      _ < r := by linarith [hRle j]
  -- structure inequality with error at radius `R (j + 1)`
  set G : ℝ := 10 * r * H₁ + N * |Lam'| * κ * H₂ * r ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  have hstruct : ∀ j, ∀ p ∈ ball x (R (j + 1)), ∃ β : Fin N → ℝ,
      (∀ k, lam' ≤ β k ∧ β k ≤ Lam') ∧ ∀ p' ∈ closedBall x (9 * R (j + 1)),
        -(G * (1 / 9) ^ j) ≤ ∑ k, β k * (wt k p' - wt k p) := by
    intro j p hp
    have hpU : p ∈ ball z r := hball (j + 1) (ball_subset_closedBall hp)
    obtain ⟨a, ha, hpart, -⟩ :=
      exists_coeff_linearized_rhs hlam.le hLam0 hconc hell hU hv hh hF hpU
    obtain ⟨β, hβ, htr⟩ := hdec a ha
    refine ⟨β, hβ, fun p' hp' => ?_⟩
    rw [← hRs j] at hp'
    have hp'U : p' ∈ ball z r := hball j hp'
    have h1 := hpart p' hp'U
    rw [htr _ (hsad p' hp'U p hpU)] at h1
    have hsplit : ∑ k, β k * (wt k p' - wt k p) =
        ∑ k, β k * ⟪(hessian v p' - hessian v p) (e k), e k⟫ +
          (∑ k, β k) * (κ * H₂ * ‖p' - x‖ ^ 2 - κ * H₂ * ‖p - x‖ ^ 2) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hwt, hwt, sub_apply, inner_sub_left]
      ring
    rw [hsplit]
    have hβ0 : 0 ≤ ∑ k, β k := Finset.sum_nonneg fun k _ => hlam'.le.trans (hβ k).1
    have hβN : ∑ k, β k ≤ N * |Lam'| := by
      calc ∑ k, β k ≤ ∑ _k : Fin N, |Lam'| :=
            Finset.sum_le_sum fun k _ => (hβ k).2.trans (le_abs_self _)
        _ = N * |Lam'| := by simp
    have hRj : R (j + 1) ≤ r * (1 / 9) ^ j := radius_succ_le hr.le j
    have hRj2 : R (j + 1) ^ 2 ≤ r ^ 2 * (1 / 9) ^ j := radius_succ_sq_le j
    have hdist : dist p' p ≤ 10 * R (j + 1) := by
      rw [mem_closedBall, hRs j] at hp'
      rw [mem_ball] at hp
      calc dist p' p ≤ dist p' x + dist x p := dist_triangle _ _ _
        _ ≤ 9 * R (j + 1) + R (j + 1) := by rw [dist_comm x p]; linarith
        _ = 10 * R (j + 1) := by ring
    have hhd := hH₁b p' hp'U p hpU
    have hh1 : -(H₁ * (10 * (r * (1 / 9) ^ j))) ≤ h p' - h p := by
      have : H₁ * dist p' p ≤ H₁ * (10 * (r * (1 / 9) ^ j)) :=
        mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) hH₁
      linarith [neg_abs_le (h p' - h p)]
    have hq1 : -(κ * H₂ * (r ^ 2 * (1 / 9) ^ j)) ≤
        κ * H₂ * ‖p' - x‖ ^ 2 - κ * H₂ * ‖p - x‖ ^ 2 := by
      have hpx : ‖p - x‖ ^ 2 ≤ R (j + 1) ^ 2 := by
        rw [mem_ball, dist_eq_norm] at hp
        exact pow_le_pow_left₀ (norm_nonneg _) hp.le 2
      have : κ * H₂ * ‖p - x‖ ^ 2 ≤ κ * H₂ * (r ^ 2 * (1 / 9) ^ j) :=
        mul_le_mul_of_nonneg_left (hpx.trans hRj2) (by positivity)
      have : 0 ≤ κ * H₂ * ‖p' - x‖ ^ 2 := by positivity
      linarith
    have hX : 0 ≤ κ * H₂ * (r ^ 2 * (1 / 9) ^ j) := by positivity
    have hq2 := mul_le_mul_of_nonneg_left hq1 hβ0
    have hq3 : (∑ k, β k) * (κ * H₂ * (r ^ 2 * (1 / 9) ^ j)) ≤
        N * |Lam'| * (κ * H₂ * (r ^ 2 * (1 / 9) ^ j)) := mul_le_mul_of_nonneg_right hβN hX
    have hGj : G * (1 / 9) ^ j = H₁ * (10 * (r * (1 / 9) ^ j)) +
        N * |Lam'| * (κ * H₂ * (r ^ 2 * (1 / 9) ^ j)) := by rw [hG]; ring
    rw [hGj]
    linarith
  -- iteration
  set Q : ℝ := 2 * E2 * Θ + N * κ * H₂ * r ^ 2 + c₁ * G with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hx0 : x ∈ ball z r := hball 0 (mem_closedBall_self (hRpos 0).le)
  have hinit : ∃ A a : Fin N → ℝ, (∀ k, ∀ p ∈ closedBall x (R 0), a k ≤ wt k p ∧ wt k p ≤ A k) ∧
      ∑ k, (A k - a k) ≤ Q := by
    refine ⟨fun k => ⟪hessian v x (e k), e k⟫ + Θ * ‖e k‖ ^ 2 + κ * H₂ * r ^ 2,
      fun k => ⟪hessian v x (e k), e k⟫ - Θ * ‖e k‖ ^ 2, fun k p hp => ?_, ?_⟩
    · have hpU := hball 0 hp
      have h1 : |⟪(hessian v p - hessian v x) (e k), e k⟫| ≤ Θ * ‖e k‖ ^ 2 := by
        calc |⟪(hessian v p - hessian v x) (e k), e k⟫|
            ≤ ‖(hessian v p - hessian v x) (e k)‖ * ‖e k‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖hessian v p - hessian v x‖ * ‖e k‖ * ‖e k‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ Θ * ‖e k‖ * ‖e k‖ := by gcongr; exact hΘ p hpU x hx0
          _ = Θ * ‖e k‖ ^ 2 := by ring
      rw [sub_apply, inner_sub_left] at h1
      have hq0 : 0 ≤ κ * H₂ * ‖p - x‖ ^ 2 := by positivity
      have hqr : κ * H₂ * ‖p - x‖ ^ 2 ≤ κ * H₂ * r ^ 2 := by
        have : ‖p - x‖ ^ 2 ≤ r ^ 2 := by
          rw [mem_closedBall, dist_eq_norm] at hp
          exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [hRle 0]) 2
        exact mul_le_mul_of_nonneg_left this (by positivity)
      rw [hwt]
      constructor <;> linarith [(abs_le.1 h1).1, (abs_le.1 h1).2]
    · have hsumeq : ∑ k, (⟪hessian v x (e k), e k⟫ + Θ * ‖e k‖ ^ 2 + κ * H₂ * r ^ 2 -
          (⟪hessian v x (e k), e k⟫ - Θ * ‖e k‖ ^ 2)) =
          ∑ k, (2 * Θ * ‖e k‖ ^ 2 + κ * H₂ * r ^ 2) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [hsumeq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hQ]
      have : 0 ≤ c₁ * G := by positivity
      have h2 : 2 * Θ * E2 = 2 * E2 * Θ := by ring
      have h3 : (N : ℝ) * (κ * H₂ * r ^ 2) = N * κ * H₂ * r ^ 2 := by ring
      rw [← hE2]
      linarith
  have hCG : Cη * G ≤ (θ' - θ) * Q := by
    have h1 : Cη * G = (1 - θ) / 2 * (c₁ * G) := by
      rw [hc₁]; field_simp
    have h2 : c₁ * G ≤ Q := by
      rw [hQ]; have : 0 ≤ 2 * E2 * Θ + N * κ * H₂ * r ^ 2 := by positivity
      linarith
    rw [h1]
    calc (1 - θ) / 2 * (c₁ * G) ≤ (1 - θ) / 2 * Q :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ ≤ (θ' - θ) * Q := mul_le_mul_of_nonneg_right hθθ' hQ0
  have hiter := dyadic_iteration (S := fun j => closedBall x (R j)) (f := wt) hθ0 hθ'0 h9θ'
    hCη hG0 hCG hinit
    (fun j A a hAa => hosc x (R (j + 1)) (G * (1 / 9) ^ j) (hRpos _) (by positivity) (ball z r)
      hU (by rw [← hRs j]; exact hball j) wt hwtc hwtsub (hstruct j) A a
      (by rw [← hRs j]; exact hAa))
  have hdiff : ∀ j : ℕ, ∀ p ∈ closedBall x (R j),
      ‖hessian v p - hessian v x‖ ≤ Cd * N * (Q + κ * H₂ * r ^ 2) * θ' ^ j := by
    intro j p hp
    obtain ⟨A, a, hAa, hsum⟩ := hiter j
    have hx1 : x ∈ closedBall x (R j) := mem_closedBall_self (hRpos j).le
    refine (hnorm _ (hsad p (hball j hp) x (hball j hx1))).trans ?_
    have hθj : 0 ≤ θ' ^ j := pow_nonneg hθ'0 j
    have hqp : κ * H₂ * ‖p - x‖ ^ 2 ≤ κ * H₂ * r ^ 2 * θ' ^ j := by
      have h1 : ‖p - x‖ ^ 2 ≤ R j ^ 2 := by
        rw [mem_closedBall, dist_eq_norm] at hp
        exact pow_le_pow_left₀ (norm_nonneg _) hp 2
      have h2 : R j ^ 2 ≤ r ^ 2 * θ' ^ j :=
        (radius_sq_le j).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by norm_num) h9θ' j) (sq_nonneg r))
      calc κ * H₂ * ‖p - x‖ ^ 2 ≤ κ * H₂ * (r ^ 2 * θ' ^ j) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = κ * H₂ * r ^ 2 * θ' ^ j := by ring
    have hq0 : 0 ≤ κ * H₂ * ‖p - x‖ ^ 2 := by positivity
    have hsum' : ∑ k, |⟪(hessian v p - hessian v x) (e k), e k⟫| ≤
        ∑ _k : Fin N, (θ' ^ j * Q + κ * H₂ * r ^ 2 * θ' ^ j) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have heq : ⟪(hessian v p - hessian v x) (e k), e k⟫ =
          (wt k p - wt k x) - κ * H₂ * ‖p - x‖ ^ 2 := by
        rw [hwt, hwt, sub_apply, inner_sub_left, sub_self, norm_zero]
        ring
      rw [heq]
      have h1 := hAa k p hp
      have h2 := hAa k x hx1
      have h3 : A k - a k ≤ ∑ k, (A k - a k) :=
        Finset.single_le_sum (f := fun k => A k - a k)
          (fun j _ => by have := hAa j x hx1; linarith [this.1, this.2]) (Finset.mem_univ k)
      rw [abs_le]
      constructor <;> linarith
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum'
    calc Cd * ∑ k, |⟪(hessian v p - hessian v x) (e k), e k⟫|
        ≤ Cd * (N * (θ' ^ j * Q + κ * H₂ * r ^ 2 * θ' ^ j)) :=
          mul_le_mul_of_nonneg_left hsum' hCd
      _ = Cd * N * (Q + κ * H₂ * r ^ 2) * θ' ^ j := by ring
  -- constants
  set D : ℝ := Θ + r * H₁ + r ^ 2 * H₂ with hD
  have hrH₁ : 0 ≤ r * H₁ := by positivity
  have hrH₂ : 0 ≤ r ^ 2 * H₂ := by positivity
  have hΘD : Θ ≤ D := by linarith
  have h1D : r * H₁ ≤ D := by linarith
  have h2D : r ^ 2 * H₂ ≤ D := by linarith
  have hQP : Q + κ * H₂ * r ^ 2 ≤ P * D := by
    have e1 : Q + κ * H₂ * r ^ 2 = 2 * E2 * Θ + (N * κ + κ) * (r ^ 2 * H₂) +
        c₁ * 10 * (r * H₁) + c₁ * N * |Lam'| * κ * (r ^ 2 * H₂) := by
      rw [hQ, hG]; ring
    have e2 : P * D = 2 * E2 * D + (N * κ + κ) * D + c₁ * 10 * D +
        c₁ * N * |Lam'| * κ * D := by
      rw [hP]; ring
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left hΘD (by positivity : (0 : ℝ) ≤ 2 * E2)
    have := mul_le_mul_of_nonneg_left h2D (by positivity : (0 : ℝ) ≤ N * κ + κ)
    have := mul_le_mul_of_nonneg_left h1D (by positivity : (0 : ℝ) ≤ c₁ * 10)
    have := mul_le_mul_of_nonneg_left h2D (by positivity : (0 : ℝ) ≤ c₁ * N * |Lam'| * κ)
    linarith
  have hD0 : 0 ≤ D := hΘ0.trans hΘD
  -- the final estimate
  by_cases hxy : x = y
  · subst hxy
    simp only [sub_self, norm_zero, dist_self, zero_div, Real.zero_rpow hα0.ne', mul_zero,
      le_refl]
  have ht0 : 0 < dist x y := dist_pos.2 hxy
  have hxr : x ∈ ball z r := ball_subset_ball (by linarith) hx
  have hyr : y ∈ ball z r := ball_subset_ball (by linarith) hy
  have hK : 0 ≤ Cd * N * (Q + κ * H₂ * r ^ 2) := by positivity
  have hmain := le_of_dyadic (V := ‖hessian v x - hessian v y‖) hα0 hα1 hθ'0 hθα hr hK hD0 ht0
    (fun j hj => by
      rw [norm_sub_rev]
      exact hdiff j y (by rw [mem_closedBall, dist_comm]; exact hj))
    ((hΘ x hxr y hyr).trans hΘD)
  refine hmain.trans ?_
  have htα : 0 ≤ (dist x y / r) ^ α := Real.rpow_nonneg (by positivity) _
  refine mul_le_mul_of_nonneg_right ?_ htα
  have h1 : 36 * (Cd * N * (Q + κ * H₂ * r ^ 2)) ≤ 36 * (Cd * (N * P)) * D := by
    have := mul_le_mul_of_nonneg_left hQP (by positivity : (0 : ℝ) ≤ 36 * (Cd * N))
    linarith
  rw [hC]
  linarith

end MongeAmpere

end
