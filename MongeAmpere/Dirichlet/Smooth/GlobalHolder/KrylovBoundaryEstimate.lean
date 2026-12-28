/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.GlobalHolder.KrylovOscillationDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Krylov boundary lemma

Step B1 of the global `C^{2,α}` estimate along the continuity path.

`exists_boundary_taylor`: for a smooth uniformly convex domain `U` and ellipticity constants
`0 < lam ≤ Lam` there are `α ∈ (0, 1)` and `C` such that every `φ ∈ C²` near `closure U` with
`φ = 0` on `∂U`, `|tr (a D²φ)| ≤ C₀` in `U` (`a` elliptic) and `|∇φ| ≤ C₀` on `closure U` satisfies
`|φ(x) - ⟪∇φ(x̄), x - x̄⟫| ≤ C C₀ |x - x̄|^{1+α}` for `x̄ ∈ ∂U`, `x ∈ closure U`.

Proof: iterate `krylov_decay_step` on the radii `r₀ τᵏ` (`nested_intervals`), starting from
`|φ| ≤ (2 C₀ / g) (-ρ)` (`KrylovGeom.exists_frontier_near`); the limit `q` of the nested intervals
for `φ / (-ρ)` gives `|φ - q (-ρ)| ≤ C C₀ |x - x̄|^α (-ρ)` (`le_of_levels`), and the Taylor
expansion of `ρ` gives the affine expansion with slope `P = -q ∇ρ(x̄)`. Finally `P = ∇φ(x̄)` by
uniqueness of derivatives within the convex body `closure U` (`fderiv_eq_of_taylor`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `τ^α = β` for `0 < τ < β < 1` with `α ∈ (0, 1)`. -/
theorem exists_rpow_eq_of_lt {τ β : ℝ} (hτ0 : 0 < τ) (hτβ : τ < β) (hβ1 : β < 1) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ τ ^ α = β := by
  have hβ0 : 0 < β := hτ0.trans hτβ
  have hlτ : Real.log τ < 0 := Real.log_neg hτ0 (hτβ.trans hβ1)
  have hlβ : Real.log β < 0 := Real.log_neg hβ0 hβ1
  have hlt : Real.log τ < Real.log β := Real.log_lt_log hτ0 hτβ
  refine ⟨Real.log β / Real.log τ, div_pos_of_neg_of_neg hlβ hlτ,
    (div_lt_one_of_neg hlτ).2 hlt, ?_⟩
  have : Real.log τ * (Real.log β / Real.log τ) = Real.log β := by
    rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hlτ.ne
  rw [Real.rpow_def_of_pos hτ0, this, Real.exp_log hβ0]

/-- From bounds on the dyadic-type levels `t < R τᵏ` to a power bound. -/
theorem le_of_levels {τ α A R t V : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hα : 0 < α) (hA : 0 ≤ A)
    (hR : 0 < R) (ht : 0 < t) (htR : t < R)
    (hlev : ∀ k : ℕ, t < R * τ ^ k → V ≤ A * (τ ^ α) ^ k) :
    V ≤ A / τ ^ α * (t / R) ^ α := by
  have hex : ∃ k : ℕ, R * τ ^ (k + 1) ≤ t := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos ht hR) hτ1
    refine ⟨m, ?_⟩
    have h1 : τ ^ (m + 1) ≤ τ ^ m := pow_le_pow_of_le_one hτ0.le hτ1.le (Nat.le_succ m)
    have h2 : R * τ ^ m < t := by rw [lt_div_iff₀ hR] at hm; linarith
    have h3 : R * τ ^ (m + 1) ≤ R * τ ^ m := mul_le_mul_of_nonneg_left h1 hR.le
    linarith
  classical
  have hk1 : R * τ ^ (Nat.find hex + 1) ≤ t := Nat.find_spec hex
  have hk2 : t < R * τ ^ (Nat.find hex) := by
    by_contra hcon
    push Not at hcon
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, mul_one] at hcon; linarith
    · have hlt : Nat.find hex - 1 < Nat.find hex := by omega
      refine Nat.find_min hex hlt ?_
      have : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [this]; exact hcon
  set k := Nat.find hex with hk
  have hV := hlev k hk2
  have hτα : 0 < τ ^ α := Real.rpow_pos_of_pos hτ0 α
  have h1 : (τ ^ α) ^ k * τ ^ α ≤ (t / R) ^ α := by
    rw [← pow_succ, Real.rpow_pow_comm hτ0.le]
    exact Real.rpow_le_rpow (by positivity) (by rw [le_div_iff₀ hR]; linarith) hα.le
  calc V ≤ A * (τ ^ α) ^ k := hV
    _ = A / τ ^ α * ((τ ^ α) ^ k * τ ^ α) := by field_simp
    _ ≤ A / τ ^ α * (t / R) ^ α := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **Nested intervals.** Iterating a one-step decay with geometric errors gives a common point `q`
of nested intervals of length `≤ A βᵏ`. -/
theorem nested_intervals {P : ℕ → ℝ → ℝ → Prop} {γ τ Kc B : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hτ0 : 0 ≤ τ) (hτ1 : τ < 1) (hKc : 0 ≤ Kc) (hB : 0 ≤ B) (h0 : P 0 (-B) B)
    (hstep : ∀ k m M, P k m M → -B ≤ m → m ≤ M → M ≤ B → ∃ m' M', P (k + 1) m' M' ∧
      m ≤ m' ∧ m' ≤ M' ∧ M' ≤ M ∧ M' - m' ≤ γ * (M - m) + Kc * τ ^ k) :
    ∃ q : ℝ, |q| ≤ B ∧ ∀ k : ℕ, ∃ m M, P k m M ∧ m ≤ q ∧ q ≤ M ∧
      M - m ≤ (2 * B + Kc / ((1 + max γ τ) / 2 - max γ τ)) * ((1 + max γ τ) / 2) ^ k := by
  set μ : ℝ := max γ τ with hμ
  have hμ1 : μ < 1 := max_lt hγ1 hτ1
  set β : ℝ := (1 + μ) / 2 with hβ
  have hβμ : 0 < β - μ := by rw [hβ]; linarith
  have hμ0 : 0 ≤ μ := hγ0.trans (le_max_left _ _)
  have hβ0 : 0 ≤ β := by rw [hβ]; linarith
  set A : ℝ := 2 * B + Kc / (β - μ) with hA
  have hKcA : Kc ≤ A * (β - μ) := by
    rw [hA, add_mul, div_mul_cancel₀ _ hβμ.ne']
    have : 0 ≤ 2 * B * (β - μ) := by positivity
    linarith
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  let Inv : ℕ → ℝ × ℝ → Prop := fun k p => P k p.1 p.2 ∧ -B ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ B
  have hs : ∀ k p, Inv k p → ∃ p' : ℝ × ℝ, Inv (k + 1) p' ∧ p.1 ≤ p'.1 ∧ p'.2 ≤ p.2 ∧
      p'.2 - p'.1 ≤ γ * (p.2 - p.1) + Kc * τ ^ k := by
    rintro k ⟨m, M⟩ ⟨hP, h1, h2, h3⟩
    obtain ⟨m', M', hP', hm, hmM, hM, hosc⟩ := hstep k m M hP h1 h2 h3
    exact ⟨(m', M'), ⟨hP', show -B ≤ m' by linarith, hmM, show M' ≤ B by linarith⟩,
      hm, hM, hosc⟩
  choose! nx hnx using hs
  let sq : ℕ → ℝ × ℝ := fun k => Nat.rec ((-B, B) : ℝ × ℝ) (fun j p => nx j p) k
  have hsq : ∀ k, sq (k + 1) = nx k (sq k) := fun k => rfl
  have hinv : ∀ k, Inv k (sq k) ∧ (sq k).2 - (sq k).1 ≤ A * β ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨⟨h0, le_rfl, show -B ≤ B by linarith, le_rfl⟩, ?_⟩
      change B - -B ≤ A * β ^ 0
      rw [pow_zero, mul_one, hA]
      have : 0 ≤ Kc / (β - μ) := by positivity
      linarith
    | succ k ih =>
      obtain ⟨hI, ho⟩ := ih
      obtain ⟨hI', -, -, hosc⟩ := hnx k (sq k) hI
      rw [hsq]
      refine ⟨hI', ?_⟩
      have hβk : 0 ≤ β ^ k := pow_nonneg hβ0 k
      have ha : Kc * τ ^ k ≤ Kc * β ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ0 (by
          have := le_max_right γ τ; linarith) k) hKc
      have hb : Kc * β ^ k ≤ A * (β - μ) * β ^ k := mul_le_mul_of_nonneg_right hKcA hβk
      have hc : A * (β - μ) * β ^ k ≤ A * (β - γ) * β ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
          have := le_max_left γ τ; linarith) hA0) hβk
      have hd : γ * ((sq k).2 - (sq k).1) ≤ γ * (A * β ^ k) := mul_le_mul_of_nonneg_left ho hγ0
      have e : A * β ^ (k + 1) = γ * (A * β ^ k) + A * (β - γ) * β ^ k := by ring
      linarith
  have hmono : Monotone fun k => (sq k).1 :=
    monotone_nat_of_le_succ fun k => by
      have := (hnx k (sq k) (hinv k).1).2.1; rw [hsq]; exact this
  have hanti : Antitone fun k => (sq k).2 :=
    antitone_nat_of_succ_le fun k => by
      have := (hnx k (sq k) (hinv k).1).2.2.1; rw [hsq]; exact this
  have hcross : ∀ j k, (sq j).1 ≤ (sq k).2 := fun j k => by
    rcases le_total j k with h | h
    · exact (hmono h).trans (hinv k).1.2.2.1
    · exact (hinv j).1.2.2.1.trans (hanti h)
  have hbdd : BddAbove (range fun j => (sq j).1) :=
    ⟨B, by rintro _ ⟨j, rfl⟩; exact (hinv j).1.2.2.1.trans (hinv j).1.2.2.2⟩
  refine ⟨⨆ j, (sq j).1, abs_le.2 ⟨?_, ?_⟩, fun k => ⟨(sq k).1, (sq k).2, (hinv k).1.1,
    le_ciSup hbdd k, ciSup_le fun j => hcross j k, (hinv k).2⟩⟩
  · exact (hinv 0).1.2.1.trans (le_ciSup hbdd 0)
  · exact ciSup_le fun j => (hinv j).1.2.2.1.trans (hinv j).1.2.2.2

/-- **Uniqueness of the derivative** from a `C^{1,α}` expansion within a convex body. -/
theorem fderiv_eq_of_taylor {s : Set E} (hconv : Convex ℝ s) (hint : (interior s).Nonempty)
    {x₀ : E} (hx₀ : x₀ ∈ s) {f : E → ℝ} (hf : DifferentiableAt ℝ f x₀) {P : E} {K R α : ℝ}
    (hα : 0 < α) (hR : 0 < R) (hK : 0 ≤ K)
    (hb : ∀ x ∈ s, ‖x - x₀‖ < R → |f x - f x₀ - ⟪P, x - x₀⟫| ≤ K * ‖x - x₀‖ ^ (1 + α)) :
    fderiv ℝ f x₀ = innerSL ℝ P := by
  have h1 : HasFDerivWithinAt f (innerSL ℝ P) s x₀ := by
    rw [hasFDerivWithinAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
    set ρ₀ : ℝ := min R ((c / (K + 1)) ^ (1 / α)) with hρ₀
    have hρ₀0 : 0 < ρ₀ := lt_min hR (Real.rpow_pos_of_pos (by positivity) _)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x₀ hρ₀0)]
      with x hxs hxb
    have hxb' : ‖x - x₀‖ < ρ₀ := by rw [← dist_eq_norm]; exact hxb
    have hxR : ‖x - x₀‖ < R := hxb'.trans_le (min_le_left _ _)
    set t : ℝ := ‖x - x₀‖ with ht
    have ht0 : 0 ≤ t := norm_nonneg _
    have htα : t ^ α ≤ c / (K + 1) := by
      have h2 : t ≤ (c / (K + 1)) ^ (1 / α) := hxb'.le.trans (min_le_right _ _)
      calc t ^ α ≤ ((c / (K + 1)) ^ (1 / α)) ^ α := Real.rpow_le_rpow ht0 h2 hα.le
        _ = c / (K + 1) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
    have h3 := hb x hxs hxR
    rw [innerSL_apply_apply, Real.norm_eq_abs]
    calc |f x - f x₀ - ⟪P, x - x₀⟫| ≤ K * t ^ (1 + α) := h3
      _ = K * t ^ α * t := by rw [Real.rpow_add' ht0 (by linarith), Real.rpow_one]; ring
      _ ≤ c * ‖x - x₀‖ := by
          rw [← ht]
          have h4 : K * t ^ α ≤ c := by
            calc K * t ^ α ≤ (K + 1) * (c / (K + 1)) :=
                  mul_le_mul (by linarith) htα (Real.rpow_nonneg ht0 _) (by linarith)
              _ = c := by field_simp
          exact mul_le_mul_of_nonneg_right h4 ht0
  have hU := uniqueDiffWithinAt_convex hconv hint (subset_closure hx₀)
  exact hU.eq hf.hasFDerivAt.hasFDerivWithinAt h1

/-- The initial bound `|φ| ≤ (2 C₀ / g) (-ρ)` near a boundary point. -/
theorem krylov_initial_bound {U : Set E} {ρ : E → ℝ} {δ g G M : ℝ}
    (hK : KrylovGeom U ρ δ g G M) (hG0 : 0 ≤ G) {xb : E} (hxb : xb ∈ frontier U) {r₀ : ℝ}
    (hr₀δ : 6 * r₀ ≤ δ) (hr₀M : 24 * M * (G + 1) * r₀ ≤ g ^ 2) (hr₀g : 6 * (G + 1) * r₀ ≤ g * δ)
    {φ : E → ℝ} {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hφ0 : ∀ x ∈ frontier U, φ x = 0)
    (hlip : ∀ x ∈ closure U, ∀ y ∈ closure U, |φ x - φ y| ≤ C₀ * ‖x - y‖) :
    ∀ x ∈ U ∩ ball xb (3 * r₀),
      -(2 / g * C₀) * (-ρ x) ≤ φ x ∧ φ x ≤ 2 / g * C₀ * (-ρ x) := by
  intro x ⟨hxU, hxb3⟩
  have hg := hK.g_pos
  have hM0 := hK.M_pos
  have hxt : ‖x - xb‖ < 3 * r₀ := by rw [← dist_eq_norm]; exact hxb3
  have hr₀ : 0 ≤ r₀ := by have := norm_nonneg (x - xb); linarith
  have hxδ : x ∈ closedBall xb δ := by rw [mem_closedBall, dist_eq_norm]; linarith
  have hgx : g ≤ ‖gradient ρ x‖ := hK.grad_ge xb hxb x hxδ
  have hd : -ρ x ≤ G * (3 * r₀) := by
    have h1 := hK.lip (frontier_subset_closure hxb) hxδ
    rw [hK.zero xb hxb, sub_zero] at h1
    have h2 := neg_le_abs (ρ x)
    have h3 : G * ‖x - xb‖ ≤ G * (3 * r₀) := mul_le_mul_of_nonneg_left hxt.le hG0
    linarith
  have hd0 : 0 < -ρ x := by have := hK.neg x hxU; linarith
  have h8 : 8 * M * (-ρ x) ≤ g ^ 2 := by
    have h1 : 8 * M * (-ρ x) ≤ 8 * M * (G * (3 * r₀)) := 
      mul_le_mul_of_nonneg_left hd (by positivity)
    have h2 : 8 * M * (G * (3 * r₀)) ≤ 24 * M * (G + 1) * r₀ := by
      have : 0 ≤ 24 * M * r₀ := by positivity
      nlinarith
    linarith
  have h2δ : 2 * (-ρ x) ≤ g * δ := by
    have : 6 * G * r₀ ≤ 6 * (G + 1) * r₀ := by nlinarith
    nlinarith
  obtain ⟨b, hbf, hxb'⟩ := hK.exists_frontier_near hxU hgx h8 h2δ
  have h1 := hlip x (subset_closure hxU) b (frontier_subset_closure hbf)
  rw [hφ0 b hbf, sub_zero] at h1
  have h2 : C₀ * ‖x - b‖ ≤ C₀ * (2 * (-ρ x) / g) := mul_le_mul_of_nonneg_left hxb' hC₀
  have h3 : C₀ * (2 * (-ρ x) / g) = 2 / g * C₀ * (-ρ x) := by ring
  have := abs_le.1 (h1.trans (h2.trans h3.le))
  constructor <;> linarith [this.1, this.2]

/-- **Core of B1**: the `C^{1,α}` expansion at boundary points with some slope `P`. -/
theorem krylov_core [NeZero n] {U : Set E} {ρ : E → ℝ} {δ g G M : ℝ}
    (hK : KrylovGeom U ρ δ g G M) (hG0 : 0 ≤ G) {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : lam ≤ Lam) :
    ∃ α K₁ R : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ K₁ ∧ 0 < R ∧ ∀ (a : E → E →L[ℝ] E) (φ : E → ℝ) (C₀ : ℝ),
      0 ≤ C₀ → ContinuousOn φ (closure U) → (∀ x ∈ U, ContDiffAt ℝ 2 φ x) →
      (∀ x ∈ frontier U, φ x = 0) →
      (∀ x ∈ U, EllipticCoeff lam Lam (a x) ∧ |traceComp (a x) (hessian φ x)| ≤ C₀) →
      (∀ x ∈ closure U, ∀ y ∈ closure U, |φ x - φ y| ≤ C₀ * ‖x - y‖) →
      ∀ xb ∈ frontier U, ∃ P : E, ∀ x ∈ closure U, ‖x - xb‖ < R →
        |φ x - ⟪P, x - xb⟫| ≤ K₁ * C₀ * ‖x - xb‖ ^ (1 + α) := by
  obtain ⟨γ, C₂, hγ0, hγ1, hC₂, hDS⟩ := krylov_decay_step hK hlam hLam
  have hg := hK.g_pos
  have hM0 := hK.M_pos
  have hδ0 := hK.δ_pos
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = g / (9 * (3 * g + G)) := ⟨_, rfl⟩
  have h9 : 0 < 9 * (3 * g + G) := by positivity
  have hθ0 : 0 < θ := by rw [hθ]; exact div_pos hg h9
  have hθ1 : θ ≤ 1 / 27 := by rw [hθ, div_le_iff₀ h9]; linarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = θ / 3 := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτ1 : τ < 1 := by rw [hτ]; linarith
  obtain ⟨G', hG'⟩ : ∃ G' : ℝ, G' = G + 1 := ⟨_, rfl⟩
  have hG'0 : 0 < G' := by rw [hG']; linarith
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = min (min (δ / 6) (g / (4 * M)))
      (min (g ^ 2 / (24 * M * G')) (g * δ / (6 * G'))) := ⟨_, rfl⟩
  have hr₀0 : 0 < r₀ := by
    rw [hr₀]; exact lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (by positivity))
  have hr₀δ : 6 * r₀ ≤ δ := by
    have : r₀ ≤ δ / 6 := by rw [hr₀]; exact (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hr₀g : 4 * M * r₀ ≤ g := by
    have : r₀ ≤ g / (4 * M) := by rw [hr₀]; exact (min_le_left _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hr₀M : 24 * M * G' * r₀ ≤ g ^ 2 := by
    have : r₀ ≤ g ^ 2 / (24 * M * G') := by
      rw [hr₀]; exact (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hr₀G : 6 * G' * r₀ ≤ g * δ := by
    have : r₀ ≤ g * δ / (6 * G') := by
      rw [hr₀]; exact (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  rw [hG'] at hr₀M hr₀G
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = max γ τ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (1 + μ) / 2 := ⟨_, rfl⟩
  have hμ1 : μ < 1 := by rw [hμ]; exact max_lt hγ1 hτ1
  have hτβ : τ < β := by have := le_max_right γ τ; rw [hβ]; rw [← hμ] at this; linarith
  have hβ1 : β < 1 := by rw [hβ]; linarith
  have hβμ : 0 < β - μ := by rw [hβ]; linarith
  have hβ0 : 0 < β := hτ0.trans hτβ
  obtain ⟨α, hα0, hα1, hτα⟩ := exists_rpow_eq_of_lt hτ0 hτβ hβ1
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 3 * r₀ := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  obtain ⟨B', hB'⟩ : ∃ B' : ℝ, B' = 2 / g := ⟨_, rfl⟩
  have hB'0 : 0 ≤ B' := by rw [hB']; positivity
  obtain ⟨Kc', hKc'⟩ : ∃ Kc' : ℝ, Kc' = C₂ * r₀ * (1 + 2 * B') := ⟨_, rfl⟩
  have hKc'0 : 0 ≤ Kc' := by rw [hKc']; positivity
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ, A' = 2 * B' + Kc' / (β - μ) := ⟨_, rfl⟩
  have hA'0 : 0 ≤ A' := by rw [hA']; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = A' * G / β / R ^ α + B' * M * R ^ (1 - α) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  refine ⟨α, K₁, R, hα0, hα1, hK₁0, hR0, ?_⟩
  intro a φ C₀ hC₀ hφc hφ2 hφ0 hLφ hlip xb hxb
  have hinit := krylov_initial_bound hK hG0 hxb hr₀δ hr₀M hr₀G hC₀ hφ0 hlip
  obtain ⟨q, hq, hlev⟩ := nested_intervals (P := fun k m M' => ∀ x ∈ U ∩ ball xb (3 * (r₀ * τ ^ k)),
      m * (-ρ x) ≤ φ x ∧ φ x ≤ M' * (-ρ x)) (Kc := Kc' * C₀) (B := B' * C₀) hγ0 hγ1 hτ0.le hτ1
    (mul_nonneg hKc'0 hC₀) (mul_nonneg hB'0 hC₀) (by
      intro x hx
      rw [pow_zero, mul_one] at hx
      have := hinit x hx
      rw [hB']; exact this) (by
      intro k m M' hP h1 h2 h3
      have hτk : τ ^ k ≤ 1 := pow_le_one₀ hτ0.le hτ1.le
      have hr : 0 < r₀ * τ ^ k := by positivity
      have hrr : r₀ * τ ^ k ≤ r₀ := mul_le_of_le_one_right hr₀0.le hτk
      obtain ⟨m'', M'', hm, hmM, hM, hcont, hosc⟩ := hDS xb hxb (r₀ * τ ^ k) hr (by linarith)
        (by have := mul_le_mul_of_nonneg_left hrr (by positivity : (0:ℝ) ≤ 4 * M); linarith)
        φ a C₀ m M' hC₀ hφc hφ2 hφ0 (fun x hx => hLφ x hx.1) hP
      have hθτ : g / (9 * (3 * g + G)) * (r₀ * τ ^ k) = 3 * (r₀ * τ ^ (k + 1)) := by
        rw [← hθ, pow_succ, hτ]; ring
      rw [hθτ] at hcont
      refine ⟨m'', M'', hcont, hm, hmM, hM, hosc.trans ?_⟩
      have habs : C₀ + |m| + |M'| ≤ C₀ * (1 + 2 * B') := by
        have h4 : |m| ≤ B' * C₀ := abs_le.2 ⟨h1, by linarith⟩
        have h5 : |M'| ≤ B' * C₀ := abs_le.2 ⟨by linarith, h3⟩
        linarith
      have h6 : C₂ * (r₀ * τ ^ k) * (C₀ + |m| + |M'|) ≤ C₂ * (r₀ * τ ^ k) * (C₀ * (1 + 2 * B')) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
      have h7 : C₂ * (r₀ * τ ^ k) * (C₀ * (1 + 2 * B')) = Kc' * C₀ * τ ^ k := by rw [hKc']; ring
      linarith)
  refine ⟨(-q) • gradient ρ xb, fun x hx htR => ?_⟩
  set t : ℝ := ‖x - xb‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  rcases ht0.eq_or_lt with ht00 | htpos
  · have hxx : x = xb := by
      have : ‖x - xb‖ = 0 := by rw [← ht, ← ht00]
      exact sub_eq_zero.1 (norm_eq_zero.1 this)
    subst hxx
    rw [hφ0 x hxb, sub_self, inner_zero_right, sub_zero, abs_zero]
    positivity
  have hxδ : x ∈ closedBall xb δ := by rw [mem_closedBall, dist_eq_norm]; linarith
  have hxbc : xb ∈ closure U := frontier_subset_closure hxb
  have hρxb : ρ xb = 0 := hK.zero xb hxb
  have hdG : -ρ x ≤ G * t := by
    have h1 := hK.lip hxbc hxδ
    rw [hρxb, sub_zero] at h1
    linarith [neg_le_abs (ρ x)]
  -- the quotient estimate
  have hV : |φ x - q * (-ρ x)| ≤ A' * C₀ * (G * t) / τ ^ α * (t / R) ^ α := by
    refine le_of_levels hτ0 hτ1 hα0 (by positivity) hR0 htpos htR fun k hk => ?_
    by_cases hxU : x ∈ U
    · obtain ⟨m, M', hP, hmq, hqM, hosc⟩ := hlev k
      have hxk : x ∈ U ∩ ball xb (3 * (r₀ * τ ^ k)) :=
        ⟨hxU, by rw [mem_ball, dist_eq_norm, ← ht]; rw [hR] at hk; linarith⟩
      obtain ⟨h1, h2⟩ := hP x hxk
      have hd0 : 0 < -ρ x := by have := hK.neg x hxU; linarith
      have h3 : m * (-ρ x) ≤ q * (-ρ x) := mul_le_mul_of_nonneg_right hmq hd0.le
      have h4 : q * (-ρ x) ≤ M' * (-ρ x) := mul_le_mul_of_nonneg_right hqM hd0.le
      have h5 : |φ x - q * (-ρ x)| ≤ (M' - m) * (-ρ x) := by
        have e : (M' - m) * (-ρ x) = M' * (-ρ x) - m * (-ρ x) := by ring
        rw [abs_le, e]; constructor <;> linarith
      have hosc' : M' - m ≤ A' * C₀ * (τ ^ α) ^ k := by
        rw [hτα]
        have : (2 * (B' * C₀) + Kc' * C₀ / ((1 + max γ τ) / 2 - max γ τ)) *
            ((1 + max γ τ) / 2) ^ k = A' * C₀ * β ^ k := by
          rw [← hμ, ← hβ, hA']; ring
        rw [← this]; exact hosc
      have h6 : (M' - m) * (-ρ x) ≤ A' * C₀ * (τ ^ α) ^ k * (G * t) :=
        mul_le_mul hosc' hdG hd0.le (by positivity)
      calc |φ x - q * (-ρ x)| ≤ A' * C₀ * (τ ^ α) ^ k * (G * t) := h5.trans h6
        _ = A' * C₀ * (G * t) * (τ ^ α) ^ k := by ring
    · have hxf : x ∈ frontier U := by rw [hK.isOpen.frontier_eq]; exact ⟨hx, hxU⟩
      rw [hφ0 x hxf, hK.zero x hxf, neg_zero, mul_zero, sub_zero, abs_zero]
      positivity
  -- the Taylor expansion of `ρ`
  have hT := hK.taylor hxbc hxδ
  rw [hρxb, sub_zero] at hT
  have heq : φ x - ⟪(-q) • gradient ρ xb, x - xb⟫ =
      (φ x - q * (-ρ x)) - q * (ρ x - ⟪gradient ρ xb, x - xb⟫) := by
    rw [real_inner_smul_left]; ring
  rw [heq]
  have hqT : |q * (ρ x - ⟪gradient ρ xb, x - xb⟫)| ≤ B' * C₀ * (M * t ^ 2) := by
    rw [abs_mul]; exact mul_le_mul hq hT (abs_nonneg _) (by positivity)
  -- powers of `t`
  have htα : 0 < t ^ α := Real.rpow_pos_of_pos htpos α
  have hp1 : t ^ (1 + α) = t * t ^ α := by rw [Real.rpow_add htpos, Real.rpow_one]
  have hRα : 0 < R ^ α := Real.rpow_pos_of_pos hR0 α
  have hV' : A' * C₀ * (G * t) / τ ^ α * (t / R) ^ α =
      A' * G / β / R ^ α * C₀ * t ^ (1 + α) := by
    rw [Real.div_rpow ht0 hR0.le, hτα, hp1]; field_simp
  have ht2 : t ^ 2 ≤ R ^ (1 - α) * t ^ (1 + α) := by
    have h1 : t ^ 2 = t ^ (1 - α) * t ^ (1 + α) := by
      rw [← Real.rpow_add htpos, show 1 - α + (1 + α) = ((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [h1]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht0 htR.le (by linarith))
      (Real.rpow_nonneg ht0 _)
  have hfin : B' * C₀ * (M * t ^ 2) ≤ B' * M * R ^ (1 - α) * C₀ * t ^ (1 + α) := by
    have := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ B' * C₀ * M by positivity)
    calc B' * C₀ * (M * t ^ 2) = B' * C₀ * M * t ^ 2 := by ring
      _ ≤ B' * C₀ * M * (R ^ (1 - α) * t ^ (1 + α)) := this
      _ = B' * M * R ^ (1 - α) * C₀ * t ^ (1 + α) := by ring
  calc |φ x - q * (-ρ x) - q * (ρ x - ⟪gradient ρ xb, x - xb⟫)|
      ≤ |φ x - q * (-ρ x)| + |q * (ρ x - ⟪gradient ρ xb, x - xb⟫)| := abs_sub _ _
    _ ≤ A' * G / β / R ^ α * C₀ * t ^ (1 + α) + B' * M * R ^ (1 - α) * C₀ * t ^ (1 + α) := by
        rw [← hV']; linarith
    _ = K₁ * C₀ * t ^ (1 + α) := by rw [hK₁]; ring

/-- **B1 (Krylov boundary lemma)**: pointwise `C^{1,α}` expansion at boundary points. -/
theorem exists_boundary_taylor [NeZero n] {U : Set E}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : lam ≤ Lam) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ ∀ (a : E → E →L[ℝ] E) (φ : E → ℝ) (O : Set E) (C₀ : ℝ),
      IsOpen O → closure U ⊆ O → ContDiffOn ℝ 2 φ O → (∀ x ∈ U, EllipticCoeff lam Lam (a x)) →
      (∀ x ∈ U, |traceComp (a x) (hessian φ x)| ≤ C₀) → (∀ x ∈ frontier U, φ x = 0) →
      (∀ x ∈ closure U, ‖gradient φ x‖ ≤ C₀) →
      ∀ xb ∈ frontier U, ∀ x ∈ closure U,
        |φ x - ⟪gradient φ xb, x - xb⟫| ≤ C * C₀ * ‖x - xb‖ ^ (1 + α) := by
  obtain ⟨ρ, δ, g, G, M, hK⟩ := exists_krylovGeom hU
  obtain ⟨z, hz⟩ := hU.2.1
  have hG0 : 0 ≤ G := (norm_nonneg _).trans
    (hK.grad_le z (subset_closure hz) z (mem_closedBall_self hK.δ_pos.le))
  obtain ⟨α, K₁, R, hα0, hα1, hK₁, hR0, hcore⟩ := krylov_core hK hG0 hlam hLam
  have hRα : 0 < R ^ α := Real.rpow_pos_of_pos hR0 α
  refine ⟨α, max K₁ (2 / R ^ α), hα0, hα1, ?_⟩
  intro a φ O C₀ hO hUO hφ ha hL hφ0 hgrad xb hxb x hx
  have hxbc : xb ∈ closure U := frontier_subset_closure hxb
  have hC₀ : 0 ≤ C₀ := (norm_nonneg _).trans (hgrad xb hxbc)
  have hdiff : ∀ y ∈ closure U, DifferentiableAt ℝ φ y := fun y hy =>
    (hφ.contDiffAt (hO.mem_nhds (hUO hy))).differentiableAt (by norm_num)
  have hlip : ∀ x ∈ closure U, ∀ y ∈ closure U, |φ x - φ y| ≤ C₀ * ‖x - y‖ := by
    intro x hx y hy
    have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := closure U) hdiff
      (fun w hw => by rw [norm_fderiv_eq_norm_gradient']; exact hgrad w hw) hK.convex.closure hy hx
    rwa [Real.norm_eq_abs] at this
  obtain ⟨P, hP⟩ := hcore a φ C₀ hC₀ (hφ.continuousOn.mono hUO)
    (fun y hy => hφ.contDiffAt (hO.mem_nhds (hUO (subset_closure hy)))) hφ0
    (fun y hy => ⟨ha y hy, hL y hy⟩) hlip xb hxb
  have hint : (interior (closure U)).Nonempty :=
    ⟨z, interior_mono subset_closure (by rw [hK.isOpen.interior_eq]; exact hz)⟩
  have hfd := fderiv_eq_of_taylor hK.convex.closure hint hxbc (hdiff xb hxbc) hα0 hR0
    (K := K₁ * C₀) (by positivity) (P := P) (fun y hy hyR => by
      rw [hφ0 xb hxb, sub_zero]; exact hP y hy hyR)
  have hgP : ∀ w, ⟪gradient φ xb, w⟫ = ⟪P, w⟫ := fun w => by
    rw [inner_gradient_left', hfd, innerSL_apply_apply]
  rw [hgP]
  set t : ℝ := ‖x - xb‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  by_cases htR : t < R
  · exact (hP x hx htR).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hC₀) (Real.rpow_nonneg ht0 _))
  · push Not at htR
    have htpos : 0 < t := hR0.trans_le htR
    have h1 : |φ x - ⟪P, x - xb⟫| ≤ 2 * C₀ * t := by
      rw [← hgP]
      have h2 := hlip x hx xb hxbc
      rw [hφ0 xb hxb, sub_zero] at h2
      have h3 : |⟪gradient φ xb, x - xb⟫| ≤ C₀ * t :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hgrad xb hxbc) ht0)
      calc |φ x - ⟪gradient φ xb, x - xb⟫| ≤ |φ x| + |⟪gradient φ xb, x - xb⟫| := abs_sub _ _
        _ ≤ 2 * C₀ * t := by linarith
    have hp1 : t ^ (1 + α) = t * t ^ α := by rw [Real.rpow_add htpos, Real.rpow_one]
    have h4 : R ^ α ≤ t ^ α := Real.rpow_le_rpow hR0.le htR hα0.le
    have h5 : 2 * C₀ * t ≤ 2 / R ^ α * C₀ * t ^ (1 + α) := by
      rw [hp1]
      have : 2 / R ^ α * C₀ * (t * t ^ α) = 2 * C₀ * t * (t ^ α / R ^ α) := by ring
      rw [this]
      exact le_mul_of_one_le_right (by positivity) ((one_le_div hRα).2 h4)
    refine h1.trans (h5.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hC₀) (Real.rpow_nonneg ht0 _)))

end MongeAmpere

end
