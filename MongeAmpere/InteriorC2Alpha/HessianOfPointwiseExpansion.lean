/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import MongeAmpere.ModelSolution.DerivativeConvergence

/-!
# Lemma Q: uniform pointwise `C^{2,α}` expansions give `u ∈ C²` with Hölder `D²u`

Lemma Q (`w2p:lem:Q`). A quadratic polynomial is written `P(x) = c + p·x + x·Ax/2` with `A`
symmetric, so that `∇P(x) = p + A x` and `D²P = A`.

The equivalence of norms on quadratic polynomials used by the source is made explicit:
`|q| ≤ K` on `B_d(x₁)` gives `|∇q(x₁)| ≤ 2K/d` and `‖D²q‖ ≤ 16K/d²` (`quad_coeff_bound`);
the constant `C(n)` is `144`.

## Main results

* `exists_hessian_holder_of_pointwise_expansions` (`w2p:lem:Q`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology InnerProductSpace
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The quadratic polynomial `c + p·x + x·Ax/2`. -/
noncomputable abbrev quadPoly (c : ℝ) (p : E n) (A : (E n) →L[ℝ] (E n)) (x : E n) : ℝ :=
  c + ⟪p, x⟫_ℝ + ⟪A x, x⟫_ℝ / 2

/-- Re-centering: `P(x₁ + h) = P(x₁) + ∇P(x₁)·h + h·Ah/2` for symmetric `A`. -/
theorem quadPoly_add {c : ℝ} {p : E n} {A : (E n) →L[ℝ] (E n)}
    (hA : ∀ v w, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ) (x₁ h : E n) :
    quadPoly c p A (x₁ + h) = quadPoly c p A x₁ + ⟪p + A x₁, h⟫_ℝ + ⟪A h, h⟫_ℝ / 2 := by
  simp only [quadPoly, map_add, inner_add_left, inner_add_right, hA h x₁,
    real_inner_comm (A x₁) h]
  ring

/-- A unit vector bound for symmetric operators: `|⟪A v, v⟫| ≤ B |v|²` gives `‖A‖ ≤ B`. -/
theorem opNorm_le_of_abs_inner_self_le {A : (E n) →L[ℝ] (E n)}
    (hA : ∀ v w, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v, |⟪A v, v⟫_ℝ| ≤ B * ‖v‖ ^ 2) : ‖A‖ ≤ B := by
  have hunit : ∀ e : E n, ‖e‖ = 1 → ‖A e‖ ≤ B := fun e he =>
    norm_le_of_forall_unit_inner_le hB fun f hf => by
      have hpol : ⟪A e, f⟫_ℝ = (⟪A (e + f), e + f⟫_ℝ - ⟪A (e - f), e - f⟫_ℝ) / 4 := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right, hA f e, real_inner_comm (A e) f]
        ring
      have h1 := (abs_le.1 (h (e + f))).2
      have h2 := (abs_le.1 (h (e - f))).1
      have hpar : ‖e + f‖ ^ 2 + ‖e - f‖ ^ 2 = 4 := by
        rw [norm_add_sq_real, norm_sub_sq_real, he, hf]; ring
      rw [hpol]
      nlinarith
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have he : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
  have := hunit _ he
  rw [map_smul, norm_smul, norm_inv, norm_norm] at this
  rw [mul_comm]
  have := mul_le_mul_of_nonneg_left this hvn.le
  rwa [← mul_assoc, mul_inv_cancel₀ hvn.ne', one_mul] at this

/-- **Equivalence of norms on quadratic polynomials.** If `A` is symmetric, `d > 0`, and
`|c + p·h + h·Ah/2| ≤ K` for `|h| < d`, then `|p| ≤ 2K/d` and `‖A‖ ≤ 16K/d²`. -/
theorem quad_coeff_bound {c : ℝ} {p : E n} {A : (E n) →L[ℝ] (E n)}
    (hA : ∀ v w, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ) {d K : ℝ} (hd : 0 < d)
    (h : ∀ h : E n, ‖h‖ < d → |c + ⟪p, h⟫_ℝ + ⟪A h, h⟫_ℝ / 2| ≤ K) :
    ‖p‖ ≤ 2 * K / d ∧ ‖A‖ ≤ 16 * K / d ^ 2 := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (by simpa using h 0 (by simpa using hd))
  have hc : |c| ≤ K := by simpa using h 0 (by simpa using hd)
  set t := d / 2 with ht
  have ht0 : 0 < t := by positivity
  have hte : ∀ e : E n, ‖e‖ = 1 → ∀ s : ℝ, |s| = 1 → ‖(s * t) • e‖ < d := fun e he s hs => by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hs, abs_of_pos ht0, he]; linarith
  have hval : ∀ e : E n, ∀ s : ℝ, c + ⟪p, (s * t) • e⟫_ℝ + ⟪A ((s * t) • e), (s * t) • e⟫_ℝ / 2 =
      c + s * t * ⟪p, e⟫_ℝ + (s * t) ^ 2 * ⟪A e, e⟫_ℝ / 2 := fun e s => by
    simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  have hunit : ∀ e : E n, ‖e‖ = 1 → |⟪p, e⟫_ℝ| ≤ K / t ∧ |⟪A e, e⟫_ℝ| ≤ 4 * K / t ^ 2 := by
    intro e he
    have h1 := h _ (hte e he 1 (by simp))
    have h2 := h _ (hte e he (-1) (by simp))
    rw [hval] at h1 h2
    have e1 : c + 1 * t * ⟪p, e⟫_ℝ + (1 * t) ^ 2 * ⟪A e, e⟫_ℝ / 2 =
        c + t * ⟪p, e⟫_ℝ + t ^ 2 * ⟪A e, e⟫_ℝ / 2 := by ring
    have e2 : c + -1 * t * ⟪p, e⟫_ℝ + (-1 * t) ^ 2 * ⟪A e, e⟫_ℝ / 2 =
        c - t * ⟪p, e⟫_ℝ + t ^ 2 * ⟪A e, e⟫_ℝ / 2 := by ring
    rw [e1] at h1
    rw [e2] at h2
    rw [abs_le] at h1 h2 hc
    have hP : |t * ⟪p, e⟫_ℝ| ≤ K := abs_le.2 ⟨by linarith, by linarith⟩
    have hQ : |t ^ 2 * ⟪A e, e⟫_ℝ| ≤ 4 * K := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos ht0] at hP
    rw [abs_mul, abs_of_pos (by positivity)] at hQ
    constructor
    · rw [le_div_iff₀ ht0]; linarith
    · rw [le_div_iff₀ (by positivity)]; linarith
  constructor
  · refine norm_le_of_forall_unit_inner_le (by positivity) fun e he => ?_
    refine (le_abs_self _).trans ((hunit e he).1.trans (le_of_eq ?_))
    rw [ht]; field_simp
  · refine opNorm_le_of_abs_inner_self_le hA (by positivity) fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have he : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
    have h1 := (hunit _ he).2
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
      abs_mul, abs_of_pos (by positivity)] at h1
    have h2 : |⟪A v, v⟫_ℝ| = ‖v‖ ^ 2 * (‖v‖⁻¹ * ‖v‖⁻¹ * |⟪A v, v⟫_ℝ|) := by
      field_simp
    rw [h2, mul_comm (16 * K / d ^ 2)]
    refine mul_le_mul_of_nonneg_left (h1.trans (le_of_eq ?_)) (sq_nonneg _)
    rw [ht]; field_simp; ring

/-- Differentiability from a `1 + α` remainder bound. -/
theorem hasFDerivAt_of_remainder_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : (E n) → F} {L : (E n) →L[ℝ] F} {x₀ : E n} {K ρ α : ℝ} (hρ : 0 < ρ) (hα : 0 < α)
    (h : ∀ x, ‖x - x₀‖ < ρ → ‖f x - f x₀ - L (x - x₀)‖ ≤ K * ‖x - x₀‖ * ‖x - x₀‖ ^ α) :
    HasFDerivAt f L x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  have hc : Continuous fun h : E n => |K| * ‖h‖ ^ α :=
    continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr hα.le)
  have hlim : Tendsto (fun h : E n => |K| * ‖h‖ ^ α) (𝓝 0) (𝓝 0) := by
    have := hc.tendsto 0
    rwa [norm_zero, Real.zero_rpow hα.ne', mul_zero] at this
  filter_upwards [hlim.eventually_lt_const hε, ball_mem_nhds (0 : E n) hρ] with v hv hvρ
  have hvρ' : ‖(x₀ + v) - x₀‖ < ρ := by rw [add_sub_cancel_left]; simpa using hvρ
  have := h (x₀ + v) hvρ'
  rw [add_sub_cancel_left] at this
  calc ‖f (x₀ + v) - f x₀ - L v‖ ≤ K * ‖v‖ * ‖v‖ ^ α := this
    _ ≤ |K| * ‖v‖ ^ α * ‖v‖ := by
        rw [mul_right_comm]
        gcongr
        · exact le_abs_self K
    _ ≤ ε * ‖v‖ := by gcongr

/-- `t^{2+α} = t² t^α` for `t ≥ 0`, `α ≥ 0`. -/
theorem rpow_two_add {t α : ℝ} (ht : 0 ≤ t) (hα : 0 ≤ α) : t ^ (2 + α) = t ^ 2 * t ^ α := by
  rw [Real.rpow_add' ht (by positivity), Real.rpow_two]

/-- The difference of two quadratic polynomials, re-centred at `x₁`. -/
theorem quadPoly_sub_add {c₀ c₁ : ℝ} {p₀ p₁ : E n} {A₀ A₁ : (E n) →L[ℝ] (E n)}
    (hA₀ : ∀ v w, ⟪A₀ v, w⟫_ℝ = ⟪v, A₀ w⟫_ℝ) (hA₁ : ∀ v w, ⟪A₁ v, w⟫_ℝ = ⟪v, A₁ w⟫_ℝ)
    (x₁ h : E n) :
    quadPoly c₀ p₀ A₀ (x₁ + h) - quadPoly c₁ p₁ A₁ (x₁ + h) =
      (quadPoly c₀ p₀ A₀ x₁ - quadPoly c₁ p₁ A₁ x₁) +
        ⟪(p₀ + A₀ x₁) - (p₁ + A₁ x₁), h⟫_ℝ + ⟪(A₀ - A₁) h, h⟫_ℝ / 2 := by
  rw [quadPoly_add hA₀, quadPoly_add hA₁, inner_sub_left, sub_apply, inner_sub_left]
  ring

/-- **Comparison of two expansions** (proof of Lemma Q). If the expansions at `x₀` and `x₁`
hold on `B_{r₀}` and `0 < d = |x₀ - x₁| < r₀/2`, then `‖A₀ - A₁‖ ≤ 144 C₀ d^α` and
`|∇P₀(x₁) - ∇P₁(x₁)| ≤ 18 C₀ d · d^α`. -/
theorem lemQ_compare {u : (E n) → ℝ} {r₀ α C₀ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hC₀ : 0 < C₀)
    {x₀ x₁ : E n} {c₀ c₁ : ℝ} {p₀ p₁ : E n} {A₀ A₁ : (E n) →L[ℝ] (E n)}
    (hA₀ : ∀ v w, ⟪A₀ v, w⟫_ℝ = ⟪v, A₀ w⟫_ℝ) (hA₁ : ∀ v w, ⟪A₁ v, w⟫_ℝ = ⟪v, A₁ w⟫_ℝ)
    (hP₀ : ∀ x, ‖x - x₀‖ < r₀ → |u x - quadPoly c₀ p₀ A₀ x| ≤ C₀ * ‖x - x₀‖ ^ (2 + α))
    (hP₁ : ∀ x, ‖x - x₁‖ < r₀ → |u x - quadPoly c₁ p₁ A₁ x| ≤ C₀ * ‖x - x₁‖ ^ (2 + α))
    (hd0 : 0 < ‖x₀ - x₁‖) (hd : ‖x₀ - x₁‖ < r₀ / 2) :
    ‖(p₀ + A₀ x₁) - (p₁ + A₁ x₁)‖ ≤ 18 * C₀ * ‖x₀ - x₁‖ * ‖x₀ - x₁‖ ^ α ∧
      ‖A₀ - A₁‖ ≤ 144 * C₀ * ‖x₀ - x₁‖ ^ α := by
  set d := ‖x₀ - x₁‖ with hddef
  have hdα : 0 ≤ d ^ α := Real.rpow_nonneg hd0.le α
  have h2α : (2 : ℝ) ^ α ≤ 2 := by
    calc (2 : ℝ) ^ α ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
      _ = 2 := Real.rpow_one 2
  have hsymm : ∀ v w, ⟪(A₀ - A₁) v, w⟫_ℝ = ⟪v, (A₀ - A₁) w⟫_ℝ := fun v w => by
    rw [sub_apply, sub_apply, inner_sub_left, inner_sub_right, hA₀, hA₁]
  have hK : ∀ h : E n, ‖h‖ < d →
      |(quadPoly c₀ p₀ A₀ x₁ - quadPoly c₁ p₁ A₁ x₁) + ⟪(p₀ + A₀ x₁) - (p₁ + A₁ x₁), h⟫_ℝ +
        ⟪(A₀ - A₁) h, h⟫_ℝ / 2| ≤ 9 * C₀ * d ^ 2 * d ^ α := by
    intro h hh
    rw [← quadPoly_sub_add hA₀ hA₁]
    have hx1 : ‖x₁ + h - x₁‖ = ‖h‖ := by rw [add_sub_cancel_left]
    have hx0 : ‖x₁ + h - x₀‖ ≤ 2 * d := by
      calc ‖x₁ + h - x₀‖ = ‖h - (x₀ - x₁)‖ := by congr 1; abel
        _ ≤ ‖h‖ + d := norm_sub_le _ _
        _ ≤ 2 * d := by linarith
    have e0 := hP₀ (x₁ + h) (by linarith)
    have e1 := hP₁ (x₁ + h) (by rw [hx1]; linarith)
    rw [hx1] at e1
    have b0 : ‖x₁ + h - x₀‖ ^ (2 + α) ≤ 8 * (d ^ 2 * d ^ α) := by
      calc ‖x₁ + h - x₀‖ ^ (2 + α) ≤ (2 * d) ^ (2 + α) :=
            Real.rpow_le_rpow (norm_nonneg _) hx0 (by positivity)
        _ = 2 ^ 2 * 2 ^ α * (d ^ 2 * d ^ α) := by
            rw [rpow_two_add (by positivity) hα0.le, Real.mul_rpow (by norm_num) hd0.le]; ring
        _ ≤ 2 ^ 2 * 2 * (d ^ 2 * d ^ α) := by gcongr
        _ = 8 * (d ^ 2 * d ^ α) := by ring
    have b1 : ‖h‖ ^ (2 + α) ≤ d ^ 2 * d ^ α := by
      calc ‖h‖ ^ (2 + α) ≤ d ^ (2 + α) := Real.rpow_le_rpow (norm_nonneg _) hh.le (by positivity)
        _ = d ^ 2 * d ^ α := rpow_two_add hd0.le hα0.le
    calc |quadPoly c₀ p₀ A₀ (x₁ + h) - quadPoly c₁ p₁ A₁ (x₁ + h)|
        = |(u (x₁ + h) - quadPoly c₁ p₁ A₁ (x₁ + h)) -
            (u (x₁ + h) - quadPoly c₀ p₀ A₀ (x₁ + h))| := by
          congr 1; ring
      _ ≤ |u (x₁ + h) - quadPoly c₁ p₁ A₁ (x₁ + h)| + |u (x₁ + h) - quadPoly c₀ p₀ A₀ (x₁ + h)| :=
          abs_sub _ _
      _ ≤ C₀ * (d ^ 2 * d ^ α) + C₀ * (8 * (d ^ 2 * d ^ α)) := by
          gcongr
          · exact e1.trans (by gcongr)
          · exact e0.trans (by gcongr)
      _ = 9 * C₀ * d ^ 2 * d ^ α := by ring
  obtain ⟨h1, h2⟩ := quad_coeff_bound hsymm hd0 hK
  constructor
  · refine h1.trans (le_of_eq ?_)
    field_simp
    norm_num
  · refine h2.trans (le_of_eq ?_)
    field_simp
    norm_num

/-- **Differentiability from an expansion** (proof of Lemma Q): if
`|u(x) - P(x)| ≤ C₀|x - x₀|^{2+α}` on `B_{r₀}(x₀)`, then `u` has gradient `∇P(x₀)` at `x₀`. -/
theorem lemQ_hasGradientAt {u : (E n) → ℝ} {r₀ α C₀ : ℝ} (hr₀ : 0 < r₀) (hα0 : 0 < α)
    (hα1 : α < 1) (hC₀ : 0 < C₀) {x₀ : E n} {c : ℝ} {p : E n} {A : (E n) →L[ℝ] (E n)}
    (hA : ∀ v w, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ)
    (hP : ∀ x, ‖x - x₀‖ < r₀ → |u x - quadPoly c p A x| ≤ C₀ * ‖x - x₀‖ ^ (2 + α)) :
    HasGradientAt u (p + A x₀) x₀ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hu0 : u x₀ = quadPoly c p A x₀ := by
    have := hP x₀ (by simpa using hr₀)
    rw [sub_self, norm_zero, Real.zero_rpow (by positivity), mul_zero] at this
    linarith [abs_nonpos_iff.1 this]
  refine hasFDerivAt_of_remainder_le (K := C₀ + ‖A‖) (ρ := min r₀ 1) (lt_min hr₀ one_pos) hα0
    fun x hx => ?_
  set h := x - x₀ with hh
  have hx' : x = x₀ + h := by rw [hh]; abel
  have hh1 : ‖h‖ ≤ 1 := hx.le.trans (min_le_right _ _)
  have ehP := hP x (hx.trans_le (min_le_left _ _))
  have hle : ‖h‖ ≤ ‖h‖ ^ α := by
    calc ‖h‖ = ‖h‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ‖h‖ ^ α := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hh1 hα0.le hα1.le
  have hhα : 0 ≤ ‖h‖ ^ α := Real.rpow_nonneg (norm_nonneg _) α
  have b1 : ‖h‖ ^ (2 + α) ≤ ‖h‖ * ‖h‖ ^ α := by
    rw [rpow_two_add (norm_nonneg _) hα0.le, sq]
    calc ‖h‖ * ‖h‖ * ‖h‖ ^ α ≤ ‖h‖ * 1 * ‖h‖ ^ α := by gcongr
      _ = ‖h‖ * ‖h‖ ^ α := by ring
  have b2 : |⟪A h, h⟫_ℝ| ≤ ‖A‖ * (‖h‖ * ‖h‖ ^ α) := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖A h‖ * ‖h‖ ≤ ‖A‖ * ‖h‖ * ‖h‖ := by gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖A‖ * ‖h‖ * ‖h‖ ^ α := by gcongr
      _ = ‖A‖ * (‖h‖ * ‖h‖ ^ α) := by ring
  have heq : u x - u x₀ - (toDual ℝ (E n) (p + A x₀)) (x - x₀) =
      (u x - quadPoly c p A x) + ⟪A h, h⟫_ℝ / 2 := by
    rw [InnerProductSpace.toDual_apply_apply, ← hh, hu0, hx', quadPoly_add hA]
    ring
  rw [heq, Real.norm_eq_abs]
  calc |u x - quadPoly c p A x + ⟪A h, h⟫_ℝ / 2|
      ≤ |u x - quadPoly c p A x| + |⟪A h, h⟫_ℝ / 2| := abs_add_le _ _
    _ ≤ C₀ * (‖h‖ * ‖h‖ ^ α) + ‖A‖ * (‖h‖ * ‖h‖ ^ α) := by
        rw [abs_div, abs_two]
        gcongr
        · exact ehP.trans (by gcongr)
        · linarith [abs_nonneg ⟪A h, h⟫_ℝ]
    _ = (C₀ + ‖A‖) * ‖h‖ * ‖h‖ ^ α := by ring

/-- **Lemma Q** (`w2p:lem:Q`). There is a constant `C` (here `C = 144`, independent even of `n`)
such that: let `V ⊆ ℝⁿ` be open, `r₀ > 0`, `0 < α < 1`, `C₀ > 0`, and let `u` be a function
(only its values on `V + B_{r₀}` enter). Suppose that for every `x₀ ∈ V` there is a quadratic
polynomial `P_{x₀}(x) = c + p·x + x·Ax/2` (`A` symmetric) with
`|u(x) - P_{x₀}(x)| ≤ C₀|x - x₀|^{2+α}` for `|x - x₀| < r₀`. Then `u ∈ C²(V)`; for every
`x₀ ∈ V` and every such polynomial `P_{x₀}`, `∇u(x₀) = ∇P_{x₀}(x₀)` and `D²u(x₀) = D²P_{x₀}`;
and `‖D²u(x₀) - D²u(x₁)‖ ≤ C C₀ |x₀ - x₁|^α` for `x₀, x₁ ∈ V`, `|x₀ - x₁| < r₀/2` (both for the
Hessian `fderiv (gradient u)` and for the second derivative `fderiv (fderiv u)`). -/
theorem exists_hessian_holder_of_pointwise_expansions : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Set (E n)) (r₀ α C₀ : ℝ) (u : (E n) → ℝ), IsOpen V → 0 < r₀ → 0 < α → α < 1 →
      0 < C₀ →
      (∀ x₀ ∈ V, ∃ (c : ℝ) (p : E n) (A : (E n) →L[ℝ] (E n)),
        (∀ v w, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ) ∧
        ∀ x, ‖x - x₀‖ < r₀ → |u x - quadPoly c p A x| ≤ C₀ * ‖x - x₀‖ ^ (2 + α)) →
      ContDiffOn ℝ 2 u V ∧
      (∀ x₀ ∈ V, ∀ (c : ℝ) (p : E n) (A : (E n) →L[ℝ] (E n)),
        (∀ v w, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ) →
        (∀ x, ‖x - x₀‖ < r₀ → |u x - quadPoly c p A x| ≤ C₀ * ‖x - x₀‖ ^ (2 + α)) →
        gradient u x₀ = p + A x₀ ∧ fderiv ℝ (gradient u) x₀ = A) ∧
      ∀ x₀ ∈ V, ∀ x₁ ∈ V, ‖x₀ - x₁‖ < r₀ / 2 →
        ‖fderiv ℝ (gradient u) x₀ - fderiv ℝ (gradient u) x₁‖ ≤ C * C₀ * ‖x₀ - x₁‖ ^ α ∧
        ‖fderiv ℝ (fderiv ℝ u) x₀ - fderiv ℝ (fderiv ℝ u) x₁‖ ≤ C * C₀ * ‖x₀ - x₁‖ ^ α := by
  refine ⟨144, by norm_num, fun V r₀ α C₀ u hV hr₀ hα0 hα1 hC₀ hexp => ?_⟩
  choose! cf pf Af hAf hPf using hexp
  -- gradient at every point of `V`, for any admissible polynomial
  have hgrad : ∀ x₀ ∈ V, ∀ (c : ℝ) (p : E n) (A : (E n) →L[ℝ] (E n)),
      (∀ v w, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ) →
      (∀ x, ‖x - x₀‖ < r₀ → |u x - quadPoly c p A x| ≤ C₀ * ‖x - x₀‖ ^ (2 + α)) →
      HasGradientAt u (p + A x₀) x₀ := fun x₀ _ c p A hA hP =>
    lemQ_hasGradientAt hr₀ hα0 hα1 hC₀ hA hP
  have hgradf : ∀ x ∈ V, gradient u x = pf x + Af x x := fun x hx =>
    (hgrad x hx _ _ _ (hAf x hx) (hPf x hx)).gradient
  -- the Hessian, for any admissible polynomial
  have hhess : ∀ x₀ ∈ V, ∀ (c : ℝ) (p : E n) (A : (E n) →L[ℝ] (E n)),
      (∀ v w, ⟪A v, w⟫_ℝ = ⟪v, A w⟫_ℝ) →
      (∀ x, ‖x - x₀‖ < r₀ → |u x - quadPoly c p A x| ≤ C₀ * ‖x - x₀‖ ^ (2 + α)) →
      HasFDerivAt (gradient u) A x₀ := by
    intro x₀ hx₀ c p A hA hP
    have hg0 : gradient u x₀ = p + A x₀ := (hgrad x₀ hx₀ c p A hA hP).gradient
    obtain ⟨ρ, hρ0, hρV⟩ := Metric.isOpen_iff.1 hV x₀ hx₀
    refine hasFDerivAt_of_remainder_le (K := 18 * C₀) (ρ := min ρ (r₀ / 2))
      (lt_min hρ0 (by positivity)) hα0 fun x hx => ?_
    have hxV : x ∈ V := hρV (mem_ball_iff_norm.2 (hx.trans_le (min_le_left _ _)))
    have hxr : ‖x₀ - x‖ < r₀ / 2 := by
      rw [norm_sub_rev]; exact hx.trans_le (min_le_right _ _)
    rcases eq_or_ne x x₀ with rfl | hne
    · simp
    have hd0 : 0 < ‖x₀ - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
    have := (lemQ_compare hα0 hα1 hC₀ hA (hAf x hxV) hP (hPf x hxV) hd0 hxr).1
    rw [hgradf x hxV, hg0, norm_sub_rev x₀ x] at *
    calc ‖pf x + Af x x - (p + A x₀) - A (x - x₀)‖ = ‖p + A x - (pf x + Af x x)‖ := by
          rw [← norm_neg]; congr 1; rw [map_sub]; abel
      _ ≤ 18 * C₀ * ‖x - x₀‖ * ‖x - x₀‖ ^ α := this
  have hhessf : ∀ x ∈ V, fderiv ℝ (gradient u) x = Af x := fun x hx =>
    (hhess x hx _ _ _ (hAf x hx) (hPf x hx)).fderiv
  -- Hölder bound for the Hessian
  have hhol : ∀ x₀ ∈ V, ∀ x₁ ∈ V, ‖x₀ - x₁‖ < r₀ / 2 →
      ‖fderiv ℝ (gradient u) x₀ - fderiv ℝ (gradient u) x₁‖ ≤ 144 * C₀ * ‖x₀ - x₁‖ ^ α := by
    intro x₀ hx₀ x₁ hx₁ hd
    rcases eq_or_ne x₀ x₁ with rfl | hne
    · simp only [sub_self, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg le_rfl _)
    rw [hhessf x₀ hx₀, hhessf x₁ hx₁]
    exact (lemQ_compare hα0 hα1 hC₀ (hAf x₀ hx₀) (hAf x₁ hx₁) (hPf x₀ hx₀) (hPf x₁ hx₁)
      (norm_pos_iff.2 (sub_ne_zero.2 hne)) hd).2
  -- `C²`
  have hcont : ContinuousOn (fderiv ℝ (gradient u)) V := by
    intro x₀ hx₀
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨ρ, hρ0, hρV⟩ := Metric.isOpen_iff.1 hV x₀ hx₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Tendsto (fun x : E n => 144 * C₀ * ‖x - x₀‖ ^ α) (𝓝 x₀) (𝓝 0) := by
      have hc : Continuous fun x : E n => 144 * C₀ * ‖x - x₀‖ ^ α :=
        continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
          fun _ => Or.inr hα0.le)
      have := hc.tendsto x₀
      rwa [sub_self, norm_zero, Real.zero_rpow hα0.ne', mul_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [ball_mem_nhds x₀ (lt_min hρ0 (half_pos hr₀))] with x hx
    have hx' : ‖x - x₀‖ < min ρ (r₀ / 2) := mem_ball_iff_norm.1 hx
    exact hhol x (hρV (mem_ball_iff_norm.2 (hx'.trans_le (min_le_left _ _)))) x₀ hx₀
      (hx'.trans_le (min_le_right _ _))
  have hH : ContDiffOn ℝ (0 + 1) (gradient u) V :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hV).2
      ⟨fun x hx => (hhess x hx _ _ _ (hAf x hx) (hPf x hx)).differentiableAt.differentiableWithinAt,
        by simp, contDiffOn_zero.2 hcont⟩
  have hD : ContDiffOn ℝ 1 (fderiv ℝ u) V := by
    rw [fderiv_eq_toDual_gradient]
    exact (toDual ℝ (E n)).contDiff.comp_contDiffOn (by simpa using hH)
  have hu2 : ContDiffOn ℝ (1 + 1) u V :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hV).2
      ⟨fun x hx => (hgrad x hx _ _ _ (hAf x hx) (hPf x hx)).differentiableAt.differentiableWithinAt,
        by simp, hD⟩
  refine ⟨by simpa [one_add_one_eq_two] using hu2, fun x₀ hx₀ c p A hA hP =>
    ⟨(hgrad x₀ hx₀ c p A hA hP).gradient, (hhess x₀ hx₀ c p A hA hP).fderiv⟩,
    fun x₀ hx₀ x₁ hx₁ hd => ⟨hhol x₀ hx₀ x₁ hx₁ hd, ?_⟩⟩
  have h := hhol x₀ hx₀ x₁ hx₁ hd
  rwa [show fderiv ℝ (gradient u) x₀ - fderiv ℝ (gradient u) x₁ =
      ((toDual ℝ (E n)).symm.toLinearIsometry.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ u) x₀ - fderiv ℝ (fderiv ℝ u) x₁) by
      rw [ContinuousLinearMap.comp_sub, ← hessian_eq_comp, ← hessian_eq_comp],
    LinearIsometry.norm_toContinuousLinearMap_comp] at h

end MongeAmpere

end
