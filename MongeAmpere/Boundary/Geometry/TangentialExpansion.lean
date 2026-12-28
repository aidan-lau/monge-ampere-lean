/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Geometry.BoundaryCharts

/-!
# Tangential `C^{2,α}` expansions on `∂Ω`

For `x₀, x ∈ ∂Ω` with `v = x - x₀`, `‖v‖ ≤ 1`, normal coordinate `t = ⟪v, ν x₀⟫` and tangential
part `v' = v - t ν x₀` (in [S]'s coordinates: `x_n = t`, `x' = v'`):

* `inner_le_sq`: `0 ≤ t ≤ (μ⁻¹/2 + M) ‖v‖²`;
* `abs_inner_sub_tangential_le`: `|t - Q x₀ v' v' / 2| ≤ C_∂ ‖v‖^{2+α}` with
  `C_∂ = M + 3/2 μ⁻¹ (μ⁻¹/2 + M)` ([S] Thm 7.1 hypothesis `|x_n - q(x')| ≤ M |x|^{2+α}`);
* `abs_trace_sub_le`: for `φ` with `‖φ‖_{C^{2,α}(U)} ≤ K` on an open `U ⊇ Ω̄`,
  `|φ x - φ x₀ - Dφ(x₀) v' - (D²φ(x₀)(v', v') + Dφ(x₀)(ν x₀) Q x₀ v' v') / 2| ≤ C_φ ‖v‖^{2+α}`
  with `C_φ = K/2 + K C_∂ + 3/2 K (μ⁻¹/2 + M)` ([S] Thm 7.1 hypothesis
  `|u - p| ≤ M |x|^{2+α}` on `∂Ω` after subtracting the tangent plane of the data).

All constants are explicit in `μ, M, K`, hence uniform over `x₀ ∈ ∂Ω`.
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace MongeAmpere.BoundaryGeometry

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

namespace UniformBoundaryGeometry

variable {α : ℝ≥0} {Ω : Set (E d)} {μ M : ℝ} {ν : (E d) → E d}
  {Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {x₀ x : E d}

/-- `|Q x₀ v v| ≤ μ⁻¹ ‖v‖²`. -/
theorem abs_quadForm_le (h : UniformBoundaryGeometry α Ω μ M ν Q) (hx₀ : x₀ ∈ frontier Ω)
    (v : E d) : |Q x₀ v v| ≤ μ⁻¹ * ‖v‖ ^ 2 := by
  have hop := (Q x₀).le_opNorm₂ v v
  rw [Real.norm_eq_abs] at hop
  refine hop.trans ?_
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (h.norm_quadForm_le x₀ hx₀) (sq_nonneg _)

/-- On `∂Ω`, the normal coordinate is quadratically small: `0 ≤ t ≤ (μ⁻¹/2 + M) ‖v‖²`. -/
theorem inner_le_sq (h : UniformBoundaryGeometry α Ω μ M ν Q) (hx₀ : x₀ ∈ frontier Ω)
    (hx : x ∈ frontier Ω) (hxx : ‖x - x₀‖ ≤ 1) :
    0 ≤ ⟪x - x₀, ν x₀⟫ ∧ ⟪x - x₀, ν x₀⟫ ≤ (μ⁻¹ / 2 + M) * ‖x - x₀‖ ^ 2 := by
  refine ⟨h.inner_nonneg hx₀ (frontier_subset_closure hx), ?_⟩
  have h1 := (abs_le.1 (h.expansion x₀ hx₀ x hx)).2
  have h2 := (abs_le.1 (h.abs_quadForm_le hx₀ (x - x₀))).2
  have h3 : ‖x - x₀‖ ^ (2 + (α : ℝ)) ≤ ‖x - x₀‖ ^ 2 :=
    rpow_two_add_le_sq (norm_nonneg _) hxx α.coe_nonneg
  have h4 : M * ‖x - x₀‖ ^ (2 + (α : ℝ)) ≤ M * ‖x - x₀‖ ^ 2 :=
    mul_le_mul_of_nonneg_left h3 h.M_nonneg
  nlinarith

/-- **Tangential expansion of `∂Ω`** ([S] Thm 7.1: `|x_n - q(x')| ≤ C |x|^{2+α}` on `∂Ω`). -/
theorem abs_inner_sub_tangential_le (h : UniformBoundaryGeometry α Ω μ M ν Q) (hα1 : α ≤ 1)
    (hx₀ : x₀ ∈ frontier Ω) (hx : x ∈ frontier Ω) (hxx : ‖x - x₀‖ ≤ 1) :
    |⟪x - x₀, ν x₀⟫ - Q x₀ (x - x₀ - ⟪x - x₀, ν x₀⟫ • ν x₀)
        (x - x₀ - ⟪x - x₀, ν x₀⟫ • ν x₀) / 2| ≤
      (M + 3 / 2 * μ⁻¹ * (μ⁻¹ / 2 + M)) * ‖x - x₀‖ ^ (2 + (α : ℝ)) := by
  obtain ⟨ht0, htle⟩ := h.inner_le_sq hx₀ hx hxx
  have hexp := h.expansion x₀ hx₀ x hx
  obtain ⟨v, hv⟩ : ∃ v, v = x - x₀ := ⟨_, rfl⟩
  rw [← hv] at ht0 htle hexp hxx ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪v, ν x₀⟫ := ⟨_, rfl⟩
  rw [← ht] at ht0 htle hexp ⊢
  have hν := h.norm_normal x₀ hx₀
  have hμ := h.μ_pos
  have htv : |t| ≤ ‖v‖ := by
    have := abs_real_inner_le_norm v (ν x₀)
    rwa [hν, mul_one, ← ht] at this
  have hdec : v = (v - t • ν x₀) + t • ν x₀ := by abel
  have hbil := abs_bilin_sub_le (Q x₀) hdec hν htv
  have hQn := h.norm_quadForm_le x₀ hx₀
  have hpow3 := pow_three_le_rpow_two_add (norm_nonneg v) hxx α.coe_nonneg hα1
  set K := μ⁻¹ / 2 + M with hK
  have hK0 : 0 ≤ K := by have := h.M_nonneg; positivity
  have hb : 3 * ‖Q x₀‖ * ‖v‖ * |t| ≤ 3 * μ⁻¹ * K * ‖v‖ ^ (2 + (α : ℝ)) := by
    rw [abs_of_nonneg ht0]
    calc 3 * ‖Q x₀‖ * ‖v‖ * t ≤ 3 * μ⁻¹ * ‖v‖ * (K * ‖v‖ ^ 2) := by
          have := norm_nonneg (Q x₀)
          gcongr
      _ = 3 * μ⁻¹ * K * ‖v‖ ^ 3 := by ring
      _ ≤ 3 * μ⁻¹ * K * ‖v‖ ^ (2 + (α : ℝ)) := by gcongr
  have e : t - Q x₀ (v - t • ν x₀) (v - t • ν x₀) / 2 =
      (t - Q x₀ v v / 2) + (Q x₀ v v - Q x₀ (v - t • ν x₀) (v - t • ν x₀)) / 2 := by ring
  rw [e]
  calc |(t - Q x₀ v v / 2) + (Q x₀ v v - Q x₀ (v - t • ν x₀) (v - t • ν x₀)) / 2|
      ≤ |t - Q x₀ v v / 2| + |Q x₀ v v - Q x₀ (v - t • ν x₀) (v - t • ν x₀)| / 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_div, abs_two]
    _ ≤ M * ‖v‖ ^ (2 + (α : ℝ)) + 3 * μ⁻¹ * K * ‖v‖ ^ (2 + (α : ℝ)) / 2 := by
        gcongr
        exact hbil.trans hb
    _ = (M + 3 / 2 * μ⁻¹ * K) * ‖v‖ ^ (2 + (α : ℝ)) := by ring

/-- **Expansion of boundary data on `∂Ω`** ([S] Thm 7.1 hypothesis on `u|_{∂Ω}`): for `φ` with
`‖φ‖_{C^{2,α}(U)} ≤ K` on an open `U ⊇ Ω̄`, after subtracting the tangent plane `Dφ(x₀) v'` the
trace of `φ` is the quadratic `(D²φ(x₀)(v', v') + Dφ(x₀)(ν) Q(v', v')) / 2` in the tangential
variable `v'` up to `C ‖v‖^{2+α}`. -/
theorem abs_trace_sub_le (h : UniformBoundaryGeometry α Ω μ M ν Q) (hα1 : α ≤ 1)
    {U : Set (E d)} (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {φ : (E d) → ℝ} {K : ℝ≥0}
    (hφ : HolderNormLE 2 α U φ K) (hx₀ : x₀ ∈ frontier Ω) (hx : x ∈ frontier Ω)
    (hxx : ‖x - x₀‖ ≤ 1) :
    |φ x - φ x₀ - fderiv ℝ φ x₀ (x - x₀ - ⟪x - x₀, ν x₀⟫ • ν x₀) -
        (fderiv ℝ (fderiv ℝ φ) x₀ (x - x₀ - ⟪x - x₀, ν x₀⟫ • ν x₀)
            (x - x₀ - ⟪x - x₀, ν x₀⟫ • ν x₀) +
          fderiv ℝ φ x₀ (ν x₀) * Q x₀ (x - x₀ - ⟪x - x₀, ν x₀⟫ • ν x₀)
            (x - x₀ - ⟪x - x₀, ν x₀⟫ • ν x₀)) / 2| ≤
      (K / 2 + K * (M + 3 / 2 * μ⁻¹ * (μ⁻¹ / 2 + M)) + 3 / 2 * K * (μ⁻¹ / 2 + M)) *
        ‖x - x₀‖ ^ (2 + (α : ℝ)) := by
  have htan := h.abs_inner_sub_tangential_le hα1 hx₀ hx hxx
  obtain ⟨ht0, htle⟩ := h.inner_le_sq hx₀ hx hxx
  have hx₀c := frontier_subset_closure hx₀
  have hxc := frontier_subset_closure hx
  have hcconv : Convex ℝ (closure Ω) := h.convex.closure
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, x₀ + s • (x - x₀) ∈ U := fun s hs =>
    hΩU (hcconv.add_smul_mem hx₀c (by rwa [add_sub_cancel]) hs)
  have hT := abs_taylor_two_le_of_holderNormLE hU hφ hseg
  rw [add_sub_cancel] at hT
  have hpn := norm_fderiv_le_of_holderNormLE hφ (hΩU hx₀c)
  have hAn := norm_fderiv_fderiv_le_of_holderNormLE hφ (hΩU hx₀c)
  obtain ⟨v, hv⟩ : ∃ v, v = x - x₀ := ⟨_, rfl⟩
  rw [← hv] at htan ht0 htle hxx hT ⊢
  obtain ⟨t, ht⟩ : ∃ t, t = ⟪v, ν x₀⟫ := ⟨_, rfl⟩
  rw [← ht] at htan ht0 htle ⊢
  obtain ⟨v', hv'⟩ : ∃ v', v' = v - t • ν x₀ := ⟨_, rfl⟩
  rw [← hv'] at htan ⊢
  have hν := h.norm_normal x₀ hx₀
  have hμ := h.μ_pos
  have hdec : v = v' + t • ν x₀ := by rw [hv']; abel
  have htv : |t| ≤ ‖v‖ := by
    have := abs_real_inner_le_norm v (ν x₀)
    rwa [hν, mul_one, ← ht] at this
  set p := fderiv ℝ φ x₀ with hp
  set A := fderiv ℝ (fderiv ℝ φ) x₀ with hA
  have hpv : p v = p v' + t * p (ν x₀) := by
    rw [hdec, map_add, map_smul, smul_eq_mul]
  have hbil := abs_bilin_sub_le A hdec hν htv
  have hpν : |p (ν x₀)| ≤ K := by
    have := p.le_opNorm (ν x₀)
    rw [hν, mul_one, Real.norm_eq_abs] at this
    exact this.trans hpn
  have hpow3 := pow_three_le_rpow_two_add (norm_nonneg v) hxx α.coe_nonneg hα1
  set Kt := μ⁻¹ / 2 + M with hKt
  set Cb := M + 3 / 2 * μ⁻¹ * Kt with hCb
  set r := ‖v‖ ^ (2 + (α : ℝ)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hKt0 : 0 ≤ Kt := by have := h.M_nonneg; positivity
  have hAb : 3 * ‖A‖ * ‖v‖ * |t| ≤ 3 * K * Kt * r := by
    rw [abs_of_nonneg ht0]
    calc 3 * ‖A‖ * ‖v‖ * t ≤ 3 * K * ‖v‖ * (Kt * ‖v‖ ^ 2) := by
          have := norm_nonneg A
          gcongr
      _ = 3 * K * Kt * ‖v‖ ^ 3 := by ring
      _ ≤ 3 * K * Kt * r := by gcongr
  have e : φ x - φ x₀ - p v' - (A v' v' + p (ν x₀) * Q x₀ v' v') / 2 =
      (φ x - φ x₀ - p v - A v v / 2) + p (ν x₀) * (t - Q x₀ v' v' / 2) +
        (A v v - A v' v') / 2 := by
    rw [hpv]; ring
  rw [e]
  have h1 : |p (ν x₀) * (t - Q x₀ v' v' / 2)| ≤ K * (Cb * r) := by
    rw [abs_mul]
    exact mul_le_mul hpν htan (abs_nonneg _) K.coe_nonneg
  have h2 : |(A v v - A v' v') / 2| ≤ 3 * K * Kt * r / 2 := by
    rw [abs_div, abs_two]
    exact div_le_div_of_nonneg_right (hbil.trans hAb) (by norm_num)
  calc |(φ x - φ x₀ - p v - A v v / 2) + p (ν x₀) * (t - Q x₀ v' v' / 2) +
        (A v v - A v' v') / 2|
      ≤ |φ x - φ x₀ - p v - A v v / 2| + |p (ν x₀) * (t - Q x₀ v' v' / 2)| +
          |(A v v - A v' v') / 2| := abs_add_three _ _ _
    _ ≤ K * r / 2 + K * (Cb * r) + 3 * K * Kt * r / 2 := by gcongr
    _ = (K / 2 + K * Cb + 3 / 2 * K * Kt) * r := by ring

end UniformBoundaryGeometry

end MongeAmpere.BoundaryGeometry

end
