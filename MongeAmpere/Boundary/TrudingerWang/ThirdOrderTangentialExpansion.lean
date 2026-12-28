/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Geometry.BoundaryCharts
public import MongeAmpere.Boundary.Geometry.TangentialExpansion
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Local analysis at a boundary point

Source: O. Savin, JAMS 2013, Prop. 3.2(3) and Rem. 3.3. Fix `z ∈ ∂Ω` (inner normal `ν = ν(z)` of a
`UniformBoundaryGeometry 1 Ω μ M ν Q`). A function `ψ ≥ 0` on `∂Ω` (later
`ψ(y) = u(y) - u(z) - ⟪p, y - z⟫` for a supporting slope `p`) is assumed to have, at boundary
points, the third-order expansion `ψ(y) = H x x / 2 + G x x x / 6 + O(ε |x|³)`, `x = y - z`.

* `apply_eq_zero_of_tangent`: a functional `Λ` with `F(y) - F(z) - Λ(y - z) = O(|y - z|²)` on
  `Ω̄` and `F(z) ≤ F` on `∂Ω` vanishes on tangent vectors (`⟪v, ν⟫ = 0`); hence
  `Λ x = ⟪x, ν⟫ Λ ν` (`apply_eq_inner_mul`). Used for `Dφ(z) - p` and `Dρ(z)`.
* `exists_min_tangent`: a unit tangent `e` minimizing `H v v` on unit tangent vectors; then
  `H e e ‖v‖² ≤ H v v` and `H e v + H v e = 0` for tangent `v ⊥ e`.
* `le_of_partner` (**cubic cancellation**): `ψ(y) ≤ H x' x' + C₅ |x|⁴ + 9 ε |x|³`, `x'` the
  tangential part of `x`. Proof: the boundary point `ỹ` over `-x'` has `ψ(ỹ) ≥ 0`, and in
  `ψ(y) + ψ(ỹ)` the cubic terms cancel (this is where `ψ ∈ C³` is used, Savin's Rem. 3.3).
* `ge_of_coercive`: if `H v v ≥ a₀ ‖v‖²` on tangent vectors, `ψ(y) ≥ a₀ |x|² / 4 - C |x|³`.
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace MongeAmpere.BoundarySeparation

open MongeAmpere.BoundaryGeometry

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Orthogonal decompositions -/

/-- Pythagoras for an orthogonal pair. -/
theorem norm_add_sq_of_inner_eq_zero {x y : E d} (h : ⟪x, y⟫ = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have := norm_add_sq_eq_norm_sq_add_norm_sq_real h
  rw [sq, sq, sq]; exact this

/-- Tangential part `x - ⟪x, ν⟫ ν` of `x` for a unit `ν`. -/
theorem tangential_spec {ν : E d} (hν : ‖ν‖ = 1) (x : E d) :
    ⟪x - ⟪x, ν⟫ • ν, ν⟫ = 0 ∧ ‖x‖ ^ 2 = ‖x - ⟪x, ν⟫ • ν‖ ^ 2 + ⟪x, ν⟫ ^ 2 := by
  have h1 : ⟪x - ⟪x, ν⟫ • ν, ν⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
  refine ⟨h1, ?_⟩
  have := norm_add_sq_of_inner_eq_zero (x := x - ⟪x, ν⟫ • ν) (y := ⟪x, ν⟫ • ν)
    (by rw [real_inner_smul_right, h1, mul_zero])
  rw [sub_add_cancel, norm_smul, Real.norm_eq_abs, hν, mul_one, sq_abs] at this
  exact this

/-- `‖a e + b ν + w‖² = a² + b² + ‖w‖²` for orthonormal `e, ν` and `w ⊥ e, ν`. -/
theorem norm_sq_orth3 {e ν w : E d} (he : ‖e‖ = 1) (hν : ‖ν‖ = 1) (heν : ⟪e, ν⟫ = 0)
    (hwe : ⟪w, e⟫ = 0) (hwν : ⟪w, ν⟫ = 0) (a b : ℝ) :
    ‖a • e + b • ν + w‖ ^ 2 = a ^ 2 + b ^ 2 + ‖w‖ ^ 2 := by
  have h1 : ⟪a • e + b • ν, w⟫ = 0 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm,
      hwe, real_inner_comm, hwν]; ring
  have h2 : ⟪a • e, b • ν⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, heν]; ring
  rw [norm_add_sq_of_inner_eq_zero h1, norm_add_sq_of_inner_eq_zero h2, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, he, hν, mul_one, mul_one, sq_abs, sq_abs]

/-- Decomposition `x = ⟪e, x⟫ e + ⟪ν, x⟫ ν + x⊥` along orthonormal `e, ν`. -/
theorem decomp_orth3 {e ν : E d} (he : ‖e‖ = 1) (hν : ‖ν‖ = 1) (heν : ⟪e, ν⟫ = 0) (x : E d) :
    ⟪x - ⟪e, x⟫ • e - ⟪ν, x⟫ • ν, e⟫ = 0 ∧ ⟪x - ⟪e, x⟫ • e - ⟪ν, x⟫ • ν, ν⟫ = 0 ∧
      ‖x‖ ^ 2 = ⟪e, x⟫ ^ 2 + ⟪ν, x⟫ ^ 2 + ‖x - ⟪e, x⟫ • e - ⟪ν, x⟫ • ν‖ ^ 2 := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hνν : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
  have hνe : ⟪ν, e⟫ = 0 := by rw [real_inner_comm]; exact heν
  have h1 : ⟪x - ⟪e, x⟫ • e - ⟪ν, x⟫ • ν, e⟫ = 0 := by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hee, hνe,
      real_inner_comm]; ring
  have h2 : ⟪x - ⟪e, x⟫ • e - ⟪ν, x⟫ • ν, ν⟫ = 0 := by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, heν, hνν,
      real_inner_comm ν x]; ring
  refine ⟨h1, h2, ?_⟩
  have := norm_sq_orth3 he hν heν h1 h2 ⟪e, x⟫ ⟪ν, x⟫
  rw [show ⟪e, x⟫ • e + ⟪ν, x⟫ • ν + (x - ⟪e, x⟫ • e - ⟪ν, x⟫ • ν) = x by abel] at this
  exact this

/-! ### Functionals vanishing on the tangent space -/

variable {α : ℝ≥0} {Ω : Set (E d)} {μ M : ℝ} {ν : (E d) → E d}
  {Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ}

/-- **Tangential derivatives vanish at a boundary minimum.** If `F(y) - F(z) - Λ(y - z)` is
`O(‖y - z‖²)` on `Ω̄` and `F(z) ≤ F(y)` for `y ∈ ∂Ω`, then `Λ v = 0` for every tangent `v`. -/
theorem apply_eq_zero_of_tangent (h : UniformBoundaryGeometry α Ω μ M ν Q) {z : E d}
    (hz : z ∈ frontier Ω) {F : (E d) → ℝ} {Λ : (E d) →L[ℝ] ℝ} {C : ℝ}
    (hT : ∀ y ∈ closure Ω, |F y - F z - Λ (y - z)| ≤ C * ‖y - z‖ ^ 2)
    (hmin : ∀ y ∈ frontier Ω, F z ≤ F y) {v : E d} (hv : ⟪v, ν z⟫ = 0) : Λ v = 0 := by
  have hμ := h.μ_pos
  have hν := h.norm_normal z hz
  set K := ‖v‖ ^ 2 * (‖Λ‖ / μ + 2 * |C|) with hK
  have hK0 : 0 ≤ K := by positivity
  have hΛν : |Λ (ν z)| ≤ ‖Λ‖ := by
    have := Λ.le_opNorm (ν z); rwa [hν, mul_one, Real.norm_eq_abs] at this
  -- the one-sided estimate along the boundary curve over `t v`
  have key : ∀ t : ℝ, |t| * ‖v‖ < μ → -(K * t ^ 2) ≤ t * Λ v := by
    intro t ht
    have hx'ν : ⟪t • v, ν z⟫ = 0 := by rw [real_inner_smul_left, hv, mul_zero]
    have hx'μ : ‖t • v‖ < μ := by rw [norm_smul, Real.norm_eq_abs]; exact ht
    obtain ⟨σ, hσ1, hσ2, hfr, -, -⟩ := h.exists_frontier_on_normal_line hz hx'ν hx'μ
    have hyz : z + t • v + σ • ν z - z = t • v + σ • ν z := by abel
    have h1 := hT _ (frontier_subset_closure hfr)
    have h2 := hmin _ hfr
    rw [hyz] at h1
    have hn2 : ‖t • v + σ • ν z‖ ^ 2 = ‖t • v‖ ^ 2 + σ ^ 2 := by
      rw [norm_add_sq_of_inner_eq_zero (by rw [real_inner_smul_right, hx'ν, mul_zero]),
        norm_smul σ (ν z), hν, mul_one, Real.norm_eq_abs σ, sq_abs]
    have htv : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hσ0 : 0 ≤ σ := le_trans (by positivity) hσ1
    have hσμ : σ ≤ t ^ 2 * ‖v‖ ^ 2 / μ := by rwa [← htv]
    have hsmall : t ^ 2 * ‖v‖ ^ 2 ≤ μ ^ 2 := by
      have : (|t| * ‖v‖) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ (by positivity) ht.le 2
      rwa [mul_pow, sq_abs] at this
    have hσ2' : σ ^ 2 ≤ t ^ 2 * ‖v‖ ^ 2 := by
      have hσle : σ ≤ μ := by
        calc σ ≤ t ^ 2 * ‖v‖ ^ 2 / μ := hσμ
          _ ≤ μ ^ 2 / μ := by gcongr
          _ = μ := by field_simp
      have : σ ^ 2 ≤ σ * μ := by nlinarith
      calc σ ^ 2 ≤ σ * μ := this
        _ ≤ t ^ 2 * ‖v‖ ^ 2 / μ * μ := by gcongr
        _ = t ^ 2 * ‖v‖ ^ 2 := by field_simp
    have hΛy : Λ (t • v + σ • ν z) = t * Λ v + σ * Λ (ν z) := by simp
    rw [hΛy, hn2, htv] at h1
    have h3 := (abs_le.1 h1).2
    have h4 : σ * Λ (ν z) ≤ t ^ 2 * ‖v‖ ^ 2 / μ * ‖Λ‖ := by
      calc σ * Λ (ν z) ≤ σ * ‖Λ‖ :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hΛν) hσ0
        _ ≤ t ^ 2 * ‖v‖ ^ 2 / μ * ‖Λ‖ := mul_le_mul_of_nonneg_right hσμ (norm_nonneg _)
    have h5 : C * (t ^ 2 * ‖v‖ ^ 2 + σ ^ 2) ≤ |C| * (2 * (t ^ 2 * ‖v‖ ^ 2)) := by
      calc C * (t ^ 2 * ‖v‖ ^ 2 + σ ^ 2) ≤ |C| * (t ^ 2 * ‖v‖ ^ 2 + σ ^ 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C| * (2 * (t ^ 2 * ‖v‖ ^ 2)) := by gcongr; linarith
    have e : K * t ^ 2 = t ^ 2 * ‖v‖ ^ 2 / μ * ‖Λ‖ + |C| * (2 * (t ^ 2 * ‖v‖ ^ 2)) := by
      rw [hK]; field_simp
    linarith
  by_contra hne
  have ha : 0 < |Λ v| := abs_pos.2 hne
  set t₀ := min (μ / (2 * (‖v‖ + 1))) (|Λ v| / (2 * (K + 1))) with ht₀
  have ht₀0 : 0 < t₀ := lt_min (by positivity) (by positivity)
  have ht₀v : t₀ * ‖v‖ < μ := by
    have : t₀ ≤ μ / (2 * (‖v‖ + 1)) := min_le_left _ _
    calc t₀ * ‖v‖ ≤ μ / (2 * (‖v‖ + 1)) * ‖v‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ < μ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
  have ht₀a : K * t₀ < |Λ v| := by
    have : t₀ ≤ |Λ v| / (2 * (K + 1)) := min_le_right _ _
    calc K * t₀ ≤ K * (|Λ v| / (2 * (K + 1))) := mul_le_mul_of_nonneg_left this hK0
      _ < |Λ v| := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have := key t₀ (by rwa [abs_of_pos ht₀0])
    rw [abs_of_neg hneg] at ht₀a
    nlinarith
  · have := key (-t₀) (by rwa [abs_neg, abs_of_pos ht₀0])
    rw [abs_of_pos hpos] at ht₀a
    nlinarith

/-- A functional vanishing on tangent vectors is a multiple of `⟪·, ν⟫`. -/
theorem apply_eq_inner_mul {ν₀ : E d} (hν : ‖ν₀‖ = 1) {Λ : (E d) →L[ℝ] ℝ}
    (hΛ : ∀ v, ⟪v, ν₀⟫ = 0 → Λ v = 0) (x : E d) : Λ x = ⟪x, ν₀⟫ * Λ ν₀ := by
  have h1 := hΛ _ (tangential_spec hν x).1
  rw [map_sub, map_smul, smul_eq_mul] at h1
  linarith

/-! ### The minimizing tangent direction -/

/-- **Minimizing tangent direction.** For `2 ≤ d`, a unit `ν` and a bilinear form `H`, there is
a unit `e ⊥ ν` with `H e e ‖v‖² ≤ H v v` for `v ⊥ ν` and `H e v + H v e = 0` for `v ⊥ ν, e`. -/
theorem exists_min_tangent (hd : 2 ≤ d) {ν₀ : E d} (hν : ‖ν₀‖ = 1)
    (H : (E d) →L[ℝ] (E d) →L[ℝ] ℝ) :
    ∃ e : E d, ‖e‖ = 1 ∧ ⟪e, ν₀⟫ = 0 ∧ (∀ v, ⟪v, ν₀⟫ = 0 → H e e * ‖v‖ ^ 2 ≤ H v v) ∧
      ∀ v, ⟪v, ν₀⟫ = 0 → ⟪v, e⟫ = 0 → H e v + H v e = 0 := by
  -- a nonzero tangent vector
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ (ℝ ∙ ν₀)ᗮ, w ≠ 0 := by
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun hbot => ?_
    rw [Submodule.orthogonal_eq_bot_iff] at hbot
    have h1 : Module.finrank ℝ (ℝ ∙ ν₀) = 1 :=
      finrank_span_singleton (fun h0 => by rw [h0, norm_zero] at hν; exact zero_ne_one hν)
    rw [hbot, finrank_top, finrank_euclideanSpace_fin] at h1
    omega
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm] at hw
  set S : Set (E d) := sphere 0 1 ∩ {v | ⟪v, ν₀⟫ = 0} with hS
  have hSc : IsCompact S :=
    (isCompact_sphere 0 1).inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hSne : S.Nonempty := by
    refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwn.ne']
    · change ⟪‖w‖⁻¹ • w, ν₀⟫ = 0
      rw [real_inner_smul_left, hw, mul_zero]
  have hcont : ContinuousOn (fun v => H v v) S :=
    (H.continuous₂.comp (continuous_id.prodMk continuous_id)).continuousOn
  obtain ⟨e, ⟨he1, heν⟩, hmin⟩ := hSc.exists_isMinOn hSne hcont
  rw [mem_sphere_zero_iff_norm] at he1
  have heν' : ⟪e, ν₀⟫ = 0 := heν
  have hprop1 : ∀ v, ⟪v, ν₀⟫ = 0 → H e e * ‖v‖ ^ 2 ≤ H v v := by
    intro v hv
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hmem : ‖v‖⁻¹ • v ∈ S := by
      refine ⟨?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
      · change ⟪‖v‖⁻¹ • v, ν₀⟫ = 0
        rw [real_inner_smul_left, hv, mul_zero]
    have h1 : H e e ≤ H (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin hmem
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : ‖v‖⁻¹ * (‖v‖⁻¹ * H v v) * ‖v‖ ^ 2 = H v v := by field_simp
    calc H e e * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * H v v) * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = H v v := h2
  refine ⟨e, he1, heν', hprop1, fun v hv hve => ?_⟩
  set b := H e v + H v e with hb
  set K' := H v v - H e e * ‖v‖ ^ 2 with hK'
  have hK'0 : 0 ≤ K' := by have := hprop1 v hv; rw [hK']; linarith
  have key : ∀ t : ℝ, 0 ≤ t * b + t ^ 2 * K' := by
    intro t
    have hv' : ⟪e + t • v, ν₀⟫ = 0 := by
      rw [inner_add_left, real_inner_smul_left, heν', hv]; ring
    have h1 := hprop1 _ hv'
    have hn : ‖e + t • v‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_of_inner_eq_zero (by rw [real_inner_smul_right, real_inner_comm, hve,
        mul_zero]), he1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [hn] at h1
    have h2 : H (e + t • v) (e + t • v) = H e e + t * (H e v + H v e) + t ^ 2 * H v v := by
      simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h2] at h1
    rw [hb, hK']
    nlinarith
  set D := K' + 2 with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  have h1 := key (-b / D)
  have e2 : -b / D * b + (-b / D) ^ 2 * K' = -(2 * b ^ 2) / D ^ 2 := by
    rw [hD]; field_simp; ring
  rw [e2] at h1
  have h3 : b ^ 2 ≤ 0 := by
    have : -(2 * b ^ 2) / D ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [sq_nonneg b]) (sq_nonneg _)
    have h4 : -(2 * b ^ 2) / D ^ 2 = 0 := le_antisymm this h1
    rw [div_eq_zero_iff] at h4
    rcases h4 with h4 | h4
    · nlinarith
    · exact absurd h4 (pow_ne_zero 2 hD0.ne')
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h3 (sq_nonneg b))

/-! ### Cubic cancellation -/

/-- The constant of `le_of_partner` and `ge_of_coercive`, depending only on the geometry
constants `μ, M` of `UniformBoundaryGeometry 1`. -/
@[expose] noncomputable def sepConst (μ M : ℝ) : ℝ :=
  (M + 3 / 2 * μ⁻¹ * (μ⁻¹ / 2 + M)) + (μ⁻¹ / 2 + M) ^ 2 + μ⁻¹ ^ 2 + (μ⁻¹ / 2 + M) + μ⁻¹

theorem sepConst_nonneg {μ M : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M) : 0 ≤ sepConst μ M := by
  unfold sepConst; positivity

/-- `|G a a a - G b b b| ≤ K₃ (‖a‖² + ‖a‖ ‖b‖ + ‖b‖²) ‖a - b‖` for a trilinear form. -/
theorem abs_cubic_sub_le {G : (E d) →L[ℝ] (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {K₃ : ℝ}
    (hG : ∀ a b c : E d, |G a b c| ≤ K₃ * ‖a‖ * ‖b‖ * ‖c‖) (a b : E d) :
    |G a a a - G b b b| ≤ K₃ * (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) * ‖a - b‖ := by
  have e : G a a a - G b b b = G (a - b) a a + G b (a - b) a + G b b (a - b) := by
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  have h1 := hG (a - b) a a
  have h2 := hG b (a - b) a
  have h3 := hG b b (a - b)
  nlinarith

/-- The boundary point over `-x'` (`x'` the tangential part of `x = y - z`): it lies within
`2 ‖x‖` of `z`, its normal coordinate `σ'` is in `[0, ‖x‖² / μ]`, and `|σ - σ'| ≤ 9 C_T ‖x‖³`
(`C_T` the constant of `abs_inner_sub_tangential_le`, `α = 1`). -/
theorem exists_partner (h : UniformBoundaryGeometry 1 Ω μ M ν Q) {z : E d}
    (hz : z ∈ frontier Ω) {y : E d} (hy : y ∈ frontier Ω) (hyμ : ‖y - z‖ < μ) :
    ∃ y' ∈ frontier Ω, ‖y' - z‖ ≤ 2 * ‖y - z‖ ∧
      y' - z = -(y - z - ⟪y - z, ν z⟫ • ν z) + ⟪y' - z, ν z⟫ • ν z ∧
      0 ≤ ⟪y' - z, ν z⟫ ∧ ⟪y' - z, ν z⟫ ≤ ‖y - z‖ ^ 2 * μ⁻¹ ∧
      |⟪y - z, ν z⟫ - ⟪y' - z, ν z⟫| ≤ 9 * (M + 3 / 2 * μ⁻¹ * (μ⁻¹ / 2 + M)) * ‖y - z‖ ^ 3 := by
  have hμ := h.μ_pos
  have hμ2 := h.μ_le
  have hM := h.M_nonneg
  have hν := h.norm_normal z hz
  obtain ⟨x, hx⟩ : ∃ x, x = y - z := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = ⟪x, ν z⟫ := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = x - σ • ν z := ⟨_, rfl⟩
  rw [← hx] at hyμ ⊢
  rw [← hσ, ← hx']
  obtain ⟨hx'ν, hrs⟩ := tangential_spec hν x
  rw [← hσ, ← hx'] at hx'ν hrs
  have hr0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hr1 : ‖x‖ ≤ 1 := by linarith
  have hsr : ‖x'‖ ≤ ‖x‖ := by
    have : ‖x'‖ ^ 2 ≤ ‖x‖ ^ 2 := by rw [hrs]; nlinarith [sq_nonneg σ]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr0 two_ne_zero).1 this
  set CT := M + 3 / 2 * μ⁻¹ * (μ⁻¹ / 2 + M) with hCT
  have hCT0 : 0 ≤ CT := by positivity
  have hpν : ⟪-x', ν z⟫ = 0 := by rw [inner_neg_left, hx'ν, neg_zero]
  have hpμ : ‖-x'‖ < μ := by rw [norm_neg]; linarith
  obtain ⟨σ', hσ'1, hσ'2, hfr, -, -⟩ := h.exists_frontier_on_normal_line hz hpν hpμ
  rw [norm_neg] at hσ'1 hσ'2
  refine ⟨_, hfr, ?_⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x₂, x₂ = z + -x' + σ' • ν z - z := ⟨_, rfl⟩
  rw [← hx₂]
  have hx₂e : x₂ = -x' + σ' • ν z := by rw [hx₂]; abel
  have hσ'0 : 0 ≤ σ' := le_trans (by positivity) hσ'1
  have hσ'r : σ' ≤ ‖x‖ ^ 2 * μ⁻¹ := by
    calc σ' ≤ ‖x'‖ ^ 2 / μ := hσ'2
      _ ≤ ‖x‖ ^ 2 / μ := by gcongr
      _ = ‖x‖ ^ 2 * μ⁻¹ := div_eq_mul_inv _ _
  have hσ'sq : σ' ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 : ‖x‖ ^ 2 * μ⁻¹ ≤ ‖x‖ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hμ]; nlinarith
    nlinarith
  have hx₂n : ‖x₂‖ ^ 2 = ‖x'‖ ^ 2 + σ' ^ 2 := by
    rw [hx₂e, norm_add_sq_of_inner_eq_zero (by rw [real_inner_smul_right, hpν, mul_zero]),
      norm_neg, norm_smul σ' (ν z), hν, mul_one, Real.norm_eq_abs, sq_abs]
  have hx₂r : ‖x₂‖ ≤ 2 * ‖x‖ := by
    have : ‖x₂‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by rw [hx₂n]; nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
  have hx₂ν : ⟪x₂, ν z⟫ = σ' := by
    rw [hx₂e, inner_add_left, hpν, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
  have hx₂t : x₂ - ⟪x₂, ν z⟫ • ν z = -x' := by rw [hx₂ν, hx₂e]; abel
  have hpow3 : ∀ t : ℝ, t ^ (2 + ((1 : ℝ≥0) : ℝ)) = t ^ 3 := fun t => by
    rw [show (2 : ℝ) + ((1 : ℝ≥0) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have T1 : |σ - Q z x' x' / 2| ≤ CT * ‖x‖ ^ 3 := by
    have := h.abs_inner_sub_tangential_le le_rfl hz hy (by rw [← hx]; exact hr1)
    rw [← hx, ← hσ, ← hx', hpow3] at this
    exact this
  have hx₂1 : ‖x₂‖ ≤ 1 := by linarith
  have T2 : |σ' - Q z x' x' / 2| ≤ CT * ‖x₂‖ ^ 3 := by
    have := h.abs_inner_sub_tangential_le le_rfl hz hfr (by rw [← hx₂]; exact hx₂1)
    rw [← hx₂, hx₂t, hx₂ν, hpow3] at this
    simpa only [map_neg, FunLike.coe_neg, Pi.neg_apply, neg_neg] using this
  have hx₂3 : ‖x₂‖ ^ 3 ≤ 8 * ‖x‖ ^ 3 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hx₂r 3
    nlinarith
  refine ⟨hx₂r, ?_, by rw [hx₂ν]; exact hσ'0, by rw [hx₂ν]; exact hσ'r, ?_⟩
  · rw [hx₂ν]; exact hx₂e
  · rw [hx₂ν]
    have h1 := abs_le.1 T1
    have h2 := abs_le.1 T2
    have h3 : CT * ‖x₂‖ ^ 3 ≤ CT * (8 * ‖x‖ ^ 3) := mul_le_mul_of_nonneg_left hx₂3 hCT0
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Algebra of the cubic cancellation: with `x = x' + σ n`, `x₂ = -x' + σ' n` (`n` unit,
`x' ⊥ n`), the sum of the two quadratic-plus-cubic expansions is `H x' x' + O(‖x‖⁴)`. -/
theorem sum_expansion_le {H : (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hH : ∀ a b : E d, |H a b| ≤ K₂ * ‖a‖ * ‖b‖)
    {G : (E d) →L[ℝ] (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {K₃ : ℝ} (hK₃ : 0 ≤ K₃)
    (hG : ∀ a b c : E d, |G a b c| ≤ K₃ * ‖a‖ * ‖b‖ * ‖c‖) {n x' : E d} (hn : ‖n‖ = 1)
    {σ σ' r Cσ CT m B : ℝ} (hr : ‖x' + σ • n‖ = r) (hsr : ‖x'‖ ≤ r) (hσ0 : 0 ≤ σ)
    (hσle : σ ≤ Cσ * r ^ 2) (hσ'0 : 0 ≤ σ') (hσ'r : σ' ≤ r ^ 2 * m)
    (hx₂r : ‖-x' + σ' • n‖ ≤ 2 * r) (hdiff : |σ - σ'| ≤ 9 * CT * r ^ 3)
    (hB : 9 * CT * K₂ + (Cσ ^ 2 + m ^ 2) * K₂ + (3 * K₃ * Cσ + 7 * K₃ * m) / 6 ≤ B) :
    H (x' + σ • n) (x' + σ • n) / 2 + H (-x' + σ' • n) (-x' + σ' • n) / 2 +
        (G (x' + σ • n) (x' + σ • n) (x' + σ • n) +
          G (-x' + σ' • n) (-x' + σ' • n) (-x' + σ' • n)) / 6 ≤
      H x' x' + B * r ^ 4 := by
  obtain ⟨x, hx⟩ : ∃ x, x = x' + σ • n := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x₂, x₂ = -x' + σ' • n := ⟨_, rfl⟩
  rw [← hx, ← hx₂]
  rw [← hx] at hr
  rw [← hx₂] at hx₂r
  have hr0 : 0 ≤ r := hr ▸ norm_nonneg _
  have hquad : H x x / 2 + H x₂ x₂ / 2 = H x' x' + (σ - σ') / 2 * (H x' n + H n x') +
      (σ ^ 2 + σ' ^ 2) / 2 * H n n := by
    rw [hx, hx₂]
    simp only [map_add, map_smul, map_neg, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_neg,
      Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hHxν : |H x' n + H n x'| ≤ 2 * K₂ * r := by
    have h1 := hH x' n
    have h2 := hH n x'
    rw [hn] at h1 h2
    have h3 : K₂ * ‖x'‖ ≤ K₂ * r := mul_le_mul_of_nonneg_left hsr hK₂
    calc |H x' n + H n x'| ≤ |H x' n| + |H n x'| := abs_add_le _ _
      _ ≤ 2 * K₂ * r := by linarith
  have hHνν : |H n n| ≤ K₂ := by
    have := hH n n; rwa [hn, mul_one, mul_one] at this
  have hq1 : (σ - σ') / 2 * (H x' n + H n x') ≤ 9 * CT * K₂ * r ^ 4 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_div, abs_two]
    calc |σ - σ'| / 2 * |H x' n + H n x'| ≤ 9 * CT * r ^ 3 / 2 * (2 * K₂ * r) :=
          mul_le_mul (by linarith) hHxν (abs_nonneg _) (by linarith [abs_nonneg (σ - σ')])
      _ = 9 * CT * K₂ * r ^ 4 := by ring
  have hq2 : (σ ^ 2 + σ' ^ 2) / 2 * H n n ≤ (Cσ ^ 2 + m ^ 2) * K₂ * r ^ 4 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (σ ^ 2 + σ' ^ 2) / 2)]
    have h1 : σ ^ 2 ≤ Cσ ^ 2 * r ^ 4 :=
      calc σ ^ 2 ≤ (Cσ * r ^ 2) ^ 2 := pow_le_pow_left₀ hσ0 hσle 2
        _ = Cσ ^ 2 * r ^ 4 := by ring
    have h2 : σ' ^ 2 ≤ m ^ 2 * r ^ 4 :=
      calc σ' ^ 2 ≤ (r ^ 2 * m) ^ 2 := pow_le_pow_left₀ hσ'0 hσ'r 2
        _ = m ^ 2 * r ^ 4 := by ring
    have h3 : (σ ^ 2 + σ' ^ 2) / 2 ≤ (Cσ ^ 2 + m ^ 2) * r ^ 4 := by
      have : 0 ≤ σ ^ 2 + σ' ^ 2 := by positivity
      linarith
    calc (σ ^ 2 + σ' ^ 2) / 2 * |H n n| ≤ (σ ^ 2 + σ' ^ 2) / 2 * K₂ := by gcongr
      _ ≤ (Cσ ^ 2 + m ^ 2) * r ^ 4 * K₂ := mul_le_mul_of_nonneg_right h3 hK₂
      _ = (Cσ ^ 2 + m ^ 2) * K₂ * r ^ 4 := by ring
  have hc1 : G x x x - G x' x' x' ≤ 3 * K₃ * Cσ * r ^ 4 := by
    refine (le_abs_self _).trans ((abs_cubic_sub_le hG x x').trans ?_)
    rw [hr, show x - x' = σ • n by rw [hx]; abel, norm_smul, hn, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hσ0]
    have h1 : r ^ 2 + r * ‖x'‖ + ‖x'‖ ^ 2 ≤ 3 * r ^ 2 := by nlinarith [norm_nonneg x']
    calc K₃ * (r ^ 2 + r * ‖x'‖ + ‖x'‖ ^ 2) * σ ≤ K₃ * (3 * r ^ 2) * (Cσ * r ^ 2) := by
          gcongr
      _ = 3 * K₃ * Cσ * r ^ 4 := by ring
  have hc2 : G x₂ x₂ x₂ - G (-x') (-x') (-x') ≤ 7 * K₃ * m * r ^ 4 := by
    refine (le_abs_self _).trans ((abs_cubic_sub_le hG x₂ (-x')).trans ?_)
    rw [norm_neg, show x₂ - -x' = σ' • n by rw [hx₂]; abel, norm_smul, hn, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hσ'0]
    have h1 : ‖x₂‖ ^ 2 + ‖x₂‖ * ‖x'‖ + ‖x'‖ ^ 2 ≤ 7 * r ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hx₂r 2
      nlinarith [norm_nonneg x₂, norm_nonneg x']
    calc K₃ * (‖x₂‖ ^ 2 + ‖x₂‖ * ‖x'‖ + ‖x'‖ ^ 2) * σ' ≤ K₃ * (7 * r ^ 2) * (r ^ 2 * m) := by
          gcongr
      _ = 7 * K₃ * m * r ^ 4 := by ring
  have hneg : G (-x') (-x') (-x') = -G x' x' x' := by
    simp only [map_neg, FunLike.coe_neg, Pi.neg_apply, neg_neg]
  rw [hneg] at hc2
  have hr4 : 0 ≤ r ^ 4 := by positivity
  have hfin := mul_le_mul_of_nonneg_right hB hr4
  linarith

/-- **Cubic cancellation** (Savin, Prop. 3.2(3) and Rem. 3.3, quantitative). Let `ψ ≥ 0` on
`∂Ω` have the expansion `|ψ y - H x x / 2 - G x x x / 6| ≤ ε ‖x‖³` (`x = y - z`, `‖x‖ ≤ δ`) at
boundary points. Then for `y ∈ ∂Ω` with `‖y - z‖ < μ`, `2 ‖y - z‖ ≤ δ`,
`ψ y ≤ H x' x' + 16 (K₂ + K₃) C ‖x‖⁴ + 9 ε ‖x‖³`, `x'` the tangential part of `x`: the boundary
point over `-x'` has `ψ ≥ 0`, and the cubic terms cancel in the sum of the two expansions. -/
theorem le_of_partner (h : UniformBoundaryGeometry 1 Ω μ M ν Q) {z : E d}
    (hz : z ∈ frontier Ω) {ψ : (E d) → ℝ} (hψ0 : ∀ y ∈ frontier Ω, 0 ≤ ψ y)
    {H : (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hH : ∀ a b : E d, |H a b| ≤ K₂ * ‖a‖ * ‖b‖)
    {G : (E d) →L[ℝ] (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {K₃ : ℝ} (hK₃ : 0 ≤ K₃)
    (hG : ∀ a b c : E d, |G a b c| ≤ K₃ * ‖a‖ * ‖b‖ * ‖c‖) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hexp : ∀ y ∈ frontier Ω, ‖y - z‖ ≤ δ →
      |ψ y - H (y - z) (y - z) / 2 - G (y - z) (y - z) (y - z) / 6| ≤ ε * ‖y - z‖ ^ 3)
    {y : E d} (hy : y ∈ frontier Ω) (hyμ : ‖y - z‖ < μ) (hyδ : 2 * ‖y - z‖ ≤ δ) :
    ψ y ≤ H (y - z - ⟪y - z, ν z⟫ • ν z) (y - z - ⟪y - z, ν z⟫ • ν z) +
      16 * (K₂ + K₃) * sepConst μ M * ‖y - z‖ ^ 4 + 9 * ε * ‖y - z‖ ^ 3 := by
  have hμ := h.μ_pos
  have hμ2 := h.μ_le
  have hM := h.M_nonneg
  have hν := h.norm_normal z hz
  obtain ⟨y', hfr, hx₂r, hx₂e, hσ'0, hσ'r, hdiff⟩ := exists_partner h hz hy hyμ
  have hr1 : ‖y - z‖ ≤ 1 := by linarith
  obtain ⟨hσ0, hσle⟩ := h.inner_le_sq hz hy hr1
  obtain ⟨hx'ν, hrs⟩ := tangential_spec hν (y - z)
  have hsr : ‖y - z - ⟪y - z, ν z⟫ • ν z‖ ≤ ‖y - z‖ := by
    have : ‖y - z - ⟪y - z, ν z⟫ • ν z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
      rw [hrs]; nlinarith [sq_nonneg ⟪y - z, ν z⟫]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  have hxe : y - z = (y - z - ⟪y - z, ν z⟫ • ν z) + ⟪y - z, ν z⟫ • ν z := by abel
  have E1 := hexp y hy (by linarith [norm_nonneg (y - z)])
  have E2 := hexp y' hfr (by linarith)
  have hψ' := hψ0 y' hfr
  have hx₂3 : ‖y' - z‖ ^ 3 ≤ 8 * ‖y - z‖ ^ 3 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hx₂r 3
    nlinarith
  have hE2 : ε * ‖y' - z‖ ^ 3 ≤ ε * (8 * ‖y - z‖ ^ 3) := mul_le_mul_of_nonneg_left hx₂3 hε
  have hB : 9 * (M + 3 / 2 * μ⁻¹ * (μ⁻¹ / 2 + M)) * K₂ +
      ((μ⁻¹ / 2 + M) ^ 2 + μ⁻¹ ^ 2) * K₂ +
      (3 * K₃ * (μ⁻¹ / 2 + M) + 7 * K₃ * μ⁻¹) / 6 ≤ 16 * (K₂ + K₃) * sepConst μ M := by
    unfold sepConst
    have hμi : 0 ≤ μ⁻¹ := by positivity
    have hCT0 : 0 ≤ M + 3 / 2 * μ⁻¹ * (μ⁻¹ / 2 + M) := by positivity
    have hCσ0 : 0 ≤ μ⁻¹ / 2 + M := by positivity
    nlinarith [mul_nonneg hK₂ hCT0, mul_nonneg hK₃ hCT0, mul_nonneg hK₂ hCσ0,
      mul_nonneg hK₃ hCσ0, mul_nonneg hK₂ hμi, mul_nonneg hK₃ hμi,
      mul_nonneg hK₂ (sq_nonneg (μ⁻¹ / 2 + M)), mul_nonneg hK₃ (sq_nonneg (μ⁻¹ / 2 + M)),
      mul_nonneg hK₂ (sq_nonneg μ⁻¹), mul_nonneg hK₃ (sq_nonneg μ⁻¹)]
  have hsum := sum_expansion_le hK₂ hH hK₃ hG hν (x' := y - z - ⟪y - z, ν z⟫ • ν z)
    (r := ‖y - z‖) (by rw [← hxe]) hsr hσ0 hσle hσ'0 hσ'r (by rw [← hx₂e]; exact hx₂r) hdiff hB
  rw [← hxe, ← hx₂e] at hsum
  have h1 := (abs_le.1 E1).2
  have h2 := (abs_le.1 E2).2
  linarith

/-- Algebra of `ge_of_coercive`. -/
theorem coercive_algebra {H : (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hH : ∀ a b : E d, |H a b| ≤ K₂ * ‖a‖ * ‖b‖)
    {G : (E d) →L[ℝ] (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {K₃ : ℝ}
    (hG : ∀ a b c : E d, |G a b c| ≤ K₃ * ‖a‖ * ‖b‖ * ‖c‖) {n x' : E d} (hn : ‖n‖ = 1)
    {σ r Cσ a₀ : ℝ} (hr : ‖x' + σ • n‖ = r) (hrs : r ^ 2 = ‖x'‖ ^ 2 + σ ^ 2) (hσ0 : 0 ≤ σ)
    (hσle : σ ≤ Cσ * r ^ 2) (hr1 : r ≤ 1) (hyC : Cσ ^ 2 * r ^ 2 ≤ 1 / 2) (hCσ0 : 0 ≤ Cσ)
    (ha₀ : 0 ≤ a₀) (hcoer : a₀ * ‖x'‖ ^ 2 ≤ H x' x') :
    a₀ / 4 * r ^ 2 - (K₂ * (Cσ + Cσ ^ 2) + K₃) * r ^ 3 ≤
      H (x' + σ • n) (x' + σ • n) / 2 + G (x' + σ • n) (x' + σ • n) (x' + σ • n) / 6 := by
  obtain ⟨x, hx⟩ : ∃ x, x = x' + σ • n := ⟨_, rfl⟩
  rw [← hx]
  rw [← hx] at hr
  have hr0 : 0 ≤ r := hr ▸ norm_nonneg _
  have hquad : H x x = H x' x' + σ * (H x' n + H n x') + σ ^ 2 * H n n := by
    rw [hx]
    simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hsr : ‖x'‖ ≤ r := by
    have : ‖x'‖ ^ 2 ≤ r ^ 2 := by rw [hrs]; nlinarith [sq_nonneg σ]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr0 two_ne_zero).1 this
  have hσ2 : σ ^ 2 ≤ Cσ ^ 2 * r ^ 4 :=
    calc σ ^ 2 ≤ (Cσ * r ^ 2) ^ 2 := pow_le_pow_left₀ hσ0 hσle 2
      _ = Cσ ^ 2 * r ^ 4 := by ring
  have hs2 : r ^ 2 / 2 ≤ ‖x'‖ ^ 2 := by
    have : Cσ ^ 2 * r ^ 4 ≤ r ^ 2 / 2 := by nlinarith [sq_nonneg r]
    linarith
  have h1 : a₀ / 4 * r ^ 2 ≤ H x' x' / 2 := by nlinarith
  have h2 : |σ * (H x' n + H n x')| ≤ 2 * K₂ * Cσ * r ^ 3 := by
    have ha := hH x' n
    have hb := hH n x'
    rw [hn] at ha hb
    have hc : |H x' n + H n x'| ≤ 2 * K₂ * r := by
      have h3 : K₂ * ‖x'‖ ≤ K₂ * r := mul_le_mul_of_nonneg_left hsr hK₂
      calc |H x' n + H n x'| ≤ |H x' n| + |H n x'| := abs_add_le _ _
        _ ≤ 2 * K₂ * r := by linarith
    rw [abs_mul, abs_of_nonneg hσ0]
    calc σ * |H x' n + H n x'| ≤ (Cσ * r ^ 2) * (2 * K₂ * r) :=
          mul_le_mul hσle hc (abs_nonneg _) (by positivity)
      _ = 2 * K₂ * Cσ * r ^ 3 := by ring
  have h3 : |σ ^ 2 * H n n| ≤ K₂ * Cσ ^ 2 * r ^ 3 := by
    have ha := hH n n
    rw [hn, mul_one, mul_one] at ha
    rw [abs_mul, abs_of_nonneg (sq_nonneg σ)]
    have hr43 : r ^ 4 ≤ r ^ 3 := pow_le_pow_of_le_one hr0 hr1 (by norm_num)
    calc σ ^ 2 * |H n n| ≤ (Cσ ^ 2 * r ^ 4) * K₂ :=
          mul_le_mul hσ2 ha (abs_nonneg _) (by positivity)
      _ ≤ (Cσ ^ 2 * r ^ 3) * K₂ := by gcongr
      _ = K₂ * Cσ ^ 2 * r ^ 3 := by ring
  have h4 : |G x x x| ≤ K₃ * r ^ 3 := by
    have := hG x x x
    rw [hr] at this
    calc |G x x x| ≤ K₃ * r * r * r := this
      _ = K₃ * r ^ 3 := by ring
  have h2' := (abs_le.1 h2).1
  have h3' := (abs_le.1 h3).1
  have h4' := (abs_le.1 h4).1
  have hK₃ : 0 ≤ K₃ * r ^ 3 := (abs_nonneg _).trans h4
  rw [hquad]
  have hK₂Cσ : 0 ≤ K₂ * Cσ ^ 2 * r ^ 3 := by positivity
  linarith

/-- **Lower bound from tangential coercivity.** If `H v v ≥ a₀ ‖v‖²` for tangent `v`, then at
boundary points `ψ y ≥ a₀ ‖x‖² / 4 - (K₂ (C_σ + C_σ²) + K₃ + ε) ‖x‖³` (`x = y - z`,
`C_σ = μ⁻¹/2 + M`, `‖x‖ ≤ min δ 1`, `C_σ² ‖x‖² ≤ 1/2`). -/
theorem ge_of_coercive (h : UniformBoundaryGeometry 1 Ω μ M ν Q) {z : E d}
    (hz : z ∈ frontier Ω) {ψ : (E d) → ℝ}
    {H : (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {K₂ : ℝ} (hK₂ : 0 ≤ K₂)
    (hH : ∀ a b : E d, |H a b| ≤ K₂ * ‖a‖ * ‖b‖)
    {G : (E d) →L[ℝ] (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {K₃ : ℝ}
    (hG : ∀ a b c : E d, |G a b c| ≤ K₃ * ‖a‖ * ‖b‖ * ‖c‖) {ε δ : ℝ}
    (hexp : ∀ y ∈ frontier Ω, ‖y - z‖ ≤ δ →
      |ψ y - H (y - z) (y - z) / 2 - G (y - z) (y - z) (y - z) / 6| ≤ ε * ‖y - z‖ ^ 3)
    {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (hcoer : ∀ v, ⟪v, ν z⟫ = 0 → a₀ * ‖v‖ ^ 2 ≤ H v v)
    {y : E d} (hy : y ∈ frontier Ω) (hyδ : ‖y - z‖ ≤ δ) (hy1 : ‖y - z‖ ≤ 1)
    (hyC : (μ⁻¹ / 2 + M) ^ 2 * ‖y - z‖ ^ 2 ≤ 1 / 2) :
    a₀ / 4 * ‖y - z‖ ^ 2 -
        (K₂ * ((μ⁻¹ / 2 + M) + (μ⁻¹ / 2 + M) ^ 2) + K₃ + ε) * ‖y - z‖ ^ 3 ≤ ψ y := by
  have hμ := h.μ_pos
  have hM := h.M_nonneg
  have hν := h.norm_normal z hz
  obtain ⟨hσ0, hσle⟩ := h.inner_le_sq hz hy hy1
  obtain ⟨hx'ν, hrs⟩ := tangential_spec hν (y - z)
  have E1 := hexp y hy hyδ
  have hxe : y - z = (y - z - ⟪y - z, ν z⟫ • ν z) + ⟪y - z, ν z⟫ • ν z := by abel
  have key := coercive_algebra hK₂ hH hG hν (x' := y - z - ⟪y - z, ν z⟫ • ν z)
    (σ := ⟪y - z, ν z⟫) (r := ‖y - z‖) (by rw [← hxe]) hrs hσ0 hσle hy1 hyC (by positivity)
    ha₀ (hcoer _ hx'ν)
  rw [← hxe] at key
  have hε : 0 ≤ ε * ‖y - z‖ ^ 3 := (abs_nonneg _).trans E1
  have h1 := (abs_le.1 E1).1
  linarith

end MongeAmpere.BoundarySeparation

end
