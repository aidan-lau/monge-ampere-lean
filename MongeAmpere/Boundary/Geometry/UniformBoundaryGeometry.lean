/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Geometry.HolderTaylorExpansion
public import MongeAmpere.Convex.UniformlyConvexDomain
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Uniform boundary geometry of a `C^{2,α}` uniformly convex domain

`UniformBoundaryGeometry α Ω μ M ν Q` bundles the facts about `∂Ω` used by Savin's boundary
theory ([S] (3.1), (7.1)–(7.2)), with constants uniform over the boundary point `x₀ ∈ ∂Ω`:

* `ν x₀` is the inner unit normal, `Q x₀` the second fundamental form (a bilinear form);
* interior ball: `B_μ(x₀ + μ ν x₀) ⊆ Ω`;
* global quadratic separation of `Ω̄` from the tangent plane:
  `μ ‖x - x₀‖² ≤ ⟪x - x₀, ν x₀⟫` for `x ∈ Ω̄` (so `Ω ⊆ {⟪x - x₀, ν⟫ > 0} ∩ B_{1/μ}(x₀)`);
* `μ ‖v‖² ≤ Q x₀ v v` and `‖Q x₀‖ ≤ μ⁻¹`;
* `C^{2,α}` expansion of `∂Ω`: `|⟪x - x₀, ν x₀⟫ - Q x₀ (x - x₀) (x - x₀) / 2| ≤ M ‖x - x₀‖^{2+α}`
  for `x ∈ ∂Ω`;
* the normal is Lipschitz on `∂Ω` with constant `M`.

Main result: `IsUniformlyConvexDomain.exists_uniformBoundaryGeometry`. The construction takes
`ν = -∇ρ / |∇ρ|`, `Q = D²ρ / |∇ρ|` for the defining function `ρ`, the uniform constants from
compactness of `∂Ω` and the Taylor bounds of `Boundary/Geometry/HolderTaylorExpansion.lean`. No
implicit function theorem is needed; the graph description of `∂Ω` near `x₀` is in
`Boundary/Geometry/BoundaryCharts.lean`.
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace MongeAmpere.BoundaryGeometry

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- Uniform boundary geometry of `Ω`: inner normal `ν`, second fundamental form `Q`, interior
ball radius and separation constant `μ`, and expansion constant `M`, uniform over `∂Ω`. -/
structure UniformBoundaryGeometry (α : ℝ≥0) (Ω : Set (E d)) (μ M : ℝ) (ν : (E d) → E d)
    (Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ) : Prop where
  isOpen : IsOpen Ω
  convex : Convex ℝ Ω
  μ_pos : 0 < μ
  μ_le : μ ≤ 1 / 2
  M_nonneg : 0 ≤ M
  norm_normal : ∀ x₀ ∈ frontier Ω, ‖ν x₀‖ = 1
  ball_subset : ∀ x₀ ∈ frontier Ω, ball (x₀ + μ • ν x₀) μ ⊆ Ω
  separation : ∀ x₀ ∈ frontier Ω, ∀ x ∈ closure Ω, μ * ‖x - x₀‖ ^ 2 ≤ ⟪x - x₀, ν x₀⟫
  quadForm_lower : ∀ x₀ ∈ frontier Ω, ∀ v : E d, μ * ‖v‖ ^ 2 ≤ Q x₀ v v
  norm_quadForm_le : ∀ x₀ ∈ frontier Ω, ‖Q x₀‖ ≤ μ⁻¹
  expansion : ∀ x₀ ∈ frontier Ω, ∀ x ∈ frontier Ω,
    |⟪x - x₀, ν x₀⟫ - Q x₀ (x - x₀) (x - x₀) / 2| ≤ M * ‖x - x₀‖ ^ (2 + (α : ℝ))
  normal_lipschitz : ∀ x₀ ∈ frontier Ω, ∀ x₁ ∈ frontier Ω, ‖ν x₀ - ν x₁‖ ≤ M * ‖x₀ - x₁‖

/-- `‖‖a‖⁻¹ a - ‖b‖⁻¹ b‖ ≤ 2 ‖a - b‖ / ‖a‖` for `a ≠ 0`. -/
theorem norm_normalize_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : F}
    (ha : a ≠ 0) : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖a‖ := by
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [norm_zero, inv_zero, zero_smul, sub_zero, norm_smul, norm_inv, norm_norm]
    rw [inv_mul_cancel₀ hna.ne']
    rw [le_div_iff₀ hna]
    linarith
  have hnb : 0 < ‖b‖ := norm_pos_iff.2 hb
  have e : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    rw [smul_sub, sub_smul]; abel
  rw [e]
  have h1 : ‖‖a‖⁻¹ • (a - b)‖ = ‖a - b‖ / ‖a‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ ≤ ‖a - b‖ / ‖a‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have : (‖a‖⁻¹ - ‖b‖⁻¹) * ‖b‖ = (‖b‖ - ‖a‖) / ‖a‖ := by
      field_simp
    rw [← abs_of_pos hnb, ← abs_mul, abs_of_pos hnb, this, abs_div, abs_of_pos hna]
    gcongr
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le a b
  calc ‖‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b‖
      ≤ ‖‖a‖⁻¹ • (a - b)‖ + ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ := norm_add_le _ _
    _ ≤ ‖a - b‖ / ‖a‖ + ‖a - b‖ / ‖a‖ := by rw [h1]; exact add_le_add le_rfl h2
    _ = 2 * ‖a - b‖ / ‖a‖ := by ring

/-- Interior ball from a defining function: if `ρ(x₀) = 0`, `Dρ(x₀) v = -N ⟪v, ν⟫` with
`‖ν‖ = 1`, `‖D²ρ‖ ≤ H` near `x₀` and `μ H ≤ N`, then `ρ < 0` on `B_μ(x₀ + μ ν)`. -/
theorem rho_neg_of_mem_ball {ρ : (E d) → ℝ} {U : Set (E d)} (hU : IsOpen U)
    (hρ : ContDiffOn ℝ 2 ρ U) {H N μ : ℝ} {x₀ ν : E d}
    (hHb : ∀ z ∈ U, ‖fderiv ℝ (fderiv ℝ ρ) z‖ ≤ H) (hH : 0 < H) (hρ0 : ρ x₀ = 0)
    (hDv : ∀ v, fderiv ℝ ρ x₀ v = -N * ⟪v, ν⟫) (hν : ‖ν‖ = 1) (hμ : 0 < μ) (hμ2 : μ ≤ 1 / 2)
    (hμH : μ * H ≤ N) (hseg : ∀ v : E d, ‖v‖ < 1 → ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • v ∈ U)
    {y : E d} (hy : y ∈ ball (x₀ + μ • ν) μ) : ρ y < 0 := by
  set v := y - x₀ with hv
  have hyv : y = x₀ + v := by rw [hv]; abel
  have hdist : ‖v - μ • ν‖ < μ := by
    rw [mem_ball, dist_eq_norm] at hy
    have : y - (x₀ + μ • ν) = v - μ • ν := by rw [hv]; abel
    rwa [this] at hy
  have hsq : ‖v - μ • ν‖ ^ 2 < μ ^ 2 := pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hμ,
    hν, mul_one] at hsq
  have hvi : ‖v‖ ^ 2 < 2 * μ * ⟪v, ν⟫ := by nlinarith
  have hip : 0 ≤ ⟪v, ν⟫ := by
    by_contra hneg
    have := not_le.1 hneg
    nlinarith [sq_nonneg ‖v‖]
  have hvn : ‖v‖ < 1 := by
    have h1 : ‖v‖ ≤ ‖v - μ • ν‖ + ‖μ • ν‖ := by
      have := norm_add_le (v - μ • ν) (μ • ν)
      rwa [sub_add_cancel] at this
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ, hν, mul_one] at h1
    linarith
  have hsegv := hseg v hvn
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ (fderiv ℝ ρ) (x₀ + t • v) v v ≤ H * ‖v‖ ^ 2 := by
    intro t ht
    have hop := (fderiv ℝ (fderiv ℝ ρ) (x₀ + t • v)).le_opNorm₂ v v
    rw [Real.norm_eq_abs] at hop
    have h2 : ‖fderiv ℝ (fderiv ℝ ρ) (x₀ + t • v)‖ * ‖v‖ * ‖v‖ ≤ H * ‖v‖ ^ 2 := by
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (hHb _ (hsegv t ht)) (sq_nonneg _)
    linarith [(abs_le.1 hop).2]
  have hup := MongeAmpere.taylor_two_upper hU hρ hsegv hb
  rw [hρ0, hDv] at hup
  have h1 : H * ‖v‖ ^ 2 < 2 * N * ⟪v, ν⟫ := by
    have h2 : H * ‖v‖ ^ 2 < H * (2 * μ * ⟪v, ν⟫) := mul_lt_mul_of_pos_left hvi hH
    have h3 : H * (2 * μ * ⟪v, ν⟫) = 2 * (μ * H) * ⟪v, ν⟫ := by ring
    have h4 : 2 * (μ * H) * ⟪v, ν⟫ ≤ 2 * N * ⟪v, ν⟫ :=
      mul_le_mul_of_nonneg_right (by linarith) hip
    linarith
  rw [hyv]
  linarith

/-- Local quadratic separation from the Taylor expansion of the defining function: if
`ρ(x₀) = 0 ≥ ρ(x₀ + v)`, `Dρ(x₀) v = -N ⟪v, w⟫`, `D²ρ(x₀)(v, v) ≥ c ‖v‖²` and `‖v‖ < δ` where
`CH δ^α ≤ c/2`, then `c ‖v‖² / 4 ≤ N ⟪v, w⟫`. -/
theorem local_separation {ρ : (E d) → ℝ} {U : Set (E d)} (hU : IsOpen U)
    (hρU : ContDiffOn ℝ 2 ρ U) {CH α : ℝ≥0} (hholU : HolderOnWith CH α (fderiv ℝ (fderiv ℝ ρ)) U)
    {x₀ w v : E d} {N c δ : ℝ} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • v ∈ U) (hρ0 : ρ x₀ = 0)
    (hρv : ρ (x₀ + v) ≤ 0) (hDv : ∀ v, fderiv ℝ ρ x₀ v = -N * ⟪v, w⟫)
    (hhess : c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ ρ) x₀ v v)
    (hδα : δ ^ (α : ℝ) = c / (2 * (CH + 1))) (hvδ : ‖v‖ < δ) :
    c * ‖v‖ ^ 2 / 4 ≤ N * ⟪v, w⟫ := by
  have ht := abs_taylor_two_le_of_holderOnWith hU hρU hholU hseg
  rw [hρ0, hDv, rpow_two_add_eq (norm_nonneg v) α.coe_nonneg] at ht
  have hc : 0 ≤ c := by
    have h0 : 0 ≤ δ ^ (α : ℝ) := Real.rpow_nonneg ((norm_nonneg v).trans hvδ.le) _
    rw [hδα] at h0
    have : (0 : ℝ) < 2 * (CH + 1) := by positivity
    exact (div_nonneg_iff.1 h0).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 this)
  have hpow : ‖v‖ ^ (α : ℝ) ≤ c / (2 * (CH + 1)) := by
    rw [← hδα]
    exact Real.rpow_le_rpow (norm_nonneg v) hvδ.le α.coe_nonneg
  have h4 : (CH : ℝ) * (‖v‖ ^ 2 * ‖v‖ ^ (α : ℝ)) ≤ c / 2 * ‖v‖ ^ 2 := by
    have hCH : (CH : ℝ) * (c / (2 * (CH + 1))) ≤ c / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [CH.coe_nonneg]
    calc (CH : ℝ) * (‖v‖ ^ 2 * ‖v‖ ^ (α : ℝ)) = ‖v‖ ^ 2 * (CH * ‖v‖ ^ (α : ℝ)) := by ring
      _ ≤ ‖v‖ ^ 2 * (CH * (c / (2 * (CH + 1)))) := by gcongr
      _ ≤ ‖v‖ ^ 2 * (c / 2) := by gcongr
      _ = c / 2 * ‖v‖ ^ 2 := by ring
  linarith [(abs_le.1 ht).1]

/-- Global quadratic separation from local separation, by convexity of `Ω̄`: if
`c ‖v‖² / 4 ≤ N ⟪v, w⟫` for `x₀ + v ∈ Ω̄`, `‖v‖ < δ`, and `Ω̄ ⊆ B̄_D(x₀)`, then
`c min(1, δ/(2D)) / (4G) ‖x - x₀‖² ≤ ⟪x - x₀, w⟫` on `Ω̄` for `N ≤ G`. -/
theorem separation_of_local {Ω : Set (E d)} (hcconv : Convex ℝ (closure Ω)) {x₀ w : E d}
    {N G c δ D : ℝ} (hx₀c : x₀ ∈ closure Ω) (hN : 0 < N) (hNG : N ≤ G) (hc : 0 < c) (hG : 0 < G)
    (hδ : 0 < δ) (hdiam : ∀ x ∈ closure Ω, ‖x - x₀‖ ≤ D)
    (hloc : ∀ v, x₀ + v ∈ closure Ω → ‖v‖ < δ → c * ‖v‖ ^ 2 / 4 ≤ N * ⟪v, w⟫) {x : E d}
    (hx : x ∈ closure Ω) : c * min 1 (δ / 2 / D) / (4 * G) * ‖x - x₀‖ ^ 2 ≤ ⟪x - x₀, w⟫ := by
  set v := x - x₀ with hv
  set s₀ := min 1 (δ / 2 / D) with hs₀def
  rcases eq_or_ne v 0 with h0 | h0
  · simp [h0]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 h0
  have hvD : ‖v‖ ≤ D := hdiam x hx
  set s := min 1 (δ / 2 / ‖v‖) with hsdef
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hss₀ : s₀ ≤ s := min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) hvpos hvD)
  have hmem : x₀ + s • v ∈ closure Ω :=
    hcconv.add_smul_mem hx₀c (by simp [hv, hx]) ⟨hs0.le, hs1⟩
  have hsv : ‖s • v‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    have : s * ‖v‖ ≤ δ / 2 := by
      calc s * ‖v‖ ≤ δ / 2 / ‖v‖ * ‖v‖ := by gcongr; exact min_le_right _ _
        _ = δ / 2 := div_mul_cancel₀ _ hvpos.ne'
    linarith
  have h1 := hloc (s • v) hmem hsv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0, real_inner_smul_left] at h1
  have h2 : c * s * ‖v‖ ^ 2 / 4 ≤ N * ⟪v, w⟫ := by
    have : s * (c * s * ‖v‖ ^ 2 / 4) ≤ s * (N * ⟪v, w⟫) := by nlinarith
    exact le_of_mul_le_mul_left this hs0
  have hip : 0 ≤ ⟪v, w⟫ := by
    have : 0 ≤ N * ⟪v, w⟫ := le_trans (by positivity) h2
    by_contra hneg
    have hneg' := not_le.1 hneg
    nlinarith
  have h3 : N * ⟪v, w⟫ ≤ G * ⟪v, w⟫ := mul_le_mul_of_nonneg_right hNG hip
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h4 : c * s₀ * ‖v‖ ^ 2 ≤ c * s * ‖v‖ ^ 2 := by gcongr
  nlinarith

/-- Lipschitz bound for the unit normal `-∇ρ/|∇ρ|` from a Hessian bound on a convex set. -/
theorem norm_unitNormal_sub_le {ρ : (E d) → ℝ} {s : Set (E d)} (hs : Convex ℝ s)
    (hdiff : ∀ x ∈ s, DifferentiableAt ℝ (fderiv ℝ ρ) x) {H : ℝ}
    (hHb : ∀ x ∈ s, ‖fderiv ℝ (fderiv ℝ ρ) x‖ ≤ H) {x₀ x₁ : E d} (hx₀ : x₀ ∈ s) (hx₁ : x₁ ∈ s)
    (h0 : fderiv ℝ ρ x₀ ≠ 0) :
    ‖-(‖fderiv ℝ ρ x₀‖⁻¹) • (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ ρ x₀) -
        -(‖fderiv ℝ ρ x₁‖⁻¹) • (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ ρ x₁)‖ ≤
      2 * (H * ‖x₀ - x₁‖) / ‖fderiv ℝ ρ x₀‖ := by
  set T : (E d) → E d := fun x => (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ ρ x)
    with hTdef
  have hTn : ∀ x, ‖T x‖ = ‖fderiv ℝ ρ x‖ := fun x => by simp [hTdef]
  have hT0 : T x₀ ≠ 0 := by
    intro hT
    apply h0
    have := congrArg (InnerProductSpace.toDual ℝ (E d)) hT
    simpa [hTdef] using this
  have hlipT : ‖T x₀ - T x₁‖ ≤ H * ‖x₀ - x₁‖ := by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ ρ) (𝕜 := ℝ)
      hdiff hHb hs hx₁ hx₀
    simpa [hTdef, ← map_sub] using h
  rw [← hTn x₀, ← hTn x₁, neg_smul, neg_smul, neg_sub_neg, norm_sub_rev]
  refine (norm_normalize_sub_le (b := T x₁) hT0).trans ?_
  have := norm_pos_iff.2 hT0
  gcongr

/-- A continuous function positive on a compact set has a positive lower bound there. -/
theorem exists_pos_le_of_isCompact {K : Set (E d)} (hK : IsCompact K) {f : (E d) → ℝ}
    (hf : Continuous f) (hpos : ∀ x ∈ K, 0 < f x) : ∃ g > 0, ∀ x ∈ K, g ≤ f x := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨x₁, hx₁, hmin⟩ := hK.exists_isMinOn h hf.continuousOn
    exact ⟨f x₁, hpos x₁ hx₁, fun x hx => hmin hx⟩

/-- **Uniform boundary geometry** of a `C^{2,α}` uniformly convex domain ([S] (3.1), (7.1)–(7.2)).
-/
theorem _root_.MongeAmpere.IsUniformlyConvexDomain.exists_uniformBoundaryGeometry
    {α : ℝ≥0} (hα : 0 < α) {Ω : Set (E d)} (hΩ : IsUniformlyConvexDomain 2 α Ω) :
    ∃ (μ M : ℝ) (ν : (E d) → E d) (Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ),
      UniformBoundaryGeometry α Ω μ M ν Q := by
  obtain ⟨ρ, hρ, hhol, hΩeq, hgrad, c, hc, hhess⟩ := hΩ.exists_definingFunction
  replace hρ : ContDiff ℝ 2 ρ := hρ
  obtain ⟨R₀, hR₀0, hR₀⟩ : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ closure Ω ⊆ closedBall 0 R₀ := by
    obtain ⟨R, hR⟩ := hΩ.isBounded.closure.subset_closedBall 0
    exact ⟨max R 0, le_max_right _ _, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  set R := R₀ + 1 with hRdef
  set U := ball (0 : E d) R with hUdef
  have hnormR₀ : ∀ x ∈ closure Ω, ‖x‖ ≤ R₀ := fun x hx => mem_closedBall_zero_iff.1 (hR₀ hx)
  have hcU : closure Ω ⊆ U := fun x hx => mem_ball_zero_iff.2 (by linarith [hnormR₀ x hx])
  have hUR : U ⊆ closedBall 0 R := ball_subset_closedBall
  have hcR : closure Ω ⊆ closedBall 0 R := hcU.trans hUR
  obtain ⟨CH, hCH⟩ := hhol R
  have hholU : HolderOnWith CH α (fderiv ℝ (fderiv ℝ ρ)) U :=
    (Compat.holderOnWith_iteratedFDeriv_two_iff.1 hCH).mono hUR
  have hρ1 : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (by norm_num)
  have hD2c : Continuous (fderiv ℝ (fderiv ℝ ρ)) := hρ1.continuous_fderiv one_ne_zero
  have hD1c : Continuous (fderiv ℝ ρ) := hρ.continuous_fderiv two_ne_zero
  have hρU : ContDiffOn ℝ 2 ρ U := hρ.contDiffOn
  obtain ⟨H₀, hH₀⟩ := (isCompact_closedBall (0 : E d) R).exists_bound_of_continuousOn
    (f := fderiv ℝ (fderiv ℝ ρ)) hD2c.continuousOn
  set H := max H₀ 1 with hHdef
  have hH : 0 < H := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hHb : ∀ x ∈ closedBall (0 : E d) R, ‖fderiv ℝ (fderiv ℝ ρ) x‖ ≤ H :=
    fun x hx => (hH₀ x hx).trans (le_max_left _ _)
  have hfrO : ∀ x ∈ frontier Ω, x ∉ Ω := fun x hx => by
    rw [hΩ.isOpen.frontier_eq] at hx; exact hx.2
  have hle : ∀ x ∈ closure Ω, ρ x ≤ 0 := fun x hx =>
    closure_lt_subset_le hρ.continuous continuous_const (hΩeq ▸ hx)
  have hfr : ∀ x ∈ frontier Ω, ρ x = 0 := fun x hx =>
    le_antisymm (hle x (frontier_subset_closure hx)) (not_lt.1 fun h => hfrO x hx (hΩeq ▸ h))
  have hK : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨G₀, hG₀⟩ := hK.exists_bound_of_continuousOn hD1c.continuousOn
  set G := max G₀ 1 with hGdef
  have hG : 0 < G := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hGb : ∀ x ∈ frontier Ω, ‖fderiv ℝ ρ x‖ ≤ G :=
    fun x hx => (hG₀ x hx).trans (le_max_left _ _)
  obtain ⟨g, hg, hgb⟩ := exists_pos_le_of_isCompact hK (continuous_norm.comp hD1c)
    fun x hx => norm_pos_iff.2 (hgrad x (hfr x hx))
  set δ : ℝ := (c / (2 * (CH + 1))) ^ (α : ℝ)⁻¹ with hδdef
  have hδ : 0 < δ := Real.rpow_pos_of_pos (by positivity) _
  have hδα : δ ^ (α : ℝ) = c / (2 * (CH + 1)) :=
    Real.rpow_inv_rpow (by positivity) (by exact_mod_cast hα.ne')
  set N : (E d) → ℝ := fun x => ‖fderiv ℝ ρ x‖ with hNdef
  set ν : (E d) → E d := fun x =>
    -(N x)⁻¹ • (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ ρ x) with hνdef
  set Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ := fun x => (N x)⁻¹ • fderiv ℝ (fderiv ℝ ρ) x
    with hQdef
  have hNpos : ∀ x ∈ frontier Ω, 0 < N x := fun x hx => lt_of_lt_of_le hg (hgb x hx)
  have hinner : ∀ x v, ⟪v, ν x⟫ = -(N x)⁻¹ * fderiv ℝ ρ x v := by
    intro x v
    simp only [hνdef, real_inner_smul_right]
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hDv : ∀ x ∈ frontier Ω, ∀ v, fderiv ℝ ρ x v = -(N x) * ⟪v, ν x⟫ := by
    intro x hx v
    rw [hinner, ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ (hNpos x hx).ne', one_mul]
  have hnormν : ∀ x ∈ frontier Ω, ‖ν x‖ = 1 := by
    intro x hx
    simp only [hνdef, norm_smul, norm_neg, norm_inv, LinearIsometryEquiv.norm_map, Real.norm_eq_abs,
      abs_of_pos (hNpos x hx)]
    exact inv_mul_cancel₀ (hNpos x hx).ne'
  have hQapp : ∀ x v w, Q x v w = (N x)⁻¹ * fderiv ℝ (fderiv ℝ ρ) x v w := by
    intro x v w; simp [hQdef]
  have hcconv : Convex ℝ (closure Ω) := hΩ.convex.closure
  have hseg : ∀ x₀ ∈ closure Ω, ∀ v, x₀ + v ∈ closure Ω →
      ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • v ∈ closure Ω :=
    fun x₀ hx₀ v hv t ht => hcconv.add_smul_mem hx₀ hv ht
  have hloc : ∀ x₀ ∈ frontier Ω, ∀ v, x₀ + v ∈ closure Ω → ‖v‖ < δ →
      c * ‖v‖ ^ 2 / 4 ≤ N x₀ * ⟪v, ν x₀⟫ := fun x₀ hx₀ v hv hvδ =>
    local_separation isOpen_ball hρU hholU
      (fun t ht => hcU (hseg x₀ (frontier_subset_closure hx₀) v hv t ht)) (hfr x₀ hx₀)
      (hle _ hv) (hDv x₀ hx₀) (hhess x₀ (hfr x₀ hx₀) v) hδα hvδ
  set δ' := δ / 2 with hδ'def
  set D := 2 * R₀ + 1 with hDdef
  set s₀ := min 1 (δ' / D) with hs₀def
  have hs₀ : 0 < s₀ := lt_min one_pos (by positivity)
  have hs₀1 : s₀ ≤ 1 := min_le_left _ _
  set μs := c * s₀ / (4 * G) with hμsdef
  have hsep : ∀ x₀ ∈ frontier Ω, ∀ x ∈ closure Ω, μs * ‖x - x₀‖ ^ 2 ≤ ⟪x - x₀, ν x₀⟫ :=
    fun x₀ hx₀ x hx => separation_of_local hcconv (frontier_subset_closure hx₀) (hNpos x₀ hx₀)
      (hGb x₀ hx₀) hc hG hδ (fun y hy => by
        have := norm_sub_le y x₀
        linarith [hnormR₀ y hy, hnormR₀ x₀ (frontier_subset_closure hx₀)])
      (hloc x₀ hx₀) hx
  have hμs : 0 < μs := by positivity
  have hμsc : μs ≤ c / G := by
    rw [hμsdef, div_le_div_iff₀ (by positivity) hG]
    have h := mul_le_mul_of_nonneg_left hs₀1 hc.le
    nlinarith [mul_le_mul_of_nonneg_right h hG.le]
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = min (1 / 2 : ℝ) (min μs (g / H)) := ⟨_, rfl⟩
  have hμ : 0 < μ := hμdef ▸ lt_min (by norm_num) (lt_min hμs (by positivity))
  have hμ2 : μ ≤ 1 / 2 := hμdef ▸ min_le_left _ _
  have hμμs : μ ≤ μs := hμdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hμgH : μ ≤ g / H := hμdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hμH : μ * H ≤ g := by rwa [le_div_iff₀ hH] at hμgH
  have hHg : H / g ≤ μ⁻¹ := by
    have := inv_anti₀ hμ hμgH
    rwa [inv_div] at this
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = (CH : ℝ) / (2 * g) + 2 * H / g := ⟨_, rfl⟩
  have hM1 : (CH : ℝ) / (2 * g) ≤ M := by
    have : 0 ≤ 2 * H / g := by positivity
    rw [hMdef]; linarith
  have hM2 : 2 * H / g ≤ M := by
    have : 0 ≤ (CH : ℝ) / (2 * g) := by positivity
    rw [hMdef]; linarith
  have hM0 : 0 ≤ M := le_trans (by positivity) hM1
  refine ⟨μ, M, ν, Q, ⟨hΩ.isOpen, hΩ.convex, hμ, hμ2, hM0, hnormν, ?_, ?_, ?_, ?_, ?_,
    ?_⟩⟩
  · -- interior ball
    intro x₀ hx₀ y hy
    have hx₀c := frontier_subset_closure hx₀
    have hρy : ρ y < 0 := by
      refine rho_neg_of_mem_ball isOpen_ball hρU (fun z hz => hHb z (hUR hz)) hH (hfr x₀ hx₀)
        (hDv x₀ hx₀) (hnormν x₀ hx₀) hμ hμ2 (hμH.trans (hgb x₀ hx₀)) (fun v hv t ht => ?_) hy
      have h0 := hnormR₀ x₀ hx₀c
      have h1 : t * ‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg v) ht.2
      have h2 : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have h3 : ‖x₀ + t • v‖ < R₀ + 1 := by
        have := norm_add_le x₀ (t • v)
        linarith
      exact mem_ball_zero_iff.2 h3
    rw [hΩeq]
    exact hρy
  · -- separation
    intro x₀ hx₀ x hx
    exact le_trans (mul_le_mul_of_nonneg_right hμμs (sq_nonneg _)) (hsep x₀ hx₀ x hx)
  · -- lower bound of the second fundamental form
    intro x₀ hx₀ v
    rw [hQapp]
    have h3 := hhess x₀ (hfr x₀ hx₀) v
    have hN := hNpos x₀ hx₀
    have hNG := hGb x₀ hx₀
    have hc1 : μ * ‖v‖ ^ 2 ≤ c / G * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hμμs.trans hμsc) (sq_nonneg _)
    have hc2 : c / G * ‖v‖ ^ 2 ≤ (N x₀)⁻¹ * (c * ‖v‖ ^ 2) := by
      rw [div_mul_eq_mul_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left (by positivity) hN hNG
    have hc3 : (N x₀)⁻¹ * (c * ‖v‖ ^ 2) ≤ (N x₀)⁻¹ * fderiv ℝ (fderiv ℝ ρ) x₀ v v :=
      mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hN.le)
    linarith
  · -- norm of the second fundamental form
    intro x₀ hx₀
    have hN := hNpos x₀ hx₀
    have hHx := hHb x₀ (hcR (frontier_subset_closure hx₀))
    have hgx := hgb x₀ hx₀
    have hNH : (N x₀)⁻¹ * ‖fderiv ℝ (fderiv ℝ ρ) x₀‖ ≤ μ⁻¹ := by
      calc (N x₀)⁻¹ * ‖fderiv ℝ (fderiv ℝ ρ) x₀‖ ≤ g⁻¹ * H := by
            gcongr
            exact hgx
        _ = H / g := by ring
        _ ≤ μ⁻¹ := hHg
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (inv_nonneg.2 hμ.le) fun v w => ?_
    rw [hQapp, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hN)]
    have hop := (fderiv ℝ (fderiv ℝ ρ) x₀).le_opNorm₂ v w
    rw [Real.norm_eq_abs] at hop
    calc (N x₀)⁻¹ * |fderiv ℝ (fderiv ℝ ρ) x₀ v w|
        ≤ (N x₀)⁻¹ * (‖fderiv ℝ (fderiv ℝ ρ) x₀‖ * ‖v‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left hop (inv_nonneg.2 hN.le)
      _ = (N x₀)⁻¹ * ‖fderiv ℝ (fderiv ℝ ρ) x₀‖ * ‖v‖ * ‖w‖ := by ring
      _ ≤ μ⁻¹ * ‖v‖ * ‖w‖ := by gcongr
  · -- expansion of the boundary
    intro x₀ hx₀ x hx
    have hx₀c := frontier_subset_closure hx₀
    set v := x - x₀ with hv
    have hxv : x = x₀ + v := by rw [hv]; abel
    have hvc : x₀ + v ∈ closure Ω := by rw [← hxv]; exact frontier_subset_closure hx
    have ht := abs_taylor_two_le_of_holderOnWith isOpen_ball hρU hholU
      (fun t ht => hcU (hseg x₀ hx₀c v hvc t ht))
    rw [← hxv, hfr x hx, hfr x₀ hx₀, hDv x₀ hx₀] at ht
    have hN := hNpos x₀ hx₀
    have e : ⟪v, ν x₀⟫ - Q x₀ v v / 2 =
        (N x₀)⁻¹ * (0 - 0 - -N x₀ * ⟪v, ν x₀⟫ - fderiv ℝ (fderiv ℝ ρ) x₀ v v / 2) := by
      rw [hQapp]; field_simp; ring
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hN)]
    have hpow : 0 ≤ ‖v‖ ^ (2 + (α : ℝ)) := by positivity
    calc (N x₀)⁻¹ * |0 - 0 - -N x₀ * ⟪v, ν x₀⟫ - fderiv ℝ (fderiv ℝ ρ) x₀ v v / 2|
        ≤ g⁻¹ * (CH * ‖v‖ ^ (2 + (α : ℝ)) / 2) := by
          gcongr
          exact hgb x₀ hx₀
      _ = CH / (2 * g) * ‖v‖ ^ (2 + (α : ℝ)) := by field_simp
      _ ≤ M * ‖v‖ ^ (2 + (α : ℝ)) := mul_le_mul_of_nonneg_right hM1 hpow
  · -- Lipschitz normal
    intro x₀ hx₀ x₁ hx₁
    have h1 := norm_unitNormal_sub_le (convex_closedBall (0 : E d) R)
      (fun x _ => hρ1.differentiable one_ne_zero x) hHb (hcR (frontier_subset_closure hx₀))
      (hcR (frontier_subset_closure hx₁)) (hgrad x₀ (hfr x₀ hx₀))
    calc ‖ν x₀ - ν x₁‖ ≤ 2 * (H * ‖x₀ - x₁‖) / N x₀ := h1
      _ ≤ 2 * (H * ‖x₀ - x₁‖) / g := by
          gcongr
          exact hgb x₀ hx₀
      _ = 2 * H / g * ‖x₀ - x₁‖ := by ring
      _ ≤ M * ‖x₀ - x₁‖ := mul_le_mul_of_nonneg_right hM2 (norm_nonneg _)

end MongeAmpere.BoundaryGeometry

end
