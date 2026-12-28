/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.HasGaussCurvatureBetween
public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.Statements.InteriorW2p.IsViscosityGaussCurvature
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.EMetricSpace.Lipschitz
import MongeAmpere.Convex.LipschitzMinkowski
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The local graphs `ψ_e` of a convex body (1990 Lemma J) for Theorem 4

Facts about `ψ_e(y) = max {t | J y + t e ∈ Γ}` and `v_e = -ψ_e` used in Step 1 of the proof of
Theorem 4 (`w2p:thm4:step1`), for `Γ` compact convex with `B̄₁ ⊆ Γ ⊆ B̄ₙ`, a unit vector `e` and an
orthonormal frame `J` of `e^⊥`:

* Lemma J(a) (`lem:J`): the supremum is a maximum on `D_e`, `0 ≤ ψ_e ≤ n`, and `v_e` is convex
  (`convexOn_neg_sSup`); with (F2) (`F:lip`), `v_e` is Lipschitz on `D_e^{1/2}`
  (`lipschitzOnWith_neg_sSup`).
* Lemma J(c), the direction used by Step 1: an affine function supporting `v_e` at `x₀` near
  `x₀` gives the supporting hyperplane of `Γ` with normal `J p + e` at
  `q = J x₀ + ψ_e(x₀) e` (`inner_sub_nonpos_of_isSupportingAt`).
* Step 1 (`w2p:thm4:step1`): from the two parts of the 1990 Corollary 3(a), `v_e` is strictly
  convex (`strictConvexAt_neg_sSup`) and has at most one supporting plane at each point
  (`eq_of_isSupportingAt_neg_sSup`).
* The remark after Definition 4.3 (`w2p:def:gauss`): Definition 4.3 with `λ₁ ≤ f ≤ λ₂` implies
  the 1990 Definition 1.1 (`hasGaussCurvatureBetween_of_isViscosityGaussCurvature`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace

variable {n : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin n))} {e : EuclideanSpace ℝ (Fin n)}
  {J : EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}

/-! ### Coordinates `x = J y + t e` -/

/-- Inner products in the coordinates `J y + t e`. -/
theorem inner_map_add_smul_map_add_smul (he : ‖e‖ = 1) (hJe : ∀ y, ⟪J y, e⟫_ℝ = 0)
    (p a : EuclideanSpace ℝ (Fin (n - 1))) (s t : ℝ) :
    ⟪J p + s • e, J a + t • e⟫_ℝ = ⟪p, a⟫_ℝ + s * t := by
  have h1 : ⟪e, J a⟫_ℝ = 0 := by rw [real_inner_comm]; exact hJe a
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    LinearIsometry.inner_map_map, hJe, h1, real_inner_self_eq_norm_sq, he]
  ring

/-- The `e`-coordinate of `J y + t e` is `t`. -/
theorem inner_map_add_smul_self (he : ‖e‖ = 1) (hJe : ∀ y, ⟪J y, e⟫_ℝ = 0)
    (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ) : ⟪J y + t • e, e⟫_ℝ = t := by
  simp only [inner_add_left, real_inner_smul_left, hJe, real_inner_self_eq_norm_sq, he]
  ring

/-- `‖J p + e‖² = ‖p‖² + 1`. -/
theorem norm_map_add_sq (he : ‖e‖ = 1) (hJe : ∀ y, ⟪J y, e⟫_ℝ = 0)
    (p : EuclideanSpace ℝ (Fin (n - 1))) : ‖J p + e‖ ^ 2 = ‖p‖ ^ 2 + 1 := by
  have h := inner_map_add_smul_map_add_smul he hJe p p 1 1
  rw [one_smul, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  rw [h]; ring

/-- `‖J p + e‖ = √(1 + ‖p‖²)`. -/
theorem norm_map_add (he : ‖e‖ = 1) (hJe : ∀ y, ⟪J y, e⟫_ℝ = 0)
    (p : EuclideanSpace ℝ (Fin (n - 1))) : ‖J p + e‖ = Real.sqrt (1 + ‖p‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (J p + e)), norm_map_add_sq he hJe, add_comm]

/-- The normal `ν = (J p + e) / (1 + |p|²)^{1/2}` of Definition 4.3 is a unit vector. -/
theorem norm_inv_sqrt_smul_map_add (he : ‖e‖ = 1) (hJe : ∀ y, ⟪J y, e⟫_ℝ = 0)
    (p : EuclideanSpace ℝ (Fin (n - 1))) :
    ‖(Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • (J p + e)‖ = 1 := by
  have hpos : 0 < Real.sqrt (1 + ‖p‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hpos.le, norm_map_add he hJe,
    inv_mul_cancel₀ hpos.ne']

/-- `ℝⁿ = J(ℝⁿ⁻¹) ⊕ ℝ e`: every vector is `J a + t e`. -/
theorem exists_eq_map_add_smul (hn : 1 ≤ n) (he : ‖e‖ = 1) (hJe : ∀ y, ⟪J y, e⟫_ℝ = 0)
    (X : EuclideanSpace ℝ (Fin n)) :
    ∃ (a : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ), X = J a + t • e := by
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range J.toLinearMap with hW
  have hWr : Module.finrank ℝ W = n - 1 := by
    rw [hW, LinearMap.finrank_range_of_inj J.injective, finrank_euclideanSpace_fin]
  have hWo : Module.finrank ℝ Wᗮ = 1 := by
    have := W.finrank_add_finrank_orthogonal
    rw [hWr, finrank_euclideanSpace_fin] at this
    omega
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hle : (ℝ ∙ e) ≤ Wᗮ := by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_orthogonal]
    rintro u ⟨y, rfl⟩
    exact hJe y
  have heq : (ℝ ∙ e) = Wᗮ :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton he0, hWo])
  obtain ⟨y, hy, z, hz, rfl⟩ := W.exists_add_mem_mem_orthogonal X
  obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 hy
  rw [← heq] at hz
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨a, t, rfl⟩

/-! ### Lemma J(a) -/

section LemmaJa

variable (hΓ_out : Γ ⊆ closedBall 0 n) (he : ‖e‖ = 1) (hJe : ∀ y, ⟪J y, e⟫_ℝ = 0)
include hΓ_out he hJe

/-- Lemma J(a) (`lem:J`): the set `{t | J y + t e ∈ Γ}` is bounded above by `n`. -/
theorem le_of_mem_setOf {y : EuclideanSpace ℝ (Fin (n - 1))} {t : ℝ}
    (ht : J y + t • e ∈ Γ) : t ≤ n := by
  have h1 := real_inner_le_norm (J y + t • e) e
  rw [inner_map_add_smul_self he hJe, he, mul_one] at h1
  exact h1.trans (mem_closedBall_zero_iff.1 (hΓ_out ht))

theorem bddAbove_setOf (y : EuclideanSpace ℝ (Fin (n - 1))) :
    BddAbove {t : ℝ | J y + t • e ∈ Γ} :=
  ⟨n, fun _ ht => le_of_mem_setOf hΓ_out he hJe ht⟩

/-- Lemma J(a): `t ≤ ψ_e(y)` whenever `J y + t e ∈ Γ`. -/
theorem le_sSup_setOf {y : EuclideanSpace ℝ (Fin (n - 1))} {t : ℝ} (ht : J y + t • e ∈ Γ) :
    t ≤ sSup {t : ℝ | J y + t • e ∈ Γ} :=
  le_csSup (bddAbove_setOf hΓ_out he hJe y) ht

variable (hΓ_in : closedBall 0 1 ⊆ Γ)
include hΓ_in

omit hΓ_out he hJe in
theorem zero_mem_setOf {y : EuclideanSpace ℝ (Fin (n - 1))} (hy : y ∈ ball 0 1) :
    (0 : ℝ) ∈ {t : ℝ | J y + t • e ∈ Γ} := by
  refine hΓ_in ?_
  rw [mem_closedBall_zero_iff, zero_smul, add_zero, LinearIsometry.norm_map]
  exact (mem_ball_zero_iff.1 hy).le

/-- Lemma J(a): on `D_e`, `0 ≤ ψ_e ≤ n`. -/
theorem sSup_setOf_nonneg {y : EuclideanSpace ℝ (Fin (n - 1))} (hy : y ∈ ball 0 1) :
    0 ≤ sSup {t : ℝ | J y + t • e ∈ Γ} :=
  le_sSup_setOf hΓ_out he hJe (zero_mem_setOf hΓ_in hy)

theorem sSup_setOf_le {y : EuclideanSpace ℝ (Fin (n - 1))} (hy : y ∈ ball 0 1) :
    sSup {t : ℝ | J y + t • e ∈ Γ} ≤ n :=
  csSup_le ⟨0, zero_mem_setOf hΓ_in hy⟩ fun _ ht => le_of_mem_setOf hΓ_out he hJe ht

/-- Lemma J(a): the supremum is a maximum, `J y + ψ_e(y) e ∈ Γ`, for `y ∈ D_e`. -/
theorem map_add_sSup_smul_mem (hΓ_closed : IsClosed Γ) {y : EuclideanSpace ℝ (Fin (n - 1))}
    (hy : y ∈ ball 0 1) : J y + sSup {t : ℝ | J y + t • e ∈ Γ} • e ∈ Γ := by
  have hcl : IsClosed {t : ℝ | J y + t • e ∈ Γ} :=
    hΓ_closed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  exact hcl.csSup_mem ⟨0, zero_mem_setOf hΓ_in hy⟩ (bddAbove_setOf hΓ_out he hJe y)

/-- Lemma J(a) (`lem:J`): `v_e = -ψ_e` is convex on `D_e`. -/
theorem convexOn_neg_sSup (hΓ_closed : IsClosed Γ) (hΓ_conv : Convex ℝ Γ) :
    ConvexOn ℝ (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1)
      (fun y => -sSup {t : ℝ | J y + t • e ∈ Γ}) := by
  refine ⟨convex_ball 0 1, fun x hx y hy a b ha hb hab => ?_⟩
  set ψx := sSup {t : ℝ | J x + t • e ∈ Γ}
  set ψy := sSup {t : ℝ | J y + t • e ∈ Γ}
  have hmem : J (a • x + b • y) + (a * ψx + b * ψy) • e ∈ Γ := by
    have h := hΓ_conv (map_add_sSup_smul_mem hΓ_out he hJe hΓ_in hΓ_closed hx)
      (map_add_sSup_smul_mem hΓ_out he hJe hΓ_in hΓ_closed hy) ha hb hab
    convert h using 1
    rw [map_add, map_smul, map_smul]
    module
  have := le_sSup_setOf hΓ_out he hJe hmem
  simp only [smul_eq_mul]
  linarith

/-- Lemma J(a) with (F2) (`F:lip`): `v_e` is `2n`-Lipschitz on `D_e^{1/2}`. -/
theorem lipschitzOnWith_neg_sSup (hΓ_closed : IsClosed Γ) (hΓ_conv : Convex ℝ Γ) :
    LipschitzOnWith ((n : ℝ) / (1 / 2)).toNNReal (fun y => -sSup {t : ℝ | J y + t • e ∈ Γ})
      (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) (1 / 2)) := by
  refine lipschitzOnWith_of_ball_subset (convexOn_neg_sSup hΓ_out he hJe hΓ_in hΓ_closed hΓ_conv)
    (by norm_num) (fun y hy z hz => ?_) (fun x hx => ?_)
  · have h1 := sSup_setOf_nonneg hΓ_out he hJe hΓ_in hy
    have h2 := sSup_setOf_le hΓ_out he hJe hΓ_in hz
    linarith
  · refine ball_subset_ball' ?_
    rw [mem_ball] at hx
    linarith

end LemmaJa

/-! ### Lemma J(c) and Step 1 of Theorem 4 -/

section LemmaJc

variable (hn : 1 ≤ n) (hΓ_closed : IsClosed Γ) (hΓ_conv : Convex ℝ Γ)
  (hΓ_in : closedBall 0 1 ⊆ Γ) (hΓ_out : Γ ⊆ closedBall 0 n) (he : ‖e‖ = 1)
  (hJe : ∀ y, ⟪J y, e⟫_ℝ = 0)
  {U : Set (EuclideanSpace ℝ (Fin (n - 1)))} (hU : IsOpen U) (hU1 : U ⊆ ball 0 1)

include hn hΓ_closed hΓ_conv hΓ_in hΓ_out he hJe hU hU1 in
/-- Lemma J(c) (`lem:J`), the direction used in Step 1 of Theorem 4 (`w2p:thm4:step1`): if
`L(y) = v_e(x₀) + ⟪p, y - x₀⟫` supports `v_e` at `x₀` on an open `U ⊆ D_e`, then the hyperplane
through `q = J x₀ + ψ_e(x₀) e` with normal `J p + e` supports `Γ`. -/
theorem inner_sub_nonpos_of_isSupportingAt {x₀ p : EuclideanSpace ℝ (Fin (n - 1))}
    (hx₀ : x₀ ∈ U) (hp : IsSupportingAt U (fun y => -sSup {t : ℝ | J y + t • e ∈ Γ}) x₀ p) :
    ∀ X ∈ Γ, ⟪J p + e, X - (J x₀ + sSup {t : ℝ | J x₀ + t • e ∈ Γ} • e)⟫_ℝ ≤ 0 := by
  intro X hX
  set ψ₀ := sSup {t : ℝ | J x₀ + t • e ∈ Γ} with hψ₀
  set q := J x₀ + ψ₀ • e with hq
  have hqΓ : q ∈ Γ := map_add_sSup_smul_mem hΓ_out he hJe hΓ_in hΓ_closed (hU1 hx₀)
  by_contra hcon
  replace hcon := not_le.1 hcon
  obtain ⟨a, b, hab⟩ := exists_eq_map_add_smul hn he hJe (X - q)
  have hin : ⟪J p + e, X - q⟫_ℝ = ⟪p, a⟫_ℝ + b := by
    have h := inner_map_add_smul_map_add_smul he hJe p a 1 b
    rw [one_smul, one_mul] at h
    rw [hab, h]
  rw [hin] at hcon
  have htend : Tendsto (fun s : ℝ => x₀ + s • a) (𝓝[>] 0) (𝓝 x₀) := by
    have hc : Continuous fun s : ℝ => x₀ + s • a :=
      continuous_const.add (continuous_id.smul continuous_const)
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hsU, hs⟩ :=
    ((htend.eventually (hU.mem_nhds hx₀)).and (Ioo_mem_nhdsGT one_pos)).exists
  have hXs : J (x₀ + s • a) + (ψ₀ + s * b) • e ∈ Γ := by
    have h := hΓ_conv hqΓ hX (by linarith [hs.2] : (0 : ℝ) ≤ 1 - s) hs.1.le (by ring)
    have hX' : X = q + (J a + b • e) := by rw [← hab]; abel
    convert h using 1
    rw [hX', hq, map_add, map_smul]
    module
  have h1 := le_sSup_setOf hΓ_out he hJe hXs
  have h2 := hp _ hsU
  simp only [add_sub_cancel_left, real_inner_smul_right] at h2
  have h3 : 0 < s * (⟪p, a⟫_ℝ + b) := mul_pos hs.1 hcon
  nlinarith

include hn hΓ_closed hΓ_conv hΓ_in hΓ_out he hJe hU hU1 in
/-- Step 1 of Theorem 4 (`w2p:thm4:step1`), strict convexity: if every supporting hyperplane of
`Γ` meets `Γ` in one point (1990 Corollary 3(a), first part), then `v_e` is strictly convex at
every point of an open `U ⊆ D_e` (`def:strict`). -/
theorem strictConvexAt_neg_sSup
    (hcor : ∀ p ∈ Γ, ∀ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → (∀ x ∈ Γ, ⟪ν, x - p⟫_ℝ ≤ 0) →
      {x ∈ Γ | ⟪ν, x - p⟫_ℝ = 0} = {p}) :
    ∀ x₀ ∈ U, StrictConvexAt U (fun y => -sSup {t : ℝ | J y + t • e ∈ Γ}) x₀ := by
  intro x₀ hx₀ p hp
  set ψ := fun y => sSup {t : ℝ | J y + t • e ∈ Γ} with hψ
  set q := J x₀ + ψ x₀ • e with hq
  have hqΓ : q ∈ Γ := map_add_sSup_smul_mem hΓ_out he hJe hΓ_in hΓ_closed (hU1 hx₀)
  have hle := inner_sub_nonpos_of_isSupportingAt hn hΓ_closed hΓ_conv hΓ_in hΓ_out he hJe hU hU1
    hx₀ hp
  have hnpos : 0 < ‖J p + e‖ := by
    rw [norm_map_add he hJe]; exact Real.sqrt_pos.2 (by positivity)
  set ν := ‖J p + e‖⁻¹ • (J p + e) with hν
  have hνn : ‖ν‖ = 1 := by
    rw [hν, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnpos.ne']
  have hνle : ∀ x ∈ Γ, ⟪ν, x - q⟫_ℝ ≤ 0 := fun x hx => by
    rw [hν, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hnpos.le) (hle x hx)
  have hset := hcor q hqΓ ν hνn hνle
  ext y
  simp only [mem_singleton_iff]
  constructor
  · rintro ⟨hyU, hyeq⟩
    have hXΓ : J y + ψ y • e ∈ Γ := map_add_sSup_smul_mem hΓ_out he hJe hΓ_in hΓ_closed (hU1 hyU)
    have hdiff : J y + ψ y • e - q = J (y - x₀) + (ψ y - ψ x₀) • e := by
      rw [hq, map_sub]; module
    have hzero : ⟪ν, J y + ψ y • e - q⟫_ℝ = 0 := by
      have h := inner_map_add_smul_map_add_smul he hJe p (y - x₀) 1 (ψ y - ψ x₀)
      rw [one_smul] at h
      rw [hν, real_inner_smul_left, hdiff, h]
      simp only [hψ] at hyeq ⊢
      rw [mul_eq_zero]
      right
      linarith
    have hXq : J y + ψ y • e = q := by
      have : J y + ψ y • e ∈ {x ∈ Γ | ⟪ν, x - q⟫_ℝ = 0} := ⟨hXΓ, hzero⟩
      rwa [hset] at this
    have hψeq : ψ y = ψ x₀ := by
      have h := congrArg (fun X => ⟪X, e⟫_ℝ) hXq
      simp only [hq, inner_map_add_smul_self he hJe] at h
      exact h
    rw [hq, hψeq] at hXq
    exact J.injective (add_right_cancel hXq)
  · rintro rfl
    exact ⟨hx₀, by simp⟩

include hn hΓ_closed hΓ_conv hΓ_in hΓ_out he hJe hU hU1 in
/-- Step 1 of Theorem 4 (`w2p:thm4:step1`), uniqueness of the supporting plane: if every
boundary point of `Γ` has a unique outward unit normal (1990 Corollary 3(a), second part), then
`v_e` has at most one supporting affine function at each point of an open `U ⊆ D_e`. -/
theorem eq_of_isSupportingAt_neg_sSup
    (hcor : ∀ p ∈ frontier Γ, ∃! ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧
      ∀ x ∈ Γ, ⟪ν, x - p⟫_ℝ ≤ 0) :
    ∀ x₀ ∈ U, ∀ p p', IsSupportingAt U (fun y => -sSup {t : ℝ | J y + t • e ∈ Γ}) x₀ p →
      IsSupportingAt U (fun y => -sSup {t : ℝ | J y + t • e ∈ Γ}) x₀ p' → p = p' := by
  intro x₀ hx₀ p p' hp hp'
  set ψ₀ := sSup {t : ℝ | J x₀ + t • e ∈ Γ} with hψ₀
  set q := J x₀ + ψ₀ • e with hq
  have hqΓ : q ∈ Γ := map_add_sSup_smul_mem hΓ_out he hJe hΓ_in hΓ_closed (hU1 hx₀)
  have hqf : q ∈ frontier Γ := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure hqΓ, ?_⟩
    have htend : Tendsto (fun s : ℝ => q + s • e) (𝓝[>] 0) (𝓝 q) := by
      have hc : Continuous fun s : ℝ => q + s • e :=
        continuous_const.add (continuous_id.smul continuous_const)
      have := hc.tendsto 0
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs => ?_)
    intro hmem
    have hmem' : J x₀ + (ψ₀ + s) • e ∈ Γ := by
      convert hmem using 1; rw [hq]; module
    have := le_sSup_setOf hΓ_out he hJe hmem'
    rw [mem_Ioi] at hs
    linarith
  -- the unit normal attached to a supporting slope
  have key : ∀ r, IsSupportingAt U (fun y => -sSup {t : ℝ | J y + t • e ∈ Γ}) x₀ r →
      ‖‖J r + e‖⁻¹ • (J r + e)‖ = 1 ∧ ∀ x ∈ Γ, ⟪‖J r + e‖⁻¹ • (J r + e), x - q⟫_ℝ ≤ 0 := by
    intro r hr
    have hnpos : 0 < ‖J r + e‖ := by
      rw [norm_map_add he hJe]; exact Real.sqrt_pos.2 (by positivity)
    refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnpos.ne'], fun x hx => ?_⟩
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hnpos.le)
      (inner_sub_nonpos_of_isSupportingAt hn hΓ_closed hΓ_conv hΓ_in hΓ_out he hJe hU hU1 hx₀ hr
        x hx)
  have hνeq := (hcor q hqf).unique (key p hp) (key p' hp')
  have hc : ‖J p + e‖⁻¹ = ‖J p' + e‖⁻¹ := by
    have h := congrArg (fun X => ⟪X, e⟫_ℝ) hνeq
    simp only [real_inner_smul_left] at h
    have h1 : ⟪J p + e, e⟫_ℝ = 1 := by
      simpa using inner_map_add_smul_self he hJe p 1
    have h2 : ⟪J p' + e, e⟫_ℝ = 1 := by
      simpa using inner_map_add_smul_self he hJe p' 1
    rw [h1, h2, mul_one, mul_one] at h
    exact h
  have hne : ‖J p + e‖⁻¹ ≠ 0 := by
    refine inv_ne_zero ?_
    rw [norm_map_add he hJe]
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  rw [hc] at hνeq hne
  have := smul_right_injective _ hne hνeq
  exact J.injective (add_right_cancel this)

end LemmaJc

/-! ### Definition 4.3 implies the 1990 Definition 1.1 -/

/-- Remark after Definition 4.3 (`w2p:def:gauss`): if `∂Γ` satisfies `𝒢(X) = f(X, ν)` in the
viscosity sense and `λ₁ ≤ f ≤ λ₂` on unit normals, then `Γ` has Gauss curvature between `λ₁` and
`λ₂` in the sense of the 1990 Definition 1.1 (`def:gauss`). -/
theorem hasGaussCurvatureBetween_of_isViscosityGaussCurvature
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {lam₁ lam₂ : ℝ}
    (hf_bd : ∀ X ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → lam₁ ≤ f X ν ∧ f X ν ≤ lam₂)
    (hΓ : MongeAmpere.IsViscosityGaussCurvature Γ f) : HasGaussCurvatureBetween Γ lam₁ lam₂ := by
  intro e he J hJe x₀ hx₀ φ hφ
  have h := hΓ e he J hJe x₀ hx₀ φ hφ
  dsimp only at h
  set w := (1 + ‖gradient φ x₀‖ ^ 2) ^ (((n : ℝ) + 1) / 2) with hw
  have hw0 : 0 ≤ w := by positivity
  have hb := hf_bd (J x₀ + sSup {t : ℝ | J x₀ + t • e ∈ Γ} • e)
    ((Real.sqrt (1 + ‖gradient φ x₀‖ ^ 2))⁻¹ • (J (gradient φ x₀) + e))
    (norm_inv_sqrt_smul_map_add he hJe _)
  refine ⟨fun hmax => ?_, fun hconv hmin => ?_⟩
  · exact (mul_le_mul_of_nonneg_right hb.1 hw0).trans (h.1 hmax)
  · exact (h.2 hconv hmin).trans (mul_le_mul_of_nonneg_right hb.2 hw0)

end MongeAmpere

end
