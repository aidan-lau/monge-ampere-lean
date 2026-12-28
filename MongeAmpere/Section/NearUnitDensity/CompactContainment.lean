/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.NearUnitDensity.Basic
public import MongeAmpere.Viscosity.Alexandrov.RelativeSubdifferential
public import MongeAmpere.Statements.StrictConvexity.ExistsForallDiamSectionLe
public import MongeAmpere.Convex.JohnNormalization
import MongeAmpere.Convex.BoundaryConvexEnvelope
import MongeAmpere.Convex.ConvexGeometry
import MongeAmpere.Convex.AffineNormalization
import MongeAmpere.Convex.ClosureConvexEnvelope
import MongeAmpere.W2p.InnerParallelSet

/-!
# Lemma N (c) and the geometric part of Lemma N (d)

Lemma N (c) (`w2p:lem:N.c`): small sections centred in `Ω_ρ` are compactly contained and lie in
`B_{ρ/2}(x₀)`. The proof applies the proved 1990 Corollary 2(b) (`exists_forall_diam_section_le`)
with `R = n`, `λ₁ = 1/2`, `λ₂ = 3/2`, `ω = 0`, `δ = ρ/(4n)`.

The geometric part of Lemma N (d) (`w2p:lem:N.d#john-bound`): `B₁ ⊆ T(S)` forces
`‖A⁻¹‖ ≤ diam S / 2`. We also record the existence of the normalization of a compactly contained
section (F. John, `ext:w2p:F:john`), used by the later parts.

## Main results

* `exists_section_subset_ball` (`w2p:lem:N.c`).
* `norm_inverse_le_half_diam` (`w2p:lem:N.d#john-bound`).
* `exists_normalization_of_closure_subset`: `B₁ ⊆ T(S) ⊆ Bₙ` for a bounded open convex `S`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### Lemma N (c) -/

/-- The closed sublevel set `{x ∈ closure Ω | u x ≤ ℓ x + h}` contains `closure (S_h(x₀))`. -/
theorem closure_sectionAt_subset {Ω : Set (E n)} {u : (E n) → ℝ}
    (hu : ContinuousOn u (closure Ω)) (x₀ : E n) (h : ℝ) :
    closure (sectionAt Ω u x₀ h) ⊆
      {x ∈ closure Ω | u x ≤ u x₀ + ⟪gradient u x₀, x - x₀⟫ + h} := by
  have hcl : IsClosed {x ∈ closure Ω | u x ≤ u x₀ + ⟪gradient u x₀, x - x₀⟫ + h} := by
    have hc : ContinuousOn (fun x => u x - (u x₀ + ⟪gradient u x₀, x - x₀⟫ + h)) (closure Ω) :=
      hu.sub (Continuous.continuousOn (by fun_prop))
    have := hc.preimage_isClosed_of_isClosed isClosed_closure (isClosed_Iic (a := (0 : ℝ)))
    convert this using 1
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iic, sub_nonpos]
  refine closure_minimal (fun x hx => ⟨subset_closure hx.1, hx.2.le⟩) hcl

/-- Lemma N (c) for a fixed `ρ` and a given `ρ₀` from Corollary 2(b). -/
theorem NearUnitSolution.lemN_c_aux (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (hH : NearUnitSolution Ω u ε) {ρ ρ₀ : ℝ} (hρ : 0 < ρ)
    (hρ₀ : ∀ (Ω : Set (E n)) (f u : (E n) → ℝ) (X₀ p : E n),
      IsOpen Ω → Ω.Nonempty → Convex ℝ Ω → Ω ⊆ ball 0 n →
      ContinuousOn f (frontier Ω) →
      (∀ x ∈ frontier Ω, ∀ z ∈ frontier Ω, |f x - f z| ≤ (fun _ => (0 : ℝ)) (dist x z)) →
      ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u →
      DetHessianGE Ω u (1 / 2) → DetHessianLE Ω u (3 / 2) → (∀ x ∈ frontier Ω, u x = f x) →
      X₀ ∈ Ω → ((u X₀ + ρ / (4 * n) : ℝ) : EReal) ≤ convexEnvelope Ω f X₀ →
      IsSupportingAt Ω u X₀ p →
      ∀ r ∈ Ioo 0 ρ₀, Metric.diam {x ∈ closure Ω | u x ≤ u X₀ + ⟪p, x - X₀⟫_ℝ + r} ≤ ρ / 4)
    {x₀ : E n} (hx₀ : x₀ ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)}) {h : ℝ} (hh : 0 < h)
    (hhρ : h < ρ₀) :
    closure (sectionAt Ω u x₀ h) ⊆ ball x₀ (ρ / 2) ∧ closure (sectionAt Ω u x₀ h) ⊆ Ω ∧
      sectionAt Ω u x₀ h ⊆ {x ∈ Ω | ρ / 2 < infDist x (frontier Ω)} := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨hx₀Ω, hx₀d⟩ := hx₀
  have hsupp : IsSupportingAt Ω u x₀ (gradient u x₀) :=
    isSupportingAt_gradient_of_convexOn hH.convexOn hx₀Ω (hH.differentiableAt hn hx₀Ω)
  have henv : ((u x₀ + ρ / (4 * n) : ℝ) : EReal) ≤ convexEnvelope Ω (fun _ => (0 : ℝ)) x₀ := by
    have h0 := le_convexEnvelope_of_forall_le (Ω := Ω) (f := fun _ => (0 : ℝ)) (m := 0)
      (fun _ _ => le_rfl) x₀
    refine le_trans ?_ h0
    have h1 := hH.le_neg_infDist_div hx₀Ω
    have h2 : ρ / (4 * n) < infDist x₀ (frontier Ω) / (4 * n) :=
      div_lt_div_of_pos_right hx₀d (by positivity)
    exact_mod_cast (by linarith : u x₀ + ρ / (4 * n) ≤ 0)
  have hdiam := hρ₀ Ω (fun _ => 0) u x₀ (gradient u x₀) hH.isOpen hH.nonempty hH.convex
    hH.subset_ball continuousOn_const (fun _ _ _ _ => by simp) hH.cont hH.convexOn
    (hH.ge.mono_const hH.half_le_lam) (hH.le.mono_const hH.Lam_le) hH.frontier_eq hx₀Ω henv
    hsupp h ⟨hh, hhρ⟩
  set L := {x ∈ closure Ω | u x ≤ u x₀ + ⟪gradient u x₀, x - x₀⟫_ℝ + h} with hL
  have hLb : Bornology.IsBounded L := hH.isBounded.closure.subset fun x hx => hx.1
  have hx₀L : x₀ ∈ L := ⟨subset_closure hx₀Ω, by simp; linarith⟩
  have hball : closure (sectionAt Ω u x₀ h) ⊆ ball x₀ (ρ / 2) := by
    intro y hy
    have hyL := closure_sectionAt_subset hH.cont x₀ h hy
    have := dist_le_diam_of_mem hLb hyL hx₀L
    rw [mem_ball]
    linarith
  have hΩball : ball x₀ ρ ⊆ Ω := ball_subset_of_isOpen_of_lt_infDist_frontier hH.isOpen hx₀Ω hx₀d
  refine ⟨hball, (hball.trans (ball_subset_ball (by linarith))).trans hΩball, ?_⟩
  intro y hy
  have hyb := hball (subset_closure hy)
  rw [mem_ball] at hyb
  refine ⟨hy.1, ?_⟩
  have := infDist_le_infDist_add_dist (s := frontier Ω) (x := x₀) (y := y)
  rw [dist_comm] at this
  linarith

/-- **Lemma N (c)** (`w2p:lem:N.c`): for `ρ ∈ (0, 1/2]` there is `h_ρ = h(n, ρ) ∈ (0, 1]` such
that, whenever `(Ω, u)` satisfies `(H_ε)` (Definition 0.5: `n ≥ 2`, `0 < ε ≤ 1/2`, `Ω` normalized,
`u ∈ C(closure Ω)` convex, `u = 0` on `∂Ω`, `1 - ε ≤ det D²u ≤ 1 + ε` in the viscosity sense),
`x₀ ∈ Ω_ρ` and `0 < h ≤ h_ρ`, we have `closure (S_h(x₀)) ⊆ B_{ρ/2}(x₀)`; in particular these
sections are compactly contained and lie in `Ω_{ρ/2}`. Graph dependencies: `ext:1990:cor:2`
(part (b), the public `exists_forall_diam_section_le`), `w2p:lem:4.d` (`-u(x₀) ≥ ρ/(4n)`),
`ext:1990:lem:L` (`Γ(0) ≥ 0`), `w2p:lem:N.a` (`ℓ_{x₀}` supports `u`). -/
theorem exists_section_subset_ball (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) (_hρ2 : ρ ≤ 1 / 2) :
    ∃ hρ' : ℝ, 0 < hρ' ∧ hρ' ≤ 1 ∧
      ∀ (Ω : Set (E n)) (u : (E n) → ℝ) (ε : ℝ), IsOpen Ω → Convex ℝ Ω → ball 0 1 ⊆ Ω →
        Ω ⊆ ball 0 n → ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u →
        (∀ x ∈ frontier Ω, u x = 0) → 0 < ε → ε ≤ 1 / 2 → DetHessianGE Ω u (1 - ε) →
        DetHessianLE Ω u (1 + ε) →
        ∀ x₀ ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)}, ∀ h : ℝ, 0 < h → h ≤ hρ' →
          closure (sectionAt Ω u x₀ h) ⊆ ball x₀ (ρ / 2) ∧ closure (sectionAt Ω u x₀ h) ⊆ Ω ∧
            sectionAt Ω u x₀ h ⊆ {x ∈ Ω | ρ / 2 < infDist x (frontier Ω)} := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  obtain ⟨ρ₀, hρ₀, hcor⟩ := Proofs.exists_forall_diam_section_le (n := n) (R := n) (lam₁ := 1 / 2)
    (lam₂ := 3 / 2) (δ := ρ / (4 * n)) hn0 (by norm_num) (by norm_num) (by positivity)
    (ω := fun _ => 0) (fun _ _ _ _ _ => le_rfl) (fun _ _ => le_rfl) (η := ρ / 4) (by positivity)
  refine ⟨min 1 (ρ₀ / 2), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  intro Ω u ε hΩo hΩc hB1 hBn hu huc hu0 hε hε2 hGE hLE x₀ hx₀ h hh hhρ
  have hH : NearUnitSolution Ω u ε := ⟨hΩo, hΩc, hB1, hBn, hu, huc, hu0, hε, hε2, hGE, hLE⟩
  exact hH.lemN_c_aux hn hρ hcor hx₀ hh (lt_of_le_of_lt (hhρ.trans (min_le_right _ _))
    (by linarith))

/-! ### Lemma N (d): the bound `‖A⁻¹‖ ≤ diam S / 2` -/

private theorem le_of_forall_mul_le' {X Y : ℝ} (hY : 0 ≤ Y)
    (h : ∀ t : ℝ, 0 < t → t < 1 → t * X ≤ Y) : X ≤ Y := by
  by_contra hlt
  push Not at hlt
  have hX : 0 < X := hY.trans_lt hlt
  have h1 : Y / X < 1 := (div_lt_one hX).2 hlt
  have h2 := h ((Y / X + 1) / 2) (by positivity) (by linarith)
  have h3 : (Y / X + 1) / 2 * X = (Y + X) / 2 := by field_simp
  linarith

/-- **Lemma N (d), geometric part** (`w2p:lem:N.d#john-bound`): if `S ⊆ ℝⁿ` is bounded and
`T x = A x + b` is an affine bijection with `B₁ ⊆ T(S)`, then `‖A⁻¹‖ ≤ diam S / 2`. (The source
writes `T x = A (x - b)`; the linear part is the same.) -/
theorem norm_inverse_le_half_diam {S : Set (E n)} (hS : Bornology.IsBounded S)
    (A : (E n) ≃L[ℝ] (E n)) (b : E n) (hB : ball 0 1 ⊆ (fun x => A x + b) '' S) :
    ‖(A.symm : (E n) →L[ℝ] (E n))‖ ≤ Metric.diam S / 2 := by
  have hpre : ∀ y ∈ ball (0 : E n) 1, A.symm (y - b) ∈ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hB hy
    simpa using hx
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [div_mul_eq_mul_div, le_div_iff₀ two_pos]
  refine le_of_forall_mul_le' (by positivity) fun t ht0 ht => ?_
  set y := (t / ‖v‖) • v with hy
  have hyn : ‖y‖ = t := by
    rw [hy, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hvn.ne']
  have hy1 : y ∈ ball (0 : E n) 1 := by rw [mem_ball_zero_iff, hyn]; exact ht
  have hy2 : -y ∈ ball (0 : E n) 1 := by rw [mem_ball_zero_iff, norm_neg, hyn]; exact ht
  have hd := dist_le_diam_of_mem hS (hpre y hy1) (hpre (-y) hy2)
  have heq : A.symm (y - b) - A.symm (-y - b) = (2 * t / ‖v‖) • A.symm v := by
    rw [← map_sub, show y - b - (-y - b) = (2 * t / ‖v‖) • v by rw [hy]; module, map_smul]
  rw [dist_eq_norm, heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hd
  have : t * (‖(A.symm : (E n) →L[ℝ] (E n)) v‖ * 2) = 2 * t / ‖v‖ * ‖A.symm v‖ * ‖v‖ := by
    simp only [ContinuousLinearEquiv.coe_coe]
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hd hvn.le

/-! ### Existence of the normalization -/

/-- F. John (`ext:w2p:F:john`) for an open bounded convex set: there is an affine bijection
`T x = A x + b` (`det A > 0`) with `B₁ ⊆ T(S) ⊆ Bₙ`. -/
theorem exists_normalization_of_isOpen [NeZero n] {S : Set (E n)} (hSo : IsOpen S)
    (hSc : Convex ℝ S) (hSb : Bornology.IsBounded S) (hSne : S.Nonempty) :
    ∃ (A : (E n) ≃L[ℝ] (E n)) (b : E n), 0 < (A : (E n) →L[ℝ] (E n)).det ∧
      ball 0 1 ⊆ (fun x => A x + b) '' S ∧ (fun x => A x + b) '' S ⊆ ball 0 n := by
  have hint : (interior (closure S)).Nonempty :=
    hSne.mono (hSo.subset_interior_iff.2 subset_closure)
  obtain ⟨A, b, hdet, hin, hout⟩ := exists_john_normalization hSb.isCompact_closure
    hSc.closure hint
  have hS : interior (closure S) = S := by
    rw [hSc.interior_closure_eq_interior_of_nonempty_interior (by rwa [hSo.interior_eq]),
      hSo.interior_eq]
  have hT := affine_image_interior A b (closure S)
  rw [hS] at hT
  refine ⟨A, b, hdet, ?_, ?_⟩
  · rw [hT]
    exact interior_maximal hin isOpen_ball
  · rw [hT]
    refine (interior_mono hout).trans ?_
    rw [interior_closedBall _ (by exact_mod_cast (NeZero.ne n))]

end MongeAmpere

end
