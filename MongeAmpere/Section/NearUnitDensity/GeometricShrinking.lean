/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.NearUnitDensity.JohnNormalization
import MongeAmpere.Convex.ConvexGeometry
import MongeAmpere.Convex.AffineNormalization
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Lemma N (e): sections shrink geometrically

Lemma N (e) (`w2p:lem:N.e`). If `S_{2t}(x₀)` is compactly contained, then
`S_t(x₀) - x₀ ⊆ (1 - c₃)(S_{2t}(x₀) - x₀)` and `R_t(x₀) ≤ (1 - c₃) R_{2t}(x₀)`; consequently, with
`b = log₂ (1/(1 - c₃)) ∈ (0, 1]`, `R_t(x₀) ≤ ρ (t / h_ρ)^b` for `x₀ ∈ Ω_ρ`, `0 < t ≤ h_ρ`, where
`h_ρ` is the constant of Lemma N (c).

## Main results

* `lemN_e` (`w2p:lem:N.e`), first part.
* `exists_sectionRadius_le_rpow` (`w2p:lem:N.e`), the consequence, with the `h_ρ` of Lemma N (c).
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace Pointwise

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The ray argument of Lemma N (e): in an open convex `Ω' ⊆ Bₙ`, if `y₀, y ∈ Ω'` and
`dist(y, ∂Ω') > 2r` with `0 < r < n`, then `y₀ + (1 - r/n)⁻¹ (y - y₀) ∈ Ω'`. -/
theorem add_inv_smul_sub_mem_of_lt_infDist [NeZero n] {Ω' : Set (E n)} (hΩo : IsOpen Ω')
    (hΩc : Convex ℝ Ω') (hΩb : Ω' ⊆ ball 0 n) {r : ℝ} (hr : 0 < r) (hrn : r < n) {y₀ y : E n}
    (hy₀ : y₀ ∈ Ω') (hy : y ∈ Ω') (hd : 2 * r < infDist y (frontier Ω')) :
    y₀ + (1 - r / n)⁻¹ • (y - y₀) ∈ Ω' := by
  have hn0 : (0 : ℝ) < n := hr.trans hrn
  have hσ0 : 0 < 1 - r / n := by rw [sub_pos, div_lt_one hn0]; exact hrn
  rcases eq_or_ne y y₀ with rfl | hne
  · simpa using hy₀
  set v := y - y₀ with hv
  have hv0 : v ≠ 0 := sub_ne_zero.2 hne
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hK : IsCompact (closure Ω') := (isBounded_ball.subset hΩb).isCompact_closure
  obtain ⟨τ, hτ0, hz⟩ := exists_nonneg_add_smul_mem_frontier hK (subset_closure hy₀) hv0
  have hzfr : y₀ + τ • v ∈ frontier Ω' := frontier_closure_subset hz
  have hzcl : y₀ + τ • v ∈ closure Ω' := frontier_subset_closure hzfr
  have hznot : y₀ + τ • v ∉ Ω' := by
    intro h; rw [hΩo.frontier_eq] at hzfr; exact hzfr.2 h
  -- `τ > 1`
  have hτ1 : 1 < τ := by
    by_contra hle
    push Not at hle
    apply hznot
    refine hΩc.segment_subset hy₀ hy ?_
    rw [segment_eq_image']
    exact ⟨τ, ⟨hτ0, hle⟩, rfl⟩
  have hτpos : 0 < τ := by linarith
  -- the distance estimates
  have hdz : infDist y (frontier Ω') ≤ (τ - 1) * ‖v‖ := by
    refine (infDist_le_dist_of_mem hzfr).trans (le_of_eq ?_)
    rw [dist_eq_norm, show y - (y₀ + τ • v) = (1 - τ) • v by rw [hv]; module, norm_smul,
      Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have hzn : τ * ‖v‖ ≤ 2 * n := by
    have h1 : ‖y₀ + τ • v‖ ≤ n := by
      have := closure_mono hΩb hzcl
      have := closure_ball_subset_closedBall this
      simpa using this
    have h2 : ‖y₀‖ < n := by simpa using hΩb hy₀
    calc τ * ‖v‖ = ‖(y₀ + τ • v) - y₀‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hτpos]
      _ ≤ ‖y₀ + τ • v‖ + ‖y₀‖ := norm_sub_le _ _
      _ ≤ 2 * n := by linarith
  -- `σ = (1 - r/n)⁻¹ < τ`
  have hσ : (1 - r / n)⁻¹ < τ := by
    rw [inv_lt_iff_one_lt_mul₀ hσ0]
    have h1 : 2 * r < (τ - 1) * ‖v‖ := hd.trans_le hdz
    have h2 : r * τ < n * (τ - 1) := by
      have := mul_lt_mul_of_pos_left h1 hτpos
      nlinarith
    have : τ * (1 - r / n) = (n * τ - r * τ) / n := by field_simp
    rw [this, lt_div_iff₀ hn0]
    linarith
  have hseg := hΩc.openSegment_interior_closure_subset_interior (x := y₀)
    (by rw [hΩo.interior_eq]; exact hy₀) hzcl
  rw [hΩo.interior_eq] at hseg
  refine hseg ?_
  rw [openSegment_eq_image']
  refine ⟨(1 - r / n)⁻¹ / τ, ⟨by positivity, (div_lt_one hτpos).2 hσ⟩, ?_⟩
  simp only [add_sub_cancel_left, smul_smul]
  rw [div_mul_cancel₀ _ hτpos.ne']

/-- `S_t(x₀) ⊆ S_{t'}(x₀)` for `t ≤ t'`. -/
theorem sectionAt_mono {Ω : Set (E n)} {u : (E n) → ℝ} {x₀ : E n} {t t' : ℝ} (htt : t ≤ t') :
    sectionAt Ω u x₀ t ⊆ sectionAt Ω u x₀ t' :=
  fun _ hx => ⟨hx.1, by linarith [hx.2]⟩

theorem mem_sectionAt_self {Ω : Set (E n)} {u : (E n) → ℝ} {x₀ : E n} (hx₀ : x₀ ∈ Ω) {t : ℝ}
    (ht : 0 < t) : x₀ ∈ sectionAt Ω u x₀ t :=
  ⟨hx₀, by simp only [sub_self, inner_zero_right, add_zero, lt_add_iff_pos_right]; exact ht⟩

/-- The radius of a bounded section is an upper bound for `‖x - x₀‖`. -/
theorem norm_sub_le_sectionRadius {Ω : Set (E n)} {u : (E n) → ℝ} {x₀ : E n} {t : ℝ}
    (hb : Bornology.IsBounded (sectionAt Ω u x₀ t)) {x : E n} (hx : x ∈ sectionAt Ω u x₀ t) :
    ‖x - x₀‖ ≤ sectionRadius Ω u x₀ t := by
  refine le_csSup ?_ (mem_image_of_mem _ hx)
  obtain ⟨R, hR⟩ := hb.subset_closedBall x₀
  exact ⟨R, by rintro _ ⟨y, hy, rfl⟩; simpa [dist_eq_norm] using hR hy⟩

theorem sectionRadius_le {Ω : Set (E n)} {u : (E n) → ℝ} {x₀ : E n} {t : ℝ}
    (hne : (sectionAt Ω u x₀ t).Nonempty) {R : ℝ}
    (h : ∀ x ∈ sectionAt Ω u x₀ t, ‖x - x₀‖ ≤ R) : sectionRadius Ω u x₀ t ≤ R :=
  csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

theorem sectionRadius_mono {Ω : Set (E n)} {u : (E n) → ℝ} {x₀ : E n} (hx₀ : x₀ ∈ Ω) {t t' : ℝ}
    (ht : 0 < t) (htt : t ≤ t') (hb : Bornology.IsBounded (sectionAt Ω u x₀ t')) :
    sectionRadius Ω u x₀ t ≤ sectionRadius Ω u x₀ t' :=
  sectionRadius_le ⟨x₀, mem_sectionAt_self hx₀ ht⟩ fun _ hx =>
    norm_sub_le_sectionRadius hb (sectionAt_mono htt hx)

/-- The first part of Lemma N (e), for the bundled hypothesis. -/
theorem NearUnitSolution.lemN_e (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (hH : NearUnitSolution Ω u ε) {x₀ : E n} (hx₀ : x₀ ∈ Ω) {t : ℝ} (ht : 0 < t)
    (hcl : closure (sectionAt Ω u x₀ (2 * t)) ⊆ Ω) :
    (∀ x ∈ sectionAt Ω u x₀ t, ∃ y ∈ sectionAt Ω u x₀ (2 * t),
      x - x₀ = (1 - sectC₃ n) • (y - x₀)) ∧
    sectionRadius Ω u x₀ t ≤ (1 - sectC₃ n) * sectionRadius Ω u x₀ (2 * t) := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h2t : 0 < 2 * t := by linarith
  set S := sectionAt Ω u x₀ (2 * t) with hS
  have hSeq := sectionAt_eq_sectionOf Ω u x₀ (2 * t)
  obtain ⟨hSo, hSc⟩ := sectionOf_isOpen_convex hH.isOpen hH.convexOn (gradient u x₀)
    (u x₀ - ⟪gradient u x₀, x₀⟫_ℝ + 2 * t)
  rw [← hSeq] at hSo hSc
  have hSb : Bornology.IsBounded S := hH.isBounded.subset fun x (hx : x ∈ S) => hx.1
  have hx₀S : x₀ ∈ S := mem_sectionAt_self hx₀ h2t
  obtain ⟨A, b, -, hB1, hBn⟩ := exists_normalization_of_isOpen hSo hSc hSb ⟨x₀, hx₀S⟩
  have hBN := hH.normalize hn (hSeq ▸ ⟨x₀, hx₀S⟩) (hSeq ▸ hcl) A b (hSeq ▸ hB1) (hSeq ▸ hBn)
  obtain ⟨hH', -, -, hk1, -, -⟩ := hBN
  have hD := nearUnit_normalized_sectionAt hn hH.isOpen hH.convex hH.ball_subset hH.subset_ball hH.cont
    hH.convexOn hH.frontier_eq hH.eps_pos hH.eps_le hH.ge hH.le hx₀ h2t hcl A b hB1 hBn
  obtain ⟨hheight, -, -, hlev, -⟩ := hD
  set c := |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) with hc
  rw [hheight] at hk1
  rw [← hSeq] at hH'
  have hũ : normFun u A b (gradient u x₀) (u x₀ - ⟪gradient u x₀, x₀⟫_ℝ + 2 * t) c =
      fun y => c * (u (A.symm (y - b)) -
        (u x₀ + ⟪gradient u x₀, A.symm (y - b) - x₀⟫_ℝ + 2 * t)) := by
    funext y; simp only [normFun, inner_sub_right]; ring
  rw [hũ] at hH'
  have hc3 : sectC₃ n = sectRho₂ n / n := rfl
  have hρ₂n : sectRho₂ n < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    linarith [sectRho₂_le_quarter n]
  -- the key inclusion
  have key : ∀ x ∈ sectionAt Ω u x₀ t, ∃ y ∈ S, x - x₀ = (1 - sectC₃ n) • (y - x₀) := by
    intro x hx
    have hTx : A x + b ∈ {y ∈ (fun x => A x + b) '' S | (fun y => c * (u (A.symm (y - b)) -
        (u x₀ + ⟪gradient u x₀, A.symm (y - b) - x₀⟫_ℝ + 2 * t))) y <
          -(c * (2 * t)) + c * (2 * t) * t / (2 * t)} := by
      rw [← hlev t ht (by linarith)]; exact mem_image_of_mem _ hx
    obtain ⟨hTxΩ', hlt⟩ := hTx
    have hlt' : (fun y => c * (u (A.symm (y - b)) -
        (u x₀ + ⟪gradient u x₀, A.symm (y - b) - x₀⟫_ℝ + 2 * t))) (A x + b) ≤
          -sectM₁ n / 2 := by
      have : -(c * (2 * t)) + c * (2 * t) * t / (2 * t) = -(c * (2 * t)) / 2 := by
        field_simp; ring
      rw [this] at hlt
      linarith
    have hdist := hH'.two_mul_sectRho₂_lt hTxΩ' hlt'
    have hmem := add_inv_smul_sub_mem_of_lt_infDist hH'.isOpen hH'.convex hH'.subset_ball
      (sectRho₂_pos n) hρ₂n (mem_image_of_mem _ hx₀S) hTxΩ' hdist
    obtain ⟨y, hyS, hy⟩ := hmem
    refine ⟨y, hyS, ?_⟩
    have hAy : A y = A x₀ + (1 - sectRho₂ n / n)⁻¹ • (A x - A x₀) := by
      have := congrArg (fun z => z - b) hy
      simp only [add_sub_cancel_right] at this
      rw [this]; abel_nf
    have hσ0 : (1 - sectRho₂ n / n) ≠ 0 := by
      rw [sub_ne_zero, ne_comm, ne_eq, div_eq_one_iff_eq hn0.ne']; exact hρ₂n.ne
    have : A (y - x₀) = (1 - sectRho₂ n / n)⁻¹ • A (x - x₀) := by
      rw [map_sub, map_sub, hAy]; abel
    have h2 : y - x₀ = (1 - sectRho₂ n / n)⁻¹ • (x - x₀) := by
      have := congrArg A.symm this
      simpa using this
    rw [h2, smul_smul, hc3, mul_inv_cancel₀ hσ0, one_smul]
  refine ⟨key, ?_⟩
  have hc31 : 0 ≤ 1 - sectC₃ n := by linarith [sectC₃_le_quarter n]
  refine sectionRadius_le ⟨x₀, mem_sectionAt_self hx₀ ht⟩ fun x hx => ?_
  obtain ⟨y, hyS, hy⟩ := key x hx
  rw [hy, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc31]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_sectionRadius hSb hyS) hc31

/-- **Lemma N (e)** (`w2p:lem:N.e`), first part: let `(Ω, u)` satisfy `(H_ε)` (Definition 0.5).
If `x₀ ∈ Ω`, `t > 0` and `S_{2t}(x₀)` is compactly contained, then
`S_t(x₀) - x₀ ⊆ (1 - c₃)(S_{2t}(x₀) - x₀)` and `R_t(x₀) ≤ (1 - c₃) R_{2t}(x₀)`, with the universal
`c₃ = sectC₃ n`. Graph dependencies: `w2p:lem:N.d` (normalization of `S_{2t}(x₀)`,
`T(S_t(x₀)) = {ũ < -κ/2}`), `w2p:lem:N.b` (on the normalized pair), `ext:w2p:F:convex`
(`[y₀, z) ⊆ Ω̃`). -/
theorem section_sub_center_subset_smul (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n)
    (hu : ContinuousOn u (closure Ω)) (huc : ConvexOn ℝ Ω u) (hu0 : ∀ x ∈ frontier Ω, u x = 0)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hGE : DetHessianGE Ω u (1 - ε))
    (hLE : DetHessianLE Ω u (1 + ε)) {x₀ : E n} (hx₀ : x₀ ∈ Ω) {t : ℝ} (ht : 0 < t)
    (hcl : closure (sectionAt Ω u x₀ (2 * t)) ⊆ Ω) :
    (fun x => x - x₀) '' sectionAt Ω u x₀ t ⊆
      (1 - sectC₃ n) • ((fun x => x - x₀) '' sectionAt Ω u x₀ (2 * t)) ∧
    sectionRadius Ω u x₀ t ≤ (1 - sectC₃ n) * sectionRadius Ω u x₀ (2 * t) := by
  have hH : NearUnitSolution Ω u ε := ⟨hΩo, hΩc, hB1, hBn, hu, huc, hu0, hε, hε2, hGE, hLE⟩
  obtain ⟨key, hR⟩ := hH.lemN_e hn hx₀ ht hcl
  refine ⟨?_, hR⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := key x hx
  exact ⟨y - x₀, mem_image_of_mem _ hy, hxy.symm⟩

/-- The exponent `b = log₂ (1/(1 - c₃))` of Lemma N (e). -/
noncomputable def sectExpB (n : ℕ) : ℝ := Real.logb 2 (1 / (1 - sectC₃ n))

theorem two_rpow_sectExpB (n : ℕ) [NeZero n] : (2 : ℝ) ^ sectExpB n = 1 / (1 - sectC₃ n) := by
  have : 0 < 1 - sectC₃ n := by linarith [sectC₃_le_quarter n]
  exact Real.rpow_logb (by norm_num) (by norm_num) (by positivity)

theorem sectExpB_pos (n : ℕ) [NeZero n] : 0 < sectExpB n := by
  have h0 := sectC₃_pos n
  have h1 : 0 < 1 - sectC₃ n := by linarith [sectC₃_le_quarter n]
  unfold sectExpB
  apply Real.logb_pos (by norm_num)
  rw [lt_div_iff₀ h1]; linarith

theorem sectExpB_le_one (n : ℕ) [NeZero n] : sectExpB n ≤ 1 := by
  have h1 : 0 < 1 - sectC₃ n := by linarith [sectC₃_le_quarter n]
  unfold sectExpB
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_one, div_le_iff₀ h1]
  linarith [sectC₃_le_quarter n]

/-- **Lemma N (e)** (`w2p:lem:N.e`), the consequence: for `ρ ∈ (0, 1/2]` there is `h_ρ ∈ (0, 1]`
with the property of Lemma N (c) (`closure (S_h(x₀)) ⊆ B_{ρ/2}(x₀)`, compactly contained, inside
`Ω_{ρ/2}`, for `x₀ ∈ Ω_ρ`, `0 < h ≤ h_ρ`) such that `R_t(x₀) ≤ ρ (t/h_ρ)^b` for every `(Ω, u)`
satisfying `(H_ε)`, `x₀ ∈ Ω_ρ` and `0 < t ≤ h_ρ`, where `b = log₂ (1/(1 - c₃)) ∈ (0, 1]`
(`sectExpB n`). Graph dependencies: `w2p:lem:N.c` (`R_{h_ρ}(x₀) ≤ ρ/2` and compact containment),
the first part of this lemma. -/
theorem exists_sectionRadius_le_rpow (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) :
    0 < sectExpB n ∧ sectExpB n ≤ 1 ∧
    ∃ hρ' : ℝ, 0 < hρ' ∧ hρ' ≤ 1 ∧
      ∀ (Ω : Set (E n)) (u : (E n) → ℝ) (ε : ℝ), IsOpen Ω → Convex ℝ Ω → ball 0 1 ⊆ Ω →
        Ω ⊆ ball 0 n → ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u →
        (∀ x ∈ frontier Ω, u x = 0) → 0 < ε → ε ≤ 1 / 2 → DetHessianGE Ω u (1 - ε) →
        DetHessianLE Ω u (1 + ε) →
        ∀ x₀ ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)},
          (∀ h : ℝ, 0 < h → h ≤ hρ' →
            closure (sectionAt Ω u x₀ h) ⊆ ball x₀ (ρ / 2) ∧
              closure (sectionAt Ω u x₀ h) ⊆ Ω ∧
              sectionAt Ω u x₀ h ⊆ {x ∈ Ω | ρ / 2 < infDist x (frontier Ω)}) ∧
          ∀ t : ℝ, 0 < t → t ≤ hρ' → sectionRadius Ω u x₀ t ≤ ρ * (t / hρ') ^ sectExpB n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hρ', hρ'0, hρ'1, hc⟩ := exists_section_subset_ball hn hρ hρ2
  refine ⟨sectExpB_pos n, sectExpB_le_one n, hρ', hρ'0, hρ'1, ?_⟩
  intro Ω u ε hΩo hΩc hB1 hBn hu huc hu0 hε hε2 hGE hLE x₀ hx₀
  have hH : NearUnitSolution Ω u ε := ⟨hΩo, hΩc, hB1, hBn, hu, huc, hu0, hε, hε2, hGE, hLE⟩
  have hNc := hc Ω u ε hΩo hΩc hB1 hBn hu huc hu0 hε hε2 hGE hLE x₀ hx₀
  refine ⟨hNc, ?_⟩
  intro t ht hth
  have hx₀Ω : x₀ ∈ Ω := hx₀.1
  set q := 1 - sectC₃ n with hq
  have hq0 : 0 < q := by linarith [sectC₃_le_quarter n]
  have hq1 : q ≤ 1 := by linarith [sectC₃_pos n]
  -- bounded sections
  have hbdd : ∀ s, Bornology.IsBounded (sectionAt Ω u x₀ s) := fun s =>
    hH.isBounded.subset fun x (hx : x ∈ sectionAt Ω u x₀ s) => hx.1
  -- `R_{h_ρ / 2^j} ≤ q^j ρ/2`
  have hdy : ∀ j : ℕ, sectionRadius Ω u x₀ (hρ' / 2 ^ j) ≤ q ^ j * (ρ / 2) := by
    intro j
    induction j with
    | zero =>
      simp only [pow_zero, div_one, one_mul]
      refine sectionRadius_le ⟨x₀, mem_sectionAt_self hx₀Ω hρ'0⟩ fun x hx => ?_
      have := (hNc hρ' hρ'0 le_rfl).1 (subset_closure hx)
      rw [mem_ball, dist_eq_norm] at this
      exact this.le
    | succ j ih =>
      have hpos : 0 < hρ' / 2 ^ (j + 1) := by positivity
      have h2 : 2 * (hρ' / 2 ^ (j + 1)) = hρ' / 2 ^ j := by rw [pow_succ]; field_simp
      have hcl : closure (sectionAt Ω u x₀ (2 * (hρ' / 2 ^ (j + 1)))) ⊆ Ω := by
        rw [h2]
        exact (hNc _ (by positivity) (div_le_self hρ'0.le (one_le_pow₀ (by norm_num)))).2.1
      have := (hH.lemN_e hn hx₀Ω hpos hcl).2
      rw [h2] at this
      calc sectionRadius Ω u x₀ (hρ' / 2 ^ (j + 1)) ≤ q * sectionRadius Ω u x₀ (hρ' / 2 ^ j) :=
            this
        _ ≤ q * (q ^ j * (ρ / 2)) := mul_le_mul_of_nonneg_left ih hq0.le
        _ = q ^ (j + 1) * (ρ / 2) := by ring
  -- choose `j` with `2^j ≤ h_ρ / t < 2^{j+1}`
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (x := hρ' / t) (y := (2 : ℝ))
    (by rw [le_div_iff₀ ht, one_mul]; exact hth) (by norm_num)
  have htj : t ≤ hρ' / 2 ^ j := by
    rw [le_div_iff₀ (by positivity)]; rw [le_div_iff₀ ht] at hj1; linarith
  have hR := (sectionRadius_mono hx₀Ω ht htj (hbdd _)).trans (hdy j)
  -- `q^j = (2^{-j})^b ≤ (2 t / h_ρ)^b ≤ 2 (t/h_ρ)^b`
  set b := sectExpB n with hb
  have hb0 : 0 < b := sectExpB_pos n
  have hqb : q = ((2 : ℝ) ^ b)⁻¹ := by rw [two_rpow_sectExpB, one_div, inv_inv]
  have hqj : q ^ j = (((2 : ℝ) ^ j)⁻¹) ^ b := by
    rw [hqb, ← Real.rpow_natCast, ← Real.rpow_natCast, Real.inv_rpow (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_mul (by norm_num), mul_comm]
  have hlt : ((2 : ℝ) ^ j)⁻¹ ≤ 2 * (t / hρ') := by
    rw [div_lt_iff₀ ht, pow_succ] at hj2
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have : hρ' ≤ 2 ^ j * 2 * t := hj2.le
    rw [show 2 * (t / hρ') * 2 ^ j = (2 ^ j * 2 * t) / hρ' by ring, le_div_iff₀ hρ'0,
      one_mul]
    exact this
  have h2b : (2 : ℝ) ^ b ≤ 2 := by
    rw [two_rpow_sectExpB, div_le_iff₀ hq0]; linarith [sectC₃_le_quarter n]
  have hfin : q ^ j ≤ 2 * (t / hρ') ^ b := by
    rw [hqj]
    calc (((2 : ℝ) ^ j)⁻¹) ^ b ≤ (2 * (t / hρ')) ^ b :=
          Real.rpow_le_rpow (by positivity) hlt hb0.le
      _ = 2 ^ b * (t / hρ') ^ b := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (t / hρ') ^ b :=
          mul_le_mul_of_nonneg_right h2b (Real.rpow_nonneg (by positivity) _)
  calc sectionRadius Ω u x₀ t ≤ q ^ j * (ρ / 2) := hR
    _ ≤ 2 * (t / hρ') ^ b * (ρ / 2) := mul_le_mul_of_nonneg_right hfin (by positivity)
    _ = ρ * (t / hρ') ^ b := by ring

end MongeAmpere

end
