/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.Decay.TangentParaboloid
import MongeAmpere.Convex.AffineNormalization

/-!
# Lemma P: the stopping height and part (ii); the normalization of a section

Lemma P (`w2p:lem:P`): the stopping height `t̄ = sup {t > 0 : R_t(x₀)² > λ t}` at
`x₀ ∈ A_λ ∩ Ω_{ρ'}` satisfies `0 < t̄ ≤ 4n²/λ ≤ h/(2K³)`, (i) `R_{t̄}² ≥ λ t̄` and `R_t² ≤ λ t` for
`t > t̄`, and
(ii) `S_{t̄}(x₀) ⊆ A_{λ/(8K)}`.

We also package Lemma N (d) for a compactly contained section `S_s(x₀)` (`lemP_normalize`) and the
volume lower bound `|S_t(x₀)| ≥ |B₁| (t/m₂)^{n/2}` (`volume_sectionAt_ge`), used in Step 1 of
Lemma P and in the decay lemma.

## Main results

* `stoppingHeight_bounds` (`w2p:lem:P#stopping-height`).
* `section_stoppingHeight_subset_setA` (`w2p:lem:P#part-ii`).
-/

@[expose] public section

namespace MongeAmpere

open scoped InnerProductSpace RealInnerProductSpace

/-- The normalized function of Lemma N (d) for the section `S_s(x₀)` and `T x = A x + b`:
`ũ(y) = c (u - ℓ_{x₀} - s)(T⁻¹ y)` with `c = |det A|^{2/n}`. -/
noncomputable def secNormFun {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun y => |(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| ^ (2 / n : ℝ) *
    (u (A.symm (y - b)) - (u x₀ + ⟪gradient u x₀, A.symm (y - b) - x₀⟫_ℝ + s))

end MongeAmpere

end

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### Lemma N (d) for a section `S_s(x₀)` -/

/-- Lemma N (d) (`w2p:lem:N.d`) for a compactly contained section `S_s(x₀)`, in the form used in
Section 4. -/
theorem lemP_normalize (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (hH : NearUnitSolution Ω u ε) {x₀ : E n} (hx₀ : x₀ ∈ Ω) {s : ℝ} (hs : 0 < s)
    (hcl : closure (sectionAt Ω u x₀ s) ⊆ Ω) (A : (E n) ≃L[ℝ] (E n)) (b : E n)
    (hTB1 : ball 0 1 ⊆ (fun x => A x + b) '' sectionAt Ω u x₀ s)
    (hTBn : (fun x => A x + b) '' sectionAt Ω u x₀ s ⊆ ball 0 n) :
    IsNearUnitSolution ε ((fun x => A x + b) '' sectionAt Ω u x₀ s) (secNormFun u x₀ s A b) ∧
    (∀ y ∈ closure ((fun x => A x + b) '' sectionAt Ω u x₀ s),
      -(|(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) * s) ≤ secNormFun u x₀ s A b y) ∧
    sectM₁ n ≤ |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) * s ∧
    |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) * s ≤ sectM₂ n ∧
    volume (ball (0 : E n) 1) * ENNReal.ofReal ((s / sectM₂ n) ^ ((n : ℝ) / 2)) ≤
      volume (sectionAt Ω u x₀ s) ∧
    ‖(A.symm : (E n) →L[ℝ] (E n))‖ ≤ Metric.diam (sectionAt Ω u x₀ s) / 2 ∧
    (∀ t : ℝ, 0 < t → t ≤ s → (fun x => A x + b) '' sectionAt Ω u x₀ t =
      {y ∈ (fun x => A x + b) '' sectionAt Ω u x₀ s | secNormFun u x₀ s A b y <
        -(|(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) * s) +
          |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) * s * t / s}) ∧
    ∀ x₁ ∈ sectionAt Ω u x₀ s, ∀ y ∈ (fun x => A x + b) '' sectionAt Ω u x₀ s,
      secNormFun u x₀ s A b y - (secNormFun u x₀ s A b (A x₁ + b) +
          ⟪gradient (secNormFun u x₀ s A b) (A x₁ + b), y - (A x₁ + b)⟫) =
        |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) *
          (u (A.symm (y - b)) - (u x₁ + ⟪gradient u x₁, A.symm (y - b) - x₁⟫)) := by
  have hSeq := sectionAt_eq_sectionOf Ω u x₀ s
  have hx₀S : x₀ ∈ sectionAt Ω u x₀ s := mem_sectionAt_self hx₀ hs
  obtain ⟨hheight, -, -, hsec, htan⟩ :=
      nearUnit_normalized_sectionAt hn hH.isOpen hH.convex hH.ball_subset
    hH.subset_ball hH.cont hH.convexOn hH.frontier_eq hH.eps_pos hH.eps_le hH.ge hH.le hx₀ hs
    hcl A b hTB1 hTBn
  rw [hSeq] at hTB1 hTBn hcl hx₀S
  obtain ⟨hH', -, hmin, hk1, hk2, hv1, -, hj⟩ :=
      nearUnit_normalized_section hn hH.isOpen hH.convex hH.ball_subset
    hH.subset_ball hH.cont hH.convexOn hH.frontier_eq hH.eps_pos hH.eps_le hH.ge hH.le
    ⟨x₀, hx₀S⟩ hcl A b hTB1 hTBn
  rw [← hSeq] at hH' hmin hv1 hj
  rw [hheight] at hmin hk1 hk2 hv1
  have hfun : (fun y => |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) *
      (u (A.symm (y - b)) - (⟪gradient u x₀, A.symm (y - b)⟫ +
        (u x₀ - ⟪gradient u x₀, x₀⟫ + s)))) = secNormFun u x₀ s A b := by
    funext y
    simp only [secNormFun, inner_sub_right]
    ring
  rw [hfun] at hH' hmin
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hH'
  exact ⟨⟨hn, hH.eps_pos, hH.eps_le, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, hmin, hk1, hk2, hv1,
    hj, hsec, htan⟩

/-- The volume lower bound of Lemma N (d) (`w2p:lem:N.d`): if `S_t(x₀)` is compactly contained,
`|S_t(x₀)| ≥ |B₁| (t/m₂)^{n/2}`. -/
theorem volume_sectionAt_ge (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (hH : NearUnitSolution Ω u ε) {x₀ : E n} (hx₀ : x₀ ∈ Ω) {t : ℝ} (ht : 0 < t)
    (hcl : closure (sectionAt Ω u x₀ t) ⊆ Ω) :
    volume (ball (0 : E n) 1) * ENNReal.ofReal ((t / sectM₂ n) ^ ((n : ℝ) / 2)) ≤
      volume (sectionAt Ω u x₀ t) := by
  have : NeZero n := ⟨by omega⟩
  have hSeq := sectionAt_eq_sectionOf Ω u x₀ t
  obtain ⟨hSo, hSc⟩ := sectionOf_isOpen_convex hH.isOpen hH.convexOn (gradient u x₀)
    (u x₀ - ⟪gradient u x₀, x₀⟫_ℝ + t)
  rw [← hSeq] at hSo hSc
  obtain ⟨A, b, -, hB1, hBn⟩ := exists_normalization_of_isOpen hSo hSc
    (hH.sectionAt_isBounded x₀ t) ⟨x₀, mem_sectionAt_self hx₀ ht⟩
  exact (lemP_normalize hn hH hx₀ ht hcl A b hB1 hBn).2.2.2.2.1

/-! ### The stopping height -/

theorem NearUnitSolution.stopHeight_facts (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (hH : NearUnitSolution Ω u ε) {lam : ℝ} (hlam : 0 < lam) {x₀ : E n} (hx₀ : x₀ ∈ setA Ω u lam) :
    0 < stopHeight Ω u lam x₀ ∧ stopHeight Ω u lam x₀ ≤ 4 * n ^ 2 / lam ∧
      lam * stopHeight Ω u lam x₀ ≤ sectionRadius Ω u x₀ (stopHeight Ω u lam x₀) ^ 2 ∧
      ∀ t : ℝ, stopHeight Ω u lam x₀ < t → sectionRadius Ω u x₀ t ^ 2 ≤ lam * t := by
  set T := {t : ℝ | 0 < t ∧ lam * t < sectionRadius Ω u x₀ t ^ 2} with hT
  have hst : stopHeight Ω u lam x₀ = sSup T := rfl
  rw [hst]
  have hx₀Ω : x₀ ∈ Ω := hx₀.1
  have hne : T.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    refine hx₀.2 ((hH.mem_setD_iff hn hlam hx₀Ω).2 fun t ht => ?_)
    by_contra hlt
    push Not at hlt
    have : t ∈ T := ⟨ht, hlt⟩
    rw [hemp] at this
    exact this
  have hbdd : ∀ t ∈ T, t < 4 * n ^ 2 / lam := by
    rintro t ⟨ht, hlt⟩
    rw [lt_div_iff₀ hlam]
    have h0 := sectionRadius_nonneg' hx₀Ω ht (hH.sectionAt_isBounded x₀ t)
    have h1 := hH.sectionRadius_le hx₀Ω ht
    have : sectionRadius Ω u x₀ t ^ 2 ≤ (2 * n) ^ 2 := pow_le_pow_left₀ h0 h1 2
    nlinarith
  have hbdd' : BddAbove T := ⟨4 * n ^ 2 / lam, fun t ht => (hbdd t ht).le⟩
  obtain ⟨t₁, ht₁⟩ := hne
  have hpos : 0 < sSup T := ht₁.1.trans_le (le_csSup hbdd' ht₁)
  refine ⟨hpos, csSup_le ⟨t₁, ht₁⟩ fun t ht => (hbdd t ht).le, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    set R := sectionRadius Ω u x₀ (sSup T) with hR
    obtain ⟨t, htT, ht⟩ := exists_lt_of_lt_csSup ⟨t₁, ht₁⟩
      (show R ^ 2 / lam < sSup T by rw [div_lt_iff₀ hlam]; linarith)
    have htle : t ≤ sSup T := le_csSup hbdd' htT
    have hRt := sectionRadius_mono hx₀Ω htT.1 htle (hH.sectionAt_isBounded x₀ _)
    have h0 := sectionRadius_nonneg' hx₀Ω htT.1 (hH.sectionAt_isBounded x₀ t)
    have h1 : sectionRadius Ω u x₀ t ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ h0 hRt 2
    have h2 := htT.2
    rw [div_lt_iff₀ hlam] at ht
    linarith
  · intro t ht
    by_contra hlt
    push Not at hlt
    have htT : t ∈ T := ⟨hpos.trans ht, hlt⟩
    exact absurd (le_csSup hbdd' htT) (not_le.2 ht)

/-- **Lemma P, the stopping height** (`w2p:lem:P#stopping-height`). Let `n ≥ 2`, `C_P` a constant
(only `K = cor3bK CP n` enters), `ρ' ∈ (0, 1/2]`, `h = h_{ρ'}` the constant of Lemma N (c) (any
`h` with `IsSectionScale n ρ' h`) and `λ ≥ λ_P = 8n²K³/h`. Let `(Ω, u)` satisfy `(H_ε)`,
`x₀ ∈ A_λ ∩ Ω_{ρ'}` and `t̄ = sup {t > 0 : R_t(x₀)² > λ t}` (`stopHeight Ω u λ x₀`). Then
`0 < t̄ ≤ 4n²/λ ≤ h/(2K³)`; (i) `R_{t̄}(x₀)² ≥ λ t̄` and `R_t(x₀)² ≤ λ t` for `t > t̄`; and all
sections `S_t(x₀)` with `0 < t ≤ h` are compactly contained. Graph dependencies: `w2p:lem:D`
(part (c)), `w2p:lem:N.c` (through `IsSectionScale`). -/
theorem stoppingHeight_bounds (hn : 2 ≤ n) (CP : ℝ → ℝ) {ρ' h : ℝ}
    (hh : IsSectionScale n ρ' h) {lam : ℝ} (hlam : 8 * n ^ 2 * cor3bK CP n ^ 3 / h ≤ lam)
    {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ} (hH : IsNearUnitSolution ε Ω u) {x₀ : E n}
    (hx₀ : x₀ ∈ setA Ω u lam ∩ {x ∈ Ω | ρ' < infDist x (frontier Ω)}) :
    0 < stopHeight Ω u lam x₀ ∧ stopHeight Ω u lam x₀ ≤ 4 * n ^ 2 / lam ∧
      4 * n ^ 2 / lam ≤ h / (2 * cor3bK CP n ^ 3) ∧
      lam * stopHeight Ω u lam x₀ ≤ sectionRadius Ω u x₀ (stopHeight Ω u lam x₀) ^ 2 ∧
      (∀ t : ℝ, stopHeight Ω u lam x₀ < t → sectionRadius Ω u x₀ t ^ 2 ≤ lam * t) ∧
      ∀ t : ℝ, 0 < t → t ≤ h → closure (sectionAt Ω u x₀ t) ⊆ Ω := by
  have hK := cor3bK_pos CP n
  have hh0 := hh.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlam0 : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  obtain ⟨h1, h2, h3, h4⟩ := hH.sectHyp.stopHeight_facts hn hlam0 hx₀.1
  refine ⟨h1, h2, ?_, h3, h4, fun t ht hth => (hh.2.2 Ω u ε hH x₀ hx₀.2 t ht hth).2.1⟩
  rw [div_le_div_iff₀ hlam0 (by positivity)]
  rw [div_le_iff₀ hh0] at hlam
  linarith

/-- **Lemma P (ii)** (`w2p:lem:P#part-ii`). In the situation of Lemma P (with `C_P` satisfying the
conclusion of Lemma M, `K = cor3bK CP n`, and `ε ≤ ε₁ = cor3bε₁ CP n`),
`S_{t̄}(x₀) ⊆ A_{λ/(8K)}`. Graph dependencies: `w2p:lem:P#stopping-height`, `w2p:cor:3b` (first
inclusion, at `x ∈ S_{t̄}(x₀)`), `w2p:lem:D` (part (c)). -/
theorem section_stoppingHeight_subset_setA (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n)
    {ρ' h : ℝ}
    (hh : IsSectionScale n ρ' h) {lam : ℝ} (hlam : 8 * n ^ 2 * cor3bK CP n ^ 3 / h ≤ lam)
    {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ} (hH : IsNearUnitSolution ε Ω u) (hε : ε ≤ cor3bε₁ CP n)
    {x₀ : E n} (hx₀ : x₀ ∈ setA Ω u lam ∩ {x ∈ Ω | ρ' < infDist x (frontier Ω)}) :
    sectionAt Ω u x₀ (stopHeight Ω u lam x₀) ⊆ setA Ω u (lam / (8 * cor3bK CP n)) := by
  have hS := hH.sectHyp
  set K := cor3bK CP n with hKdef
  have hK4 : 4 ≤ K := four_le_cor3bK CP n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlam0 : 0 < lam := lt_of_lt_of_le (by have := hh.1; positivity) hlam
  obtain ⟨ht0, ht1, ht2, hRt, -, hcl⟩ := stoppingHeight_bounds hn CP hh hlam hH hx₀
  set tb := stopHeight Ω u lam x₀ with htb
  rw [← hKdef] at ht2
  have hx₀Ω : x₀ ∈ Ω := hx₀.1.1
  have hKt : K * tb ≤ h := by
    have h1 : tb ≤ h / (2 * K ^ 3) := ht1.trans ht2
    have h2 : K * (h / (2 * K ^ 3)) ≤ h := by
      rw [show K * (h / (2 * K ^ 3)) = h / (2 * K ^ 2) by field_simp]
      exact div_le_self hh.1.le (by nlinarith)
    calc K * tb ≤ K * (h / (2 * K ^ 3)) := by gcongr
      _ ≤ h := h2
  have hclK := hcl (K * tb) (by positivity) hKt
  intro x hx
  have hxΩ : x ∈ Ω := hx.1
  have hsub := ((sections_engulf_of_isModelFamily hn hCP hS hε).1 x₀ hx₀Ω tb ht0 hclK x hx).2
  -- `R_{t̄}(x₀) ≤ 2 R_{K t̄}(x)`
  have hb := hS.sectionAt_isBounded x (K * tb)
  have hR : sectionRadius Ω u x₀ tb ≤ 2 * sectionRadius Ω u x (K * tb) :=
    MongeAmpere.sectionRadius_le ⟨x₀, mem_sectionAt_self hx₀Ω ht0⟩ fun y hy =>
      norm_sub_le_two_mul_sectionRadius hb (hsub hy) (hsub (mem_sectionAt_self hx₀Ω ht0))
  have h0 := sectionRadius_nonneg' hx₀Ω ht0 (hS.sectionAt_isBounded x₀ tb)
  have hR2 : sectionRadius Ω u x₀ tb ^ 2 ≤ 4 * sectionRadius Ω u x (K * tb) ^ 2 := by
    nlinarith
  refine ⟨hxΩ, fun hD => ?_⟩
  have := (hS.mem_setD_iff hn (by positivity) hxΩ).1 hD (K * tb) (by positivity)
  have h3 : lam / (8 * K) * (K * tb) = lam * tb / 8 := by field_simp
  rw [h3] at this
  have : 0 < lam * tb := by positivity
  linarith

end MongeAmpere

end
