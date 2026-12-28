/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.NearUnitDensity.GradientNearMinimum
public import MongeAmpere.Section.NearUnitDensity.JohnNormalization
public import MongeAmpere.Section.NearUnitDensity.GeometricShrinking
import MongeAmpere.Section.NearUnitDensity.CompactContainment
import MongeAmpere.Convex.ClosureConvexEnvelope
import MongeAmpere.Convex.AffineNormalization

/-!
# Corollary 3(b): engulfing for sections

Corollary 3(b) (`w2p:cor:3b`), its normalization `w2p:cor:3b#normalize` and steps
`w2p:cor3b:step1`–`w2p:cor3b:step3`.

The constants `K` and `ε₁` depend on the constant `C_P` of Lemma M through `s₀`, `ε_g`, `C_g`
of Lemma G; they are defined for a function `CP`, and the results are stated for every `CP`
satisfying the conclusion of Lemma M (`IsModelFamily CP n`).
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- `K = max {4, m₂/s₀, 256 n² C_g² m₂/m₁²}` (before Corollary 3(b)). -/
noncomputable def cor3bK (CP : ℝ → ℝ) (n : ℕ) : ℝ :=
  max (max 4 (sectM₂ n / lemGs₀ CP n)) (256 * n ^ 2 * lemGCg CP n ^ 2 * sectM₂ n / sectM₁ n ^ 2)

/-- `ε₁ = min {ε_g, (m₁/(16 n C_g))²}` (before Corollary 3(b)). -/
noncomputable def cor3bε₁ (CP : ℝ → ℝ) (n : ℕ) : ℝ :=
  min (lemGεg CP n) ((sectM₁ n / (16 * n * lemGCg CP n)) ^ 2)

theorem four_le_cor3bK (CP : ℝ → ℝ) (n : ℕ) : 4 ≤ cor3bK CP n :=
  le_max_of_le_left (le_max_left _ _)

theorem cor3bε₁_pos (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) :
    0 < cor3bε₁ CP n := by
  have : NeZero n := ⟨by omega⟩
  have := hCP.Cg_pos hn
  have := sectM₁_pos n
  have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact lt_min (hCP.εg_pos hn) (by positivity)

/-- **Corollary 3(b), normalization** (`w2p:cor:3b#normalize`). Let `(Ω', ũ)` satisfy `(H_ε)`
with `ε ≤ ε₁`, `m₁ ≤ κ ≤ m₂`, `ũ ≥ -κ` in `Ω'`, and `y₁ ∈ Ω'` with `ũ(y₁) < -κ + κ/K`. Then
`2n |∇ũ(y₁)| ≤ m₁/4 ≤ κ/4` (Lemma G with `s = κ/K ≤ m₂/K ≤ s₀`). Graph dependencies:
`w2p:lem:N.d`, `w2p:lem:G`. -/
theorem cor3b_normalize (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {Ω' : Set (E n)}
    {ũ : (E n) → ℝ} {ε : ℝ} (h : NearUnitSolution Ω' ũ ε) (hε : ε ≤ cor3bε₁ CP n) {κ : ℝ}
    (hκ1 : sectM₁ n ≤ κ) (hκ2 : κ ≤ sectM₂ n) (hmin : ∀ y ∈ Ω', -κ ≤ ũ y) {y₁ : E n}
    (hy₁ : y₁ ∈ Ω') (hy₁u : ũ y₁ < -κ + κ / cor3bK CP n) :
    2 * n * ‖gradient ũ y₁‖ ≤ sectM₁ n / 4 ∧ sectM₁ n / 4 ≤ κ / 4 := by
  have : NeZero n := ⟨by omega⟩
  set K := cor3bK CP n with hK
  set Cg := lemGCg CP n
  set m₁ := sectM₁ n
  set m₂ := sectM₂ n
  have hK4 : 4 ≤ K := four_le_cor3bK CP n
  have hK0 : 0 < K := by linarith
  have hCg : 0 < Cg := hCP.Cg_pos hn
  have hm₁ : 0 < m₁ := sectM₁_pos n
  have hm₂ : 0 < m₂ := sectM₂_pos (by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs₀ := hCP.s₀_pos
  have hκ0 : 0 < κ := hm₁.trans_le hκ1
  set X := m₁ / (16 * n * Cg) with hX
  have hX0 : 0 < X := by positivity
  set s := κ / K with hs
  have hs0 : 0 ≤ s := by positivity
  have hsm₂ : s ≤ m₂ / K := div_le_div_of_nonneg_right hκ2 hK0.le
  have hss₀ : s ≤ lemGs₀ CP n := by
    refine hsm₂.trans ?_
    rw [div_le_iff₀ hK0]
    have : m₂ / lemGs₀ CP n ≤ K := le_max_of_le_left (le_max_right _ _)
    rw [div_le_iff₀ hs₀] at this
    linarith
  have hsX : s ≤ X ^ 2 := by
    refine hsm₂.trans ?_
    rw [div_le_iff₀ hK0]
    have h3 : 256 * n ^ 2 * Cg ^ 2 * m₂ / m₁ ^ 2 ≤ K := le_max_right _ _
    have he : 256 * (n : ℝ) ^ 2 * Cg ^ 2 * m₂ / m₁ ^ 2 = m₂ / X ^ 2 := by
      rw [hX]; field_simp; ring
    rw [he, div_le_iff₀ (by positivity)] at h3
    linarith
  have hεX : ε ≤ X ^ 2 := hε.trans (min_le_right _ _)
  have hεg : ε ≤ lemGεg CP n := hε.trans (min_le_left _ _)
  have hus : ∀ x ∈ Ω', ũ y₁ ≤ ũ x + s := fun x hx => by
    have := hmin x hx
    have : -κ + κ / K = -κ + s := rfl
    linarith
  have hG := norm_gradient_le_near_minimum hn hCP h hεg hy₁ hs0 hss₀ hus
  have h1 : Real.sqrt s ≤ X := by
    calc Real.sqrt s ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt hsX
      _ = X := Real.sqrt_sq hX0.le
  have h2 : Real.sqrt ε ≤ X := by
    calc Real.sqrt ε ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt hεX
      _ = X := Real.sqrt_sq hX0.le
  refine ⟨?_, by linarith⟩
  calc 2 * n * ‖gradient ũ y₁‖ ≤ 2 * n * (Cg * (Real.sqrt s + Real.sqrt ε)) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
    _ ≤ 2 * n * (Cg * (X + X)) := by gcongr
    _ = m₁ / 4 := by rw [hX]; field_simp; ring

/-- The key estimate of Corollary 3(b), from the normalization `w2p:cor:3b#normalize`: with
`H = K t`, if `S_H(x₀)` is compactly contained and `x₁ ∈ S_t(x₀)`, then
`|(∇u(x₁) - ∇u(x₀)) · (z - x₁)| ≤ H/4` for `z ∈ closure S_H(x₀)`. This is
`2n |∇ũ(y₁)| ≤ κ/4` transported back by `T` (`∇ũ(y₁)·(Tz - y₁) = c (∇u(x₁) - ∇u(x₀))·(z - x₁)`,
`|Tz - y₁| ≤ 2n`, `κ = c H`). -/
theorem cor3b_key (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (h : NearUnitSolution Ω u ε) (hε : ε ≤ cor3bε₁ CP n) {x₀ : E n}
    (hx₀ : x₀ ∈ Ω) {t : ℝ} (ht : 0 < t)
    (hcl : closure (sectionAt Ω u x₀ (cor3bK CP n * t)) ⊆ Ω) {x₁ : E n}
    (hx₁ : x₁ ∈ sectionAt Ω u x₀ t) :
    ∀ z ∈ closure (sectionAt Ω u x₀ (cor3bK CP n * t)),
      |⟪gradient u x₁ - gradient u x₀, z - x₁⟫| ≤ cor3bK CP n * t / 4 := by
  have : NeZero n := ⟨by omega⟩
  set K := cor3bK CP n with hK
  have hK4 : 4 ≤ K := four_le_cor3bK CP n
  set H := K * t with hHdef
  have hH : 0 < H := by positivity
  set q := gradient u x₀ with hq
  set a := u x₀ - ⟪q, x₀⟫ + H with ha
  have hSeq : sectionAt Ω u x₀ H = sectionOf Ω u q a := sectionAt_eq_sectionOf Ω u x₀ H
  have hx₀S : x₀ ∈ sectionOf Ω u q a := hSeq ▸ mem_sectionAt_self hx₀ hH
  have hx₁S : x₁ ∈ sectionOf Ω u q a := hSeq ▸ sectionAt_mono (by nlinarith) hx₁
  have hcl' : closure (sectionOf Ω u q a) ⊆ Ω := hSeq ▸ hcl
  obtain ⟨hSo, hSc⟩ := sectionOf_isOpen_convex h.isOpen h.convexOn q a
  have hSb : Bornology.IsBounded (sectionOf Ω u q a) := h.isBounded.subset fun x hx => hx.1
  obtain ⟨A, b, -, hB1, hBn⟩ := exists_normalization_of_isOpen hSo hSc hSb ⟨x₀, hx₀S⟩
  obtain ⟨hH', -, hlow, hm1, hm2, -⟩ := h.normalize hn ⟨x₀, hx₀S⟩ hcl' A b hB1 hBn
  have hheight : sectionHeight Ω u q a = H :=
    (nearUnit_normalized_sectionAt hn h.isOpen h.convex h.ball_subset h.subset_ball h.cont h.convexOn
      h.frontier_eq h.eps_pos h.eps_le h.ge h.le hx₀ hH hcl A b (hSeq ▸ hB1) (hSeq ▸ hBn)).1
  rw [hheight] at hlow hm1 hm2
  set c := |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (abs_pos.2 (det_continuousLinearEquiv_ne_zero A)) _
  set Ω' := (fun x => A x + b) '' sectionOf Ω u q a with hΩ'
  set ũ := normFun u A b q a c with hũ
  have hy₁ : A x₁ + b ∈ Ω' := ⟨x₁, hx₁S, rfl⟩
  have hũy₁ : ũ (A x₁ + b) < -(c * H) + c * H / K := by
    rw [hũ, normFun_apply_affine]
    have h2 := hx₁.2
    rw [ha]
    simp only [inner_sub_right] at h2
    have : c * H / K = c * t := by rw [hHdef]; field_simp
    rw [this]
    nlinarith
  obtain ⟨hg, -⟩ := cor3b_normalize hn hCP hH' hε hm1 hm2 (fun y hy => hlow y (subset_closure hy))
    hy₁ hũy₁
  intro z hz
  have hzS : z ∈ closure (sectionOf Ω u q a) := hSeq ▸ hz
  have hTz : A z + b ∈ closure Ω' := by
    rw [hΩ', ← affine_image_closure]; exact ⟨z, hzS, rfl⟩
  have hTzn : ‖A z + b‖ ≤ n := by
    have := (closure_mono hBn).trans closure_ball_subset_closedBall hTz
    simpa using this
  have hy₁n : ‖A x₁ + b‖ < n := by simpa using hBn hy₁
  have hdist : ‖A z + b - (A x₁ + b)‖ ≤ 2 * n := by
    calc ‖A z + b - (A x₁ + b)‖ ≤ ‖A z + b‖ + ‖A x₁ + b‖ := norm_sub_le _ _
      _ ≤ 2 * n := by linarith
  have hinner := inner_gradient_normFun A b q a c (h.differentiableAt hn hx₁S.1)
    (A z + b - (A x₁ + b))
  have hsymm : A.symm (A z + b - (A x₁ + b)) = z - x₁ := by
    rw [show A z + b - (A x₁ + b) = A (z - x₁) by rw [map_sub]; abel, A.symm_apply_apply]
  rw [hsymm, ← inner_sub_left] at hinner
  have hle : |c * ⟪gradient u x₁ - q, z - x₁⟫| ≤ c * H / 4 := by
    rw [← hinner]
    calc |⟪gradient ũ (A x₁ + b), A z + b - (A x₁ + b)⟫|
        ≤ ‖gradient ũ (A x₁ + b)‖ * ‖A z + b - (A x₁ + b)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖gradient ũ (A x₁ + b)‖ * (2 * n) := mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
      _ ≤ c * H / 4 := by linarith
  rw [abs_mul, abs_of_pos hc0, show c * H / 4 = c * (H / 4) by ring] at hle
  exact le_of_mul_le_mul_left hle hc0


/-- A segment from a point of an open set `S` to a point outside `S` meets `∂S`. -/
theorem exists_mem_segment_frontier {S : Set (E n)} (hSo : IsOpen S) {x₁ x : E n}
    (h1 : x₁ ∈ S) (h2 : x ∉ S) : ∃ z ∈ segment ℝ x₁ x, z ∈ frontier S := by
  by_contra hcon
  push Not at hcon
  have hsub : segment ℝ x₁ x ⊆ S ∪ (closure S)ᶜ := fun z hz => by
    by_cases hzS : z ∈ S
    · exact Or.inl hzS
    · exact Or.inr fun hzc => hcon z hz ⟨hzc, by rwa [hSo.interior_eq]⟩
  have hx : x ∈ (closure S)ᶜ := by
    rcases hsub (right_mem_segment ℝ x₁ x) with h | h
    · exact absurd h h2
    · exact h
  obtain ⟨z, -, hzS, hzc⟩ := (convex_segment x₁ x).isPreconnected S (closure S)ᶜ hSo
    isClosed_closure.isOpen_compl hsub ⟨x₁, left_mem_segment _ _ _, h1⟩
    ⟨x, right_mem_segment _ _ _, hx⟩
  exact hzc (subset_closure hzS)

/-- The tangent plane at `x₁` lies below `u`, and `u(x₁) - ℓ_{x₀}(x₁) ∈ [0, t)` for
`x₁ ∈ S_t(x₀)`. -/
theorem NearUnitSolution.section_gap (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : NearUnitSolution Ω u ε) {x₀ x₁ : E n} (hx₀ : x₀ ∈ Ω) {t : ℝ}
    (hx₁ : x₁ ∈ sectionAt Ω u x₀ t) :
    0 ≤ u x₁ - (u x₀ + ⟪gradient u x₀, x₁ - x₀⟫) ∧
      u x₁ - (u x₀ + ⟪gradient u x₀, x₁ - x₀⟫) < t := by
  have := isSupportingAt_gradient_of_convexOn h.convexOn hx₀ (h.differentiableAt hn hx₀) x₁ hx₁.1
  exact ⟨by linarith, by linarith [hx₁.2]⟩

/-- **Corollary 3(b), Step 1** (`w2p:cor3b:step1`). Let `C_P` be the constant of Lemma M,
`(Ω, u)` satisfy `(H_ε)` with `ε ≤ ε₁`, `x₀ ∈ Ω`, `t > 0`, `S_{Kt}(x₀)` compactly contained and
`x₁ ∈ S_t(x₀)`. Then `S_t(x₁) ⊆ S_{Kt}(x₀)`. Graph dependencies: `w2p:cor:3b#normalize`,
`w2p:lem:N.a`. -/
theorem cor3b_step1 (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (h : NearUnitSolution Ω u ε) (hε : ε ≤ cor3bε₁ CP n) {x₀ : E n}
    (hx₀ : x₀ ∈ Ω) {t : ℝ} (ht : 0 < t)
    (hcl : closure (sectionAt Ω u x₀ (cor3bK CP n * t)) ⊆ Ω) {x₁ : E n}
    (hx₁ : x₁ ∈ sectionAt Ω u x₀ t) :
    sectionAt Ω u x₁ t ⊆ sectionAt Ω u x₀ (cor3bK CP n * t) := by
  set K := cor3bK CP n
  have hK4 : 4 ≤ K := four_le_cor3bK CP n
  set S := sectionAt Ω u x₀ (K * t) with hS
  have key := cor3b_key hn hCP h hε hx₀ ht hcl hx₁
  obtain ⟨g0, gt⟩ := h.section_gap hn hx₀ hx₁
  set p₀ := gradient u x₀
  set p₁ := gradient u x₁
  -- `u - ℓ_{x₁} ≥ t` on `∂S`
  have hfr : ∀ z ∈ frontier S, t ≤ u z - (u x₁ + ⟪p₁, z - x₁⟫) := by
    intro z hz
    have hzcl : z ∈ closure S := frontier_subset_closure hz
    have hzΩ : z ∈ Ω := hcl hzcl
    have hzS : z ∉ S := by
      have hSo : IsOpen S := by
        rw [hS, sectionAt_eq_sectionOf]
        exact (sectionOf_isOpen_convex h.isOpen h.convexOn _ _).1
      intro hzS
      exact hz.2 (by rw [hSo.interior_eq]; exact hzS)
    have hz0 : K * t ≤ u z - (u x₀ + ⟪p₀, z - x₀⟫) := by
      by_contra hc
      exact hzS ⟨hzΩ, by push Not at hc; linarith⟩
    have hk := key z hzcl
    rw [abs_le] at hk
    have hsplit : u z - (u x₁ + ⟪p₁, z - x₁⟫) = (u z - (u x₀ + ⟪p₀, z - x₀⟫)) -
        (u x₁ - (u x₀ + ⟪p₀, x₁ - x₀⟫)) - ⟪p₁ - p₀, z - x₁⟫ := by
      simp only [inner_sub_left, inner_sub_right]; ring
    rw [hsplit]
    nlinarith
  intro x hx
  by_contra hxS
  have hx₁S : x₁ ∈ S := sectionAt_mono (by nlinarith) hx₁
  obtain ⟨z, hzseg, hzfr⟩ := exists_mem_segment_frontier (by
    rw [hS, sectionAt_eq_sectionOf]
    exact (sectionOf_isOpen_convex h.isOpen h.convexOn _ _).1) hx₁S hxS
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hzseg
  have hconv := h.convexOn.2 hx₁.1 hx.1 hα hβ hαβ
  simp only [smul_eq_mul] at hconv
  have hz := hfr _ hzfr
  have hlin : ⟪p₁, α • x₁ + β • x - x₁⟫ = β * ⟪p₁, x - x₁⟫ := by
    rw [show α • x₁ + β • x - x₁ = β • (x - x₁) by
      rw [show α = 1 - β by linarith]; module, real_inner_smul_right]
  rw [hlin] at hz
  have hxt := hx.2
  -- `u - ℓ_{x₁}` is convex, vanishes at `x₁` and is `< t` at `x`
  have : β * (u x - (u x₁ + ⟪p₁, x - x₁⟫)) < t := by
    rcases le_or_gt 0 (u x - (u x₁ + ⟪p₁, x - x₁⟫)) with h0 | h0
    · calc β * (u x - (u x₁ + ⟪p₁, x - x₁⟫)) ≤ 1 * (u x - (u x₁ + ⟪p₁, x - x₁⟫)) :=
            mul_le_mul_of_nonneg_right (by linarith) h0
        _ < t := by linarith
    · nlinarith
  have hα' : α * u x₁ = (1 - β) * u x₁ := by rw [show α = 1 - β by linarith]
  nlinarith

/-- **Corollary 3(b), Step 2** (`w2p:cor3b:step2`). In the situation of Step 1,
`S_t(x₀) ⊆ S_{Kt}(x₁)`. Graph dependencies: `w2p:cor:3b#normalize`, `w2p:lem:N.d`. -/
theorem cor3b_step2 (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (h : NearUnitSolution Ω u ε) (hε : ε ≤ cor3bε₁ CP n) {x₀ : E n}
    (hx₀ : x₀ ∈ Ω) {t : ℝ} (ht : 0 < t)
    (hcl : closure (sectionAt Ω u x₀ (cor3bK CP n * t)) ⊆ Ω) {x₁ : E n}
    (hx₁ : x₁ ∈ sectionAt Ω u x₀ t) :
    sectionAt Ω u x₀ t ⊆ sectionAt Ω u x₁ (cor3bK CP n * t) := by
  set K := cor3bK CP n
  have hK4 : 4 ≤ K := four_le_cor3bK CP n
  have key := cor3b_key hn hCP h hε hx₀ ht hcl hx₁
  obtain ⟨g0, -⟩ := h.section_gap hn hx₀ hx₁
  intro x hx
  have hxcl : x ∈ closure (sectionAt Ω u x₀ (K * t)) :=
    subset_closure (sectionAt_mono (by nlinarith) hx)
  have hk := key x hxcl
  rw [abs_le] at hk
  obtain ⟨-, gx⟩ := h.section_gap hn hx₀ hx
  refine ⟨hx.1, ?_⟩
  have hsplit : u x - (u x₁ + ⟪gradient u x₁, x - x₁⟫) =
      (u x - (u x₀ + ⟪gradient u x₀, x - x₀⟫)) -
      (u x₁ - (u x₀ + ⟪gradient u x₀, x₁ - x₀⟫)) -
        ⟪gradient u x₁ - gradient u x₀, x - x₁⟫ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  have : u x - (u x₁ + ⟪gradient u x₁, x - x₁⟫) < K * t := by
    rw [hsplit]; nlinarith
  linarith

/-- **Corollary 3(b), Step 3** (`w2p:cor3b:step3`, the engulfing consequence). If
`x, x' ∈ Ω`, `0 < t ≤ 2t'`, `S_t(x) ∩ S_{t'}(x') ≠ ∅`, and `S_{2Kt'}(x)`, `S_{2K²t'}(x')` are
compactly contained, then `x ∈ S_{2K²t'}(x')`. Graph dependencies: `w2p:cor3b:step1`,
`w2p:cor3b:step2`. -/
theorem cor3b_step3 (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (h : NearUnitSolution Ω u ε) (hε : ε ≤ cor3bε₁ CP n) {x x' : E n}
    (hx : x ∈ Ω) (hx' : x' ∈ Ω) {t t' : ℝ} (ht : 0 < t) (htt : t ≤ 2 * t')
    (hne : (sectionAt Ω u x t ∩ sectionAt Ω u x' t').Nonempty)
    (hcl : closure (sectionAt Ω u x (2 * cor3bK CP n * t')) ⊆ Ω)
    (hcl' : closure (sectionAt Ω u x' (2 * cor3bK CP n ^ 2 * t')) ⊆ Ω) :
    x ∈ sectionAt Ω u x' (2 * cor3bK CP n ^ 2 * t') := by
  set K := cor3bK CP n
  have hK4 : 4 ≤ K := four_le_cor3bK CP n
  obtain ⟨z, hzx, hzx'⟩ := hne
  have ht' : 0 < t' := by linarith
  have hz2 : z ∈ sectionAt Ω u x (2 * t') := sectionAt_mono htt hzx
  have hcl1 : closure (sectionAt Ω u x (K * (2 * t'))) ⊆ Ω := by
    rw [show K * (2 * t') = 2 * K * t' by ring]; exact hcl
  have h1 := cor3b_step2 hn hCP h hε hx (by linarith) hcl1 hz2
    (mem_sectionAt_self hx (by linarith))
  have hz3 : z ∈ sectionAt Ω u x' (2 * K * t') := sectionAt_mono (by nlinarith) hzx'
  have hcl2 : closure (sectionAt Ω u x' (K * (2 * K * t'))) ⊆ Ω := by
    rw [show K * (2 * K * t') = 2 * K ^ 2 * t' by ring]; exact hcl'
  have h2 := cor3b_step1 hn hCP h hε hx' (by positivity) hcl2 hz3
  rw [show K * (2 * K * t') = 2 * K ^ 2 * t' by ring] at h2
  exact h2 (by rw [show 2 * K * t' = K * (2 * t') by ring]; exact h1)

/-- Corollary 3(b) for a constant `C_P` satisfying the conclusion of Lemma M (with `K` and `ε₁`
defined from it): Steps 1–3. -/
theorem sections_engulf_of_isModelFamily (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n)
    {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (h : NearUnitSolution Ω u ε) (hε : ε ≤ cor3bε₁ CP n) :
    (∀ x₀ ∈ Ω, ∀ t : ℝ, 0 < t → closure (sectionAt Ω u x₀ (cor3bK CP n * t)) ⊆ Ω →
      ∀ x₁ ∈ sectionAt Ω u x₀ t,
        sectionAt Ω u x₁ t ⊆ sectionAt Ω u x₀ (cor3bK CP n * t) ∧
          sectionAt Ω u x₀ t ⊆ sectionAt Ω u x₁ (cor3bK CP n * t)) ∧
    ∀ x ∈ Ω, ∀ x' ∈ Ω, ∀ t t' : ℝ, 0 < t → t ≤ 2 * t' →
      (sectionAt Ω u x t ∩ sectionAt Ω u x' t').Nonempty →
      closure (sectionAt Ω u x (2 * cor3bK CP n * t')) ⊆ Ω →
      closure (sectionAt Ω u x' (2 * cor3bK CP n ^ 2 * t')) ⊆ Ω →
      x ∈ sectionAt Ω u x' (2 * cor3bK CP n ^ 2 * t') :=
  ⟨fun _ hx₀ _ ht hcl _ hx₁ => ⟨cor3b_step1 hn hCP h hε hx₀ ht hcl hx₁,
      cor3b_step2 hn hCP h hε hx₀ ht hcl hx₁⟩,
    fun _ hx _ hx' _ _ ht htt hne hcl hcl' => cor3b_step3 hn hCP h hε hx hx' ht htt hne hcl hcl'⟩

end MongeAmpere

end
