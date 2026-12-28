/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.StrictConvexity.CapConstruction
public import MongeAmpere.Viscosity.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Theorem 1 from the Lemma K estimate

Steps 3 and 4 of the proof of Theorem 1 (`thm:1`), conditionally on the estimate of Lemma K
(`lem:K`), which enters as the hypothesis `MongeAmpere.AffineRatioEstimate` for an arbitrary
exponent `β > 0` and constant `C > 0`.

## Main definitions

* `MongeAmpere.AffineRatioEstimate n lam₁ lam₂ β C`: the conclusion of Lemma K with exponent `β` and
  constant `C`, for all admissible data.

## Main results

* `MongeAmpere.exists_add_mul_rpow_lt`: the real-analysis step behind `thm1:step4#limits`.
* `MongeAmpere.exists_capHeight_max_le_mul_rpow`: for one cap `K_ε`, the inequality
  `y₀ ≤ b * (C * ((b - y₀) / b) ^ β)` with `b = max_{K_ε} y` (`thm1:step3`,
  `thm1:step4#apply-K`).
* `MongeAmpere.extremePoints_zeroSet_eq_empty_of_affineRatioEstimate`: Theorem 1, given
  `AffineRatioEstimate`.
-/

public section

namespace MongeAmpere

open Topology Set Filter
open scoped InnerProductSpace RealInnerProductSpace

/-- The estimate of Lemma K (`lem:K`) with exponent `β` and constant `C`: for a compact convex
body `G`, a continuous convex `w` vanishing on `∂G` with `lam₁ ≤ det D²w ≤ lam₂` in the interior
in the viscosity sense, and a nonconstant affine function `ℓ = ⟪g, ·⟫ + c₀` with `a = min_G ℓ`
and `b = max_G ℓ`, the minimum `m < 0` of `w` on `G` satisfies
`m * (C * ((b - ℓ X) / (b - a)) ^ β) ≤ w X` for every `X ∈ G`. -/
@[expose] def AffineRatioEstimate (n : ℕ) (lam₁ lam₂ β C : ℝ) : Prop :=
  ∀ (G : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (c₀ a b : ℝ) (X : EuclideanSpace ℝ (Fin n)),
    IsCompact G → Convex ℝ G → (interior G).Nonempty → ContinuousOn w G → ConvexOn ℝ G w →
    (∀ x ∈ frontier G, w x = 0) → DetHessianGE (interior G) w lam₁ →
    DetHessianLE (interior G) w lam₂ →
    g ≠ 0 → (∀ x ∈ G, a ≤ ⟪g, x⟫_ℝ + c₀) → (∀ x ∈ G, ⟪g, x⟫_ℝ + c₀ ≤ b) →
    (∃ x ∈ G, ⟪g, x⟫_ℝ + c₀ = a) → (∃ x ∈ G, ⟪g, x⟫_ℝ + c₀ = b) → X ∈ G →
    ∃ m : ℝ, m < 0 ∧ (∀ x ∈ G, m ≤ w x) ∧ (∃ x ∈ G, w x = m) ∧
      m * (C * ((b - (⟪g, X⟫_ℝ + c₀)) / (b - a)) ^ β) ≤ w X

/-- The real-analysis step of `thm1:step4#limits`: the right side of the Lemma K inequality
tends to `0` while the left side stays at `y₀ > 0`. -/
theorem exists_add_mul_rpow_lt {y₀ C β : ℝ} (hy₀ : 0 < y₀) (hβ : 0 < β) :
    ∃ δ : ℝ, 0 < δ ∧ (y₀ + δ) * (C * (δ / y₀) ^ β) < y₀ := by
  have hcont : ContinuousAt (fun δ : ℝ => (y₀ + δ) * (C * (δ / y₀) ^ β)) 0 := by
    have h1 : ContinuousAt (fun δ : ℝ => (δ / y₀) ^ β) 0 :=
      ContinuousAt.comp (g := fun t : ℝ => t ^ β)
        (Real.continuousAt_rpow_const _ _ (Or.inr hβ.le)) (by fun_prop)
    exact (continuousAt_const.add continuousAt_id).mul (continuousAt_const.mul h1)
  have h0 : (fun δ : ℝ => (y₀ + δ) * (C * (δ / y₀) ^ β)) 0 < y₀ := by
    simp [Real.zero_rpow hβ.ne', hy₀]
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (y₀ + δ) * (C * (δ / y₀) ^ β) < y₀ :=
    (hcont.eventually (gt_mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ'⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ', hδ⟩

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
  {lam₁ lam₂ β C : ℝ}

/-- Steps 3 and 4 of the proof of Theorem 1 for a single cap `G = K_ε` (`thm1:step3`,
`thm1:step4#apply-K`): Lemma K applied to `u_ε = u - ε y` on `K_ε`, with `ℓ = y`, `a = 0`,
`b = max_{K_ε} y` and `X = X₀`, gives `y₀ ≤ b * (C * ((b - y₀) / b) ^ β)`. -/
theorem exists_capHeight_max_le_mul_rpow (hC : 0 < C) (hK : AffineRatioEstimate n lam₁ lam₂ β C)
    (hΩ_open : IsOpen Ω) (hu_conv : ConvexOn ℝ Ω u) (hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x)
    (hu_ge : DetHessianGE Ω u lam₁) (hu_le : DetHessianLE Ω u lam₂)
    {ν e X₀ : EuclideanSpace ℝ (Fin n)} {s y₀ ε : ℝ} (hν : ν ≠ 0) (hε : 0 < ε) (hy₀ : 0 < y₀)
    (hX₀Ω : X₀ ∈ Ω) (huX₀ : u X₀ = 0) (hyX₀ : capHeight ν e s X₀ = y₀)
    (hG_cpt : IsCompact (capSet Ω u ν e s ε)) (hG_conv : Convex ℝ (capSet Ω u ν e s ε))
    (hG_int : (interior (capSet Ω u ν e s ε)).Nonempty)
    (hG_zero : ∃ x ∈ capSet Ω u ν e s ε, capHeight ν e s x = 0)
    (hG_fr : ∀ x ∈ frontier (capSet Ω u ν e s ε), u x = ε * capHeight ν e s x) :
    ∃ b : ℝ, y₀ ≤ b ∧ (∃ x ∈ capSet Ω u ν e s ε, capHeight ν e s x = b) ∧
      y₀ ≤ b * (C * ((b - y₀) / b) ^ β) := by
  set G := capSet Ω u ν e s ε with hG
  set c₀ : ℝ := s - ⟪ν, e⟫_ℝ with hc₀
  have hy : ∀ x, ⟪ν, x⟫_ℝ + c₀ = capHeight ν e s x := fun x => by
    rw [capHeight_apply, inner_sub_right, hc₀]; ring
  have hGΩ : G ⊆ Ω := fun x hx => (mem_capSet.1 hx).1
  have hX₀G : X₀ ∈ G :=
    mem_capSet.2 ⟨hX₀Ω, by rw [huX₀, hyX₀]; positivity, by rw [hyX₀]; exact hy₀.le⟩
  -- the maximum `b` of `y` on `G`
  obtain ⟨xb, hxbG, hxb⟩ :=
    hG_cpt.exists_isMaxOn ⟨X₀, hX₀G⟩ (continuous_capHeight ν e s).continuousOn
  set b := capHeight ν e s xb with hb
  have hyb : ∀ x ∈ G, capHeight ν e s x ≤ b := fun x hx => hxb hx
  have hy₀b : y₀ ≤ b := hyX₀ ▸ hyb X₀ hX₀G
  have hbpos : 0 < b := hy₀.trans_le hy₀b
  -- the function `u_ε`
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x => u x - (⟪ε • ν, x⟫_ℝ + ε * c₀) with hw
  have hwx : ∀ x, w x = u x - ε * capHeight ν e s x := fun x => by
    rw [hw, ← hy]; simp only [real_inner_smul_left]; ring
  have hw_cont : ContinuousOn w G := by
    have hu_cont : ContinuousOn u G := (hu_conv.continuousOn hΩ_open).mono hGΩ
    exact hu_cont.sub (by fun_prop)
  have hw_conv : ConvexOn ℝ G w := by
    refine ⟨hG_conv, fun x hx z hz p q hp hq hpq => ?_⟩
    have h1 := hu_conv.2 (hGΩ hx) (hGΩ hz) hp hq hpq
    have h2 : (p + q) * (ε * c₀) = ε * c₀ := by rw [hpq, one_mul]
    simp only [hw, inner_add_right, inner_smul_right, smul_eq_mul] at h1 ⊢
    linarith
  have hw_fr : ∀ x ∈ frontier G, w x = 0 := fun x hx => by rw [hwx, hG_fr x hx, sub_self]
  have hw_ge : DetHessianGE (interior G) w lam₁ :=
    (hu_ge.mono isOpen_interior (interior_subset.trans hGΩ)).sub_affine (ε • ν) (ε * c₀)
  have hw_le : DetHessianLE (interior G) w lam₂ :=
    (hu_le.mono isOpen_interior (interior_subset.trans hGΩ)).sub_affine (ε • ν) (ε * c₀)
  obtain ⟨x0, hx0G, hx0⟩ := hG_zero
  obtain ⟨m, -, -, ⟨xm, hxmG, hxm⟩, hmX⟩ := hK G w ν c₀ 0 b X₀ hG_cpt hG_conv hG_int hw_cont
    hw_conv hw_fr hw_ge hw_le hν (fun x hx => by rw [hy]; exact (mem_capSet.1 hx).2.2)
    (fun x hx => by rw [hy]; exact hyb x hx) ⟨x0, hx0G, by rw [hy, hx0]⟩
    ⟨xb, hxbG, by rw [hy]⟩ hX₀G
  rw [hy, hyX₀, sub_zero, hwx, huX₀, hyX₀, zero_sub] at hmX
  refine ⟨b, hy₀b, ⟨xb, hxbG, rfl⟩, ?_⟩
  -- `m ≥ -ε b`
  have hm : -(ε * b) ≤ m := by
    rw [← hxm, hwx]
    have h1 := hu_nonneg xm (hGΩ hxmG)
    have h2 := mul_le_mul_of_nonneg_left (hyb xm hxmG) hε.le
    linarith
  have ht : 0 ≤ C * ((b - y₀) / b) ^ β :=
    mul_nonneg hC.le (Real.rpow_nonneg (div_nonneg (sub_nonneg.2 hy₀b) hbpos.le) _)
  have h3 := mul_le_mul_of_nonneg_right hm ht
  have h4 : ε * y₀ ≤ ε * (b * (C * ((b - y₀) / b) ^ β)) := by linarith
  exact le_of_mul_le_mul_left h4 hε

/-- Theorem 1 (`thm:1`) from the estimate of Lemma K (`lem:K`), for an arbitrary exponent
`β > 0` and constant `C > 0`: if the zero set of a nonnegative convex viscosity solution of
`lam₁ ≤ det D²u ≤ lam₂` in a convex domain is not a single point, it has no extreme points. -/
theorem extremePoints_zeroSet_eq_empty_of_affineRatioEstimate {n : ℕ} [NeZero n]
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam₁ lam₂ β C : ℝ} (hβ : 0 < β) (hC : 0 < C) (hK : AffineRatioEstimate n lam₁ lam₂ β C)
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_conv : Convex ℝ Ω)
    (hu_conv : ConvexOn ℝ Ω u) (hu_nonneg : ∀ x ∈ Ω, 0 ≤ u x)
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hu_ge : DetHessianGE Ω u lam₁) (hu_le : DetHessianLE Ω u lam₂)
    (hZ : ∀ x, {x ∈ Ω | u x = 0} ≠ {x}) :
    {x ∈ Ω | u x = 0}.extremePoints ℝ = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun xbar hxbar => ?_
  obtain ⟨ν, e, X₀, s, y₀, ε₀, hν, -, hy₀, hε₀, hX₀Ω, huX₀, hyX₀, -, hcap, hlim⟩ :=
    exists_cap_data hΩ_open hΩ_conv hu_conv hu_nonneg hxbar hZ
  have hν0 : ν ≠ 0 := fun h => by simp [h] at hν
  obtain ⟨δ, hδ, hδlt⟩ := exists_add_mul_rpow_lt (C := C) hy₀ hβ
  obtain ⟨ε₁, hε₁, hbound⟩ := hlim δ hδ
  have hε : ε₁ / 2 ∈ Ioo (0 : ℝ) ε₁ := ⟨half_pos hε₁.1, half_lt_self hε₁.1⟩
  obtain ⟨hG_cpt, hG_conv, hG_int, hG_zero, hG_fr⟩ :=
    hcap (ε₁ / 2) ⟨hε.1, hε.2.trans_le hε₁.2⟩
  obtain ⟨b, hy₀b, ⟨xb, hxbG, hxb⟩, hineq⟩ := exists_capHeight_max_le_mul_rpow hC hK hΩ_open
    hu_conv hu_nonneg hu_ge hu_le hν0 hε.1 hy₀ hX₀Ω huX₀ hyX₀ hG_cpt hG_conv hG_int hG_zero hG_fr
  have hbδ : b ≤ y₀ + δ := hxb ▸ hbound _ hε xb hxbG
  have hbpos : 0 < b := hy₀.trans_le hy₀b
  have ht0 : 0 ≤ (b - y₀) / b := div_nonneg (sub_nonneg.2 hy₀b) hbpos.le
  have ht : (b - y₀) / b ≤ δ / y₀ :=
    div_le_div₀ hδ.le (by linarith) hy₀ hy₀b
  have hpow : ((b - y₀) / b) ^ β ≤ (δ / y₀) ^ β := Real.rpow_le_rpow ht0 ht hβ.le
  have h1 : b * (C * ((b - y₀) / b) ^ β) ≤ (y₀ + δ) * (C * (δ / y₀) ^ β) :=
    mul_le_mul hbδ (mul_le_mul_of_nonneg_left hpow hC.le)
      (mul_nonneg hC.le (Real.rpow_nonneg ht0 _)) (by linarith)
  linarith

end MongeAmpere

end
