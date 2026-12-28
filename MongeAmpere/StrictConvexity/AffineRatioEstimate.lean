/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.StrictConvexity.Barrier
public import MongeAmpere.Viscosity.StrictComparison
public import MongeAmpere.Convex.ConvexGeometry
public import MongeAmpere.Convex.AffineNormalization
public import MongeAmpere.Viscosity.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Lemma K: the normalization argument

Lemma K (`lem:K`): for a compact convex body `G` and a convex `w` vanishing on `∂G` with
`lam₁ ≤ det D²w ≤ lam₂` in the interior, and a nonconstant affine function `ℓ` with `a = min_G ℓ`,
`b = max_G ℓ`, `w X / min_G w ≤ C * ((b - ℓ X) / (b - a)) ^ β`.

The body is normalized by F. John's theorem (`F:john`, `exists_affine_normalization` with
`normRadius n = n`), so the constant is the source's
`C_K = 2 C_β n ^ (2 - β) (2 n) ^ β lam₂ ^ (1 / n) / lam₁ ^ (1 / n)`, `β = betaN n`,
`C_β = barrierConst n β`.

Main results:

* `affineRatioConst`: the constant `C_K` of the source;
* `div_min_le_affineRatioConst_mul_rpow`: Lemma K with the constant `affineRatioConst n lam₁ lam₂`;
* `exists_affineRatioEstimate`: Lemma K, with an existentially quantified constant;

* `lemmaK_lt`, `lemmaK_ratio_nonneg`, `lemmaK_ratio_le_one`: `a < b` and `0 ≤ t ≤ 1`;
* `lemmaK_normalized`: the estimate for a normalized body, with the barrier estimate as a
  hypothesis (`lem:K#nonpositive`, `lem:K#min-bound`, `lem:K#distance`, `lem:K#conclusion`);
* `lemmaK_of_barrier`: the transfer through the affine normalization (`lem:K#normalization`),
  with the barrier estimate for normalized bodies as a hypothesis.
-/

public section

namespace MongeAmpere

open Set Metric
open scoped InnerProductSpace

variable {n : ℕ}

/-! ### The affine function `ℓ` on the body -/

/-- In Lemma K (`lem:K`), a nonconstant affine function `ℓ x = ⟪g, x⟫ + c₀` on a set with
nonempty interior has `min ℓ < max ℓ`. -/
theorem lemmaK_lt {G : Set (EuclideanSpace ℝ (Fin n))} (hGi : (interior G).Nonempty)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) {c₀ a b : ℝ}
    (ha : ∀ x ∈ G, a ≤ ⟪g, x⟫_ℝ + c₀) (hb : ∀ x ∈ G, ⟪g, x⟫_ℝ + c₀ ≤ b) : a < b := by
  obtain ⟨x, hx⟩ := hGi
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hgpos : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hy : x + (ε / (2 * ‖g‖)) • g ∈ G := by
    apply hball
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
    have : ε / (2 * ‖g‖) * ‖g‖ = ε / 2 := by field_simp
    rw [this]
    linarith
  have h1 := ha x (hball (mem_ball_self hε))
  have h2 := hb _ hy
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq] at h2
  have h3 : 0 < ε / (2 * ‖g‖) * ‖g‖ ^ 2 := by positivity
  linarith

/-- In Lemma K (`lem:K`), the ratio `t = (b - ℓ X) / (b - a)` is nonnegative. -/
theorem lemmaK_ratio_nonneg {G : Set (EuclideanSpace ℝ (Fin n))} (hGi : (interior G).Nonempty)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) {c₀ a b : ℝ}
    (ha : ∀ x ∈ G, a ≤ ⟪g, x⟫_ℝ + c₀) (hb : ∀ x ∈ G, ⟪g, x⟫_ℝ + c₀ ≤ b)
    {X : EuclideanSpace ℝ (Fin n)} (hX : X ∈ G) :
    0 ≤ (b - (⟪g, X⟫_ℝ + c₀)) / (b - a) :=
  div_nonneg (sub_nonneg.2 (hb X hX)) (sub_nonneg.2 (lemmaK_lt hGi hg ha hb).le)

/-- In Lemma K (`lem:K`), the ratio `t = (b - ℓ X) / (b - a)` is at most `1`. -/
theorem lemmaK_ratio_le_one {G : Set (EuclideanSpace ℝ (Fin n))} (hGi : (interior G).Nonempty)
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ≠ 0) {c₀ a b : ℝ}
    (ha : ∀ x ∈ G, a ≤ ⟪g, x⟫_ℝ + c₀) (hb : ∀ x ∈ G, ⟪g, x⟫_ℝ + c₀ ≤ b)
    {X : EuclideanSpace ℝ (Fin n)} (hX : X ∈ G) :
    (b - (⟪g, X⟫_ℝ + c₀)) / (b - a) ≤ 1 := by
  rw [div_le_one (sub_pos.2 (lemmaK_lt hGi hg ha hb))]
  linarith [ha X hX]

/-! ### The normalized body -/

/-- **Lemma K for a normalized body** (`lem:K#nonpositive`, `lem:K#min-bound`, `lem:K#distance`,
`lem:K#conclusion`). Let `B₁ ⊆ K ⊆ closedBall 0 ρ` be compact convex, `w` continuous and convex
on `K`, zero on `∂K`, with `det D²w ≥ lam` in the interior, and suppose the barrier estimate
`w Y ≥ -B * dist(Y, ∂K) ^ β` holds in the interior. Then `w` attains a negative minimum on
`K`, and `w Y ≥ (min_K w) * (2 * B * (2 * ρ) ^ β / lam ^ (1 / n)) * t ^ β` with
`t = (b - ℓ Y) / (b - a)`. -/
theorem lemmaK_normalized [NeZero n] {K : Set (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n)} {c₀ a b lam ρ B β : ℝ}
    (hlam : 0 < lam) (hρ : 0 < ρ) (hB : 0 ≤ B) (hβ : 0 ≤ β)
    (hK : IsCompact K) (hKc : Convex ℝ K)
    (hball : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ K) (hKρ : K ⊆ closedBall 0 ρ)
    (hw : ContinuousOn w K) (hwc : ConvexOn ℝ K w) (hfr : ∀ x ∈ frontier K, w x = 0)
    (hGE : DetHessianGE (interior K) w lam)
    (hbar : ∀ Y ∈ interior K, -B * infDist Y (frontier K) ^ β ≤ w Y)
    (hg : g ≠ 0) (ha : ∀ x ∈ K, a ≤ ⟪g, x⟫_ℝ + c₀) (hb : ∀ x ∈ K, ⟪g, x⟫_ℝ + c₀ ≤ b)
    (hae : ∃ x ∈ K, ⟪g, x⟫_ℝ + c₀ = a) (hbe : ∃ x ∈ K, ⟪g, x⟫_ℝ + c₀ = b) :
    ∃ Y₀ ∈ K, w Y₀ < 0 ∧ (∀ Y ∈ K, w Y₀ ≤ w Y) ∧
      ∀ Y ∈ K, w Y₀ * (2 * B * (2 * ρ) ^ β / lam ^ (1 / (n : ℝ)) *
        ((b - (⟪g, Y⟫_ℝ + c₀)) / (b - a)) ^ β) ≤ w Y := by
  have hballi : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ interior K :=
    interior_maximal hball isOpen_ball
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ K := hball (mem_ball_self one_pos)
  have hKi : (interior K).Nonempty := ⟨0, hballi (mem_ball_self one_pos)⟩
  -- nonpositivity
  have hle : ∀ x ∈ K, w x ≤ 0 :=
    convexOn_nonpos_of_frontier_nonpos hK hwc fun x hx => (hfr x hx).le
  -- the minimum
  obtain ⟨Y₀, hY₀, hmin⟩ := hK.exists_isMinOn ⟨0, h0⟩ hw
  have hmin' : ∀ Y ∈ K, w Y₀ ≤ w Y := fun Y hY => hmin hY
  set L : ℝ := lam ^ (1 / (n : ℝ)) with hL
  have hLpos : 0 < L := Real.rpow_pos_of_pos hlam _
  have hm : w Y₀ ≤ -L / 2 :=
    (hmin' 0 h0).trans (le_neg_rpow_div_two_of_detHessianGE_interior hlam hK hballi hw hle hGE)
  have hmneg : w Y₀ < 0 := by linarith
  -- the slab
  have hab : a < b := lemmaK_lt hKi hg ha hb
  have hgpos : 0 < ‖g‖ := norm_pos_iff.2 hg
  have hwidth : b - a ≤ 2 * ρ * ‖g‖ := by
    obtain ⟨xa, hxa, hxa'⟩ := hae
    obtain ⟨xb, hxb, hxb'⟩ := hbe
    have := inner_sub_inner_le_of_subset_closedBall hKρ hxb hxa g
    linarith
  refine ⟨Y₀, hY₀, hmneg, hmin', fun Y hY => ?_⟩
  set t : ℝ := (b - (⟪g, Y⟫_ℝ + c₀)) / (b - a) with ht
  have ht0 : 0 ≤ t := lemmaK_ratio_nonneg hKi hg ha hb hY
  have htβ : 0 ≤ t ^ β := Real.rpow_nonneg ht0 β
  have hρβ : 0 ≤ (2 * ρ) ^ β := Real.rpow_nonneg (by positivity) β
  by_cases hYi : Y ∈ interior K
  · -- distance to the frontier
    have hd : infDist Y (frontier K) ≤ 2 * ρ * t := by
      have h1 := infDist_frontier_le_of_inner_le hK hKc hYi hg (β := b - c₀)
        (fun z hz => by linarith [hb z hz])
      refine h1.trans ?_
      rw [ht, ← mul_div_assoc, div_le_div_iff₀ hgpos (sub_pos.2 hab)]
      have h2 : 0 ≤ b - (⟪g, Y⟫_ℝ + c₀) := sub_nonneg.2 (hb Y hY)
      nlinarith
    have hdβ : infDist Y (frontier K) ^ β ≤ (2 * ρ) ^ β * t ^ β := by
      rw [← Real.mul_rpow (by positivity) ht0]
      exact Real.rpow_le_rpow infDist_nonneg hd hβ
    have hP : 0 ≤ B * ((2 * ρ) ^ β * t ^ β) := by positivity
    have hwY : -(B * ((2 * ρ) ^ β * t ^ β)) ≤ w Y := by
      have := hbar Y hYi
      nlinarith [mul_le_mul_of_nonneg_left hdβ hB]
    have hC : 2 * B * (2 * ρ) ^ β / L * t ^ β = 2 * (B * ((2 * ρ) ^ β * t ^ β)) / L := by ring
    rw [hC]
    have h3 : w Y₀ * (2 * (B * ((2 * ρ) ^ β * t ^ β)) / L) ≤
        -L / 2 * (2 * (B * ((2 * ρ) ^ β * t ^ β)) / L) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    have h4 : -L / 2 * (2 * (B * ((2 * ρ) ^ β * t ^ β)) / L) = -(B * ((2 * ρ) ^ β * t ^ β)) := by
      field_simp
    linarith
  · have hYfr : Y ∈ frontier K := by
      rw [hK.isClosed.frontier_eq]
      exact ⟨hY, hYi⟩
    rw [hfr Y hYfr]
    exact mul_nonpos_of_nonpos_of_nonneg hmneg.le (by positivity)

/-! ### Transfer through the affine normalization -/

/-- **Lemma K from the barrier estimate** (`lem:K`, `lem:K#normalization`). Suppose that for
every compact convex `B₁ ⊆ K ⊆ closedBall 0 (normRadius n)` and every `v` continuous and convex
on `K`, zero on `∂K`, with `det D²v ≤ lam₂` in the interior, the barrier estimate
`v Y ≥ -B * dist(Y, ∂K) ^ β` holds in the interior (this is Lemma 1B, `lem:1B`). Then Lemma K
holds with the constant `2 * B * (2 * normRadius n) ^ β / lam₁ ^ (1 / n)`. -/
theorem lemmaK_of_barrier [NeZero n] {lam₁ lam₂ B β : ℝ} (h₁ : 0 < lam₁) (hB : 0 ≤ B)
    (hβ : 0 ≤ β)
    (hbar : ∀ (K : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ),
      IsCompact K → Convex ℝ K → ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ K →
      K ⊆ closedBall 0 (normRadius n) → ContinuousOn v K → ConvexOn ℝ K v →
      (∀ x ∈ frontier K, v x = 0) → DetHessianLE (interior K) v lam₂ →
      ∀ Y ∈ interior K, -B * infDist Y (frontier K) ^ β ≤ v Y)
    (G : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (c₀ a b : ℝ) (X : EuclideanSpace ℝ (Fin n))
    (hG : IsCompact G) (hGc : Convex ℝ G) (hGi : (interior G).Nonempty)
    (hw : ContinuousOn w G) (hwc : ConvexOn ℝ G w) (hfr : ∀ x ∈ frontier G, w x = 0)
    (hGE : DetHessianGE (interior G) w lam₁) (hLE : DetHessianLE (interior G) w lam₂)
    (hg : g ≠ 0) (ha : ∀ x ∈ G, a ≤ ⟪g, x⟫_ℝ + c₀) (hb : ∀ x ∈ G, ⟪g, x⟫_ℝ + c₀ ≤ b)
    (hae : ∃ x ∈ G, ⟪g, x⟫_ℝ + c₀ = a) (hbe : ∃ x ∈ G, ⟪g, x⟫_ℝ + c₀ = b) (hX : X ∈ G) :
    ∃ m : ℝ, m < 0 ∧ (∀ x ∈ G, m ≤ w x) ∧ (∃ x ∈ G, w x = m) ∧
      m * (2 * B * (2 * normRadius n) ^ β / lam₁ ^ (1 / (n : ℝ)) *
        ((b - (⟪g, X⟫_ℝ + c₀)) / (b - a)) ^ β) ≤ w X := by
  have hn : n ≠ 0 := NeZero.ne n
  obtain ⟨A, b₀, hin, hout⟩ := exists_affine_normalization hG hGc hGi
  set c : ℝ := |(A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).det| ^ (2 / n : ℝ)
    with hc
  have hcpos : 0 < c :=
    Real.rpow_pos_of_pos (abs_pos.2 (A.toLinearEquiv.isUnit_det'.ne_zero)) _
  set K : Set (EuclideanSpace ℝ (Fin n)) := (fun x => A x + b₀) '' G with hKdef
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun Y => c * w (A.symm (Y - b₀)) with hv
  have hsimp : (fun Y : EuclideanSpace ℝ (Fin n) =>
      c * w (A.symm (Y - b₀)) + (⟪(0 : EuclideanSpace ℝ (Fin n)), Y⟫_ℝ + 0)) = v := by
    funext Y
    simp [hv]
  have hvT : ∀ x, v (A x + b₀) = c * w x := fun x => by simp [hv]
  have hK : IsCompact K := isCompact_affine_image A b₀ hG
  have hKc : Convex ℝ K := convex_image_equiv_add_const A b₀ hGc
  have hint : interior K = (fun x => A x + b₀) '' interior G := (affine_image_interior A b₀ G).symm
  have hfrK : frontier K = (fun x => A x + b₀) '' frontier G := (affine_image_frontier A b₀ G).symm
  have hvcont : ContinuousOn v K := by
    have h1 : ContinuousOn (fun Y : EuclideanSpace ℝ (Fin n) => A.symm (Y - b₀)) K :=
      Continuous.continuousOn (by fun_prop)
    have h2 : MapsTo (fun Y : EuclideanSpace ℝ (Fin n) => A.symm (Y - b₀)) K G := by
      rintro _ ⟨x, hx, rfl⟩
      simpa using hx
    exact continuousOn_const.mul (hw.comp h1 h2)
  have hvconv : ConvexOn ℝ K v := by
    have := convexOn_affine_image hwc A b₀ 0 0 hcpos
    rwa [hsimp] at this
  have hvfr : ∀ Y ∈ frontier K, v Y = 0 := by
    rw [hfrK]
    rintro _ ⟨x, hx, rfl⟩
    rw [hvT, hfr x hx, mul_zero]
  have hvGE : DetHessianGE (interior K) v lam₁ := by
    have := hGE.affine_image_normalized hn A b₀ 0 0
    rwa [hsimp, ← hint] at this
  have hvLE : DetHessianLE (interior K) v lam₂ := by
    have := hLE.affine_image_normalized hn A b₀ 0 0
    rwa [hsimp, ← hint] at this
  -- the affine function in the new coordinates
  set g' : EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearMap.adjoint
      (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) g with hg'
  set c' : ℝ := c₀ - ⟪g', b₀⟫_ℝ with hc'
  have hη : ∀ x, ⟪g', A x + b₀⟫_ℝ + c' = ⟪g, x⟫_ℝ + c₀ := fun x => by
    rw [hc', inner_add_right, hg', ContinuousLinearMap.adjoint_inner_left]
    simp
  have hg'0 : g' ≠ 0 := by
    intro h0
    have h := hη g
    have h' := hη 0
    simp only [h0, inner_zero_left, map_zero, zero_add, inner_zero_right] at h h'
    have h2 : ⟪g, g⟫_ℝ = 0 := by linarith
    exact hg (inner_self_eq_zero.1 h2)
  have ha' : ∀ Y ∈ K, a ≤ ⟪g', Y⟫_ℝ + c' := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hη]
    exact ha x hx
  have hb' : ∀ Y ∈ K, ⟪g', Y⟫_ℝ + c' ≤ b := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hη]
    exact hb x hx
  have hae' : ∃ Y ∈ K, ⟪g', Y⟫_ℝ + c' = a := by
    obtain ⟨x, hx, hxa⟩ := hae
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [hη, hxa]⟩
  have hbe' : ∃ Y ∈ K, ⟪g', Y⟫_ℝ + c' = b := by
    obtain ⟨x, hx, hxb⟩ := hbe
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [hη, hxb]⟩
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hneg, hmin, hest⟩ :=
    lemmaK_normalized h₁ (normRadius_pos n) hB hβ hK hKc hin hout hvcont hvconv hvfr hvGE
      (hbar K v hK hKc hin hout hvcont hvconv hvfr hvLE) hg'0 ha' hb' hae' hbe'
  rw [hvT] at hneg
  refine ⟨w x₀, by nlinarith, fun x hx => ?_, ⟨x₀, hx₀, rfl⟩, ?_⟩
  · have := hmin _ ⟨x, hx, rfl⟩
    rw [hvT, hvT] at this
    exact le_of_mul_le_mul_left this hcpos
  · have := hest _ ⟨X, hX, rfl⟩
    rw [hvT, hvT, hη, mul_assoc] at this
    exact le_of_mul_le_mul_left this hcpos

/-! ### Lemma K -/

/-- The constant `C_K = 2 C_β n ^ (2 - β) (2 n) ^ β lam₂ ^ (1 / n) / lam₁ ^ (1 / n)` of Lemma K
(`lem:K`), with `β = betaN n` and `C_β = barrierConst n β`. -/
@[expose] noncomputable def affineRatioConst (n : ℕ) (lam₁ lam₂ : ℝ) : ℝ :=
  2 * holderBarrierConst n (betaN n) * (n : ℝ) ^ (2 - betaN n) * (2 * (n : ℝ)) ^ betaN n *
    lam₂ ^ (1 / (n : ℝ)) / lam₁ ^ (1 / (n : ℝ))

/-- The constant `C_K` of Lemma K (`lem:K`) is positive. -/
theorem affineRatioConst_pos (n : ℕ) [NeZero n] {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : 0 < lam₂) :
    0 < affineRatioConst n lam₁ lam₂ := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hC := holderBarrierConst_pos n (betaN_pos n) (betaN_lt_one n)
  have e1 : 0 < (n : ℝ) ^ (2 - betaN n) := Real.rpow_pos_of_pos hn _
  have e2 : 0 < (2 * (n : ℝ)) ^ betaN n := Real.rpow_pos_of_pos (by positivity) _
  have e3 : 0 < lam₂ ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos h₂ _
  have e4 : 0 < lam₁ ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos h₁ _
  unfold affineRatioConst
  positivity

/-- **Lemma K** (`lem:K`) with the source's constant `C_K = affineRatioConst n lam₁ lam₂`. For every
compact convex `G` with nonempty interior, every `w` continuous and convex on `G`, zero on `∂G`,
with `lam₁ ≤ det D²w ≤ lam₂` in the interior in the viscosity sense, and every nonconstant affine
`ℓ x = ⟪g, x⟫ + c₀` with `a = min_G ℓ`, `b = max_G ℓ`: `w` attains a negative minimum `m` on `G` and
`w X ≥ m * C_K * ((b - ℓ X) / (b - a)) ^ betaN n` for `X ∈ G`, i.e. `w X / min_G w ≤ C_K * t ^ β_n`.
-/
theorem div_min_le_affineRatioConst_mul_rpow {n : ℕ} [NeZero n] {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁)
    (h₂ : 0 < lam₂)
    (G : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (c₀ a b : ℝ) (X : EuclideanSpace ℝ (Fin n))
    (hG : IsCompact G) (hGc : Convex ℝ G) (hGi : (interior G).Nonempty)
    (hw : ContinuousOn w G) (hwc : ConvexOn ℝ G w) (hfr : ∀ x ∈ frontier G, w x = 0)
    (hGE : DetHessianGE (interior G) w lam₁) (hLE : DetHessianLE (interior G) w lam₂)
    (hg : g ≠ 0) (ha : ∀ x ∈ G, a ≤ ⟪g, x⟫_ℝ + c₀) (hb : ∀ x ∈ G, ⟪g, x⟫_ℝ + c₀ ≤ b)
    (hae : ∃ x ∈ G, ⟪g, x⟫_ℝ + c₀ = a) (hbe : ∃ x ∈ G, ⟪g, x⟫_ℝ + c₀ = b) (hX : X ∈ G) :
    ∃ m : ℝ, m < 0 ∧ (∀ x ∈ G, m ≤ w x) ∧ (∃ x ∈ G, w x = m) ∧
      m * (affineRatioConst n lam₁ lam₂ * ((b - (⟪g, X⟫_ℝ + c₀)) / (b - a)) ^ betaN n) ≤ w X := by
  have hρ : 0 < normRadius n := normRadius_pos n
  set B₀ : ℝ := holderBarrierConst n (betaN n) * normRadius n ^ (2 - betaN n) *
    lam₂ ^ (1 / (n : ℝ)) with hB₀
  have hB₀pos : 0 < B₀ :=
    mul_pos (mul_pos (holderBarrierConst_pos n (betaN_pos n) (betaN_lt_one n))
      (Real.rpow_pos_of_pos hρ _)) (Real.rpow_pos_of_pos h₂ _)
  have hbar : ∀ (K : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ),
      IsCompact K → Convex ℝ K → ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ K →
      K ⊆ closedBall 0 (normRadius n) → ContinuousOn v K → ConvexOn ℝ K v →
      (∀ x ∈ frontier K, v x = 0) → DetHessianLE (interior K) v lam₂ →
      ∀ Y ∈ interior K, -B₀ * infDist Y (frontier K) ^ betaN n ≤ v Y := by
    intro K v hK hKc hin hout hv _ hfr hLE Y hY
    have hKi : (interior K).Nonempty := ⟨Y, hY⟩
    have hcl : closure (interior K) = K := closure_interior_eq_of_convex hK.isClosed hKc hKi
    have hfrK : frontier (interior K) = frontier K :=
      frontier_interior_eq_of_convex hK.isClosed hKc hKi
    have hsub : interior K ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) (normRadius n) := by
      rw [← interior_closedBall _ hρ.ne']
      exact interior_mono hout
    have key := neg_barrierConst_mul_rpow_le (R := normRadius n) hρ h₂
      isOpen_interior hKc.interior hsub (u := v) (by rwa [hcl]) hLE (by rwa [hfrK]) Y hY
    rwa [hfrK] at key
  have hC : affineRatioConst n lam₁ lam₂ =
      2 * B₀ * (2 * normRadius n) ^ betaN n / lam₁ ^ (1 / (n : ℝ)) := by
    rw [hB₀, affineRatioConst, normRadius]
    ring
  rw [hC]
  exact lemmaK_of_barrier h₁ hB₀pos.le (betaN_pos n).le hbar
    G w g c₀ a b X hG hGc hGi hw hwc hfr hGE hLE hg ha hb hae hbe hX

/-- **Lemma K** (`lem:K`). There is a constant `C > 0` depending only on `n`, `lam₁`, `lam₂`
such that for every compact convex `G` with nonempty interior, every `w` continuous and convex
on `G`, zero on `∂G`, with `lam₁ ≤ det D²w ≤ lam₂` in the interior in the viscosity sense, and
every nonconstant affine `ℓ x = ⟪g, x⟫ + c₀` with `a = min_G ℓ`, `b = max_G ℓ`: `w` attains a
negative minimum `m` on `G` and `w X ≥ m * C * ((b - ℓ X) / (b - a)) ^ betaN n` for `X ∈ G`,
i.e. `w X / min_G w ≤ C * t ^ β_n`. The constant is the source's
`C_K = affineRatioConst n lam₁ lam₂` (`div_min_le_affineRatioConst_mul_rpow`). -/
theorem exists_affineRatioEstimate {n : ℕ} [NeZero n] {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁)
    (h₂ : 0 < lam₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Set (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ)
      (g : EuclideanSpace ℝ (Fin n)) (c₀ a b : ℝ) (X : EuclideanSpace ℝ (Fin n)),
      IsCompact G → Convex ℝ G → (interior G).Nonempty → ContinuousOn w G → ConvexOn ℝ G w →
      (∀ x ∈ frontier G, w x = 0) → DetHessianGE (interior G) w lam₁ →
      DetHessianLE (interior G) w lam₂ →
      g ≠ 0 → (∀ x ∈ G, a ≤ ⟪g, x⟫_ℝ + c₀) → (∀ x ∈ G, ⟪g, x⟫_ℝ + c₀ ≤ b) →
      (∃ x ∈ G, ⟪g, x⟫_ℝ + c₀ = a) → (∃ x ∈ G, ⟪g, x⟫_ℝ + c₀ = b) → X ∈ G →
      ∃ m : ℝ, m < 0 ∧ (∀ x ∈ G, m ≤ w x) ∧ (∃ x ∈ G, w x = m) ∧
        m * (C * ((b - (⟪g, X⟫_ℝ + c₀)) / (b - a)) ^ betaN n) ≤ w X :=
  ⟨affineRatioConst n lam₁ lam₂, affineRatioConst_pos n h₁ h₂,
    fun G w g c₀ a b X hG hGc hGi hw hwc hfr hGE hLE hg ha hb hae hbe hX =>
      div_min_le_affineRatioConst_mul_rpow h₁ h₂ G w g c₀ a b X hG hGc hGi hw hwc hfr hGE hLE hg ha hb hae hbe hX⟩

end MongeAmpere

end
