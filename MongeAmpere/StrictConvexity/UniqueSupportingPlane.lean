/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.StrictConvexity.AffineRatioEstimate
public import MongeAmpere.Convex.SupportingPlane

/-!
# Corollary 1: uniqueness of the supporting plane

Corollary 1 (`cor:1`): a convex viscosity solution of `lam₁ ≤ det D²u ≤ lam₂` on a convex domain has
a unique supporting plane at every point where it is strictly convex, and is `C¹` if it is strictly
convex everywhere.

The proof follows `cor1:step1`-`cor1:step4`, without the linear change of variables `B` of
`cor1:step1`: Lemma K (`div_min_le_affineRatioConst_mul_rpow`) is stated for an arbitrary
nonconstant affine function, so it is applied directly to `ℓ x = ⟪q, x - x₀⟫` in place of the
coordinate `z_n`, with the direction `e` normalized by `⟪q, e⟫ = 1` (so that `α = 1`).

## Main results

* `MongeAmpere.tendsto_div_zero_of_inner_le_of_strict_min`: Steps 2-4 (`cor1:step2`-`cor1:step4`),
as a contradiction from the
  normalized data a)-c) of Step 1.
* `MongeAmpere.IsSupportingAt.eq_of_strictConvexAt`: uniqueness of the supporting plane
  (Step 1, `cor1:step1`, and the reduction to `tendsto_div_zero_of_inner_le_of_strict_min`).
* `MongeAmpere.existsUnique_isSupportingAt_and_contDiffOn_of_strictConvexAt`: Corollary 1.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Steps 2-4 of the proof of Corollary 1 (`cor1:step2`, `cor1:step3`, `cor1:step4`). Let `w`
be a convex viscosity solution of `lam₁ ≤ det D²w ≤ lam₂` on the open convex set `Ω`, positive
on `Ω` except at `x₀`, where it vanishes, with `w ≥ ⟪q, · - x₀⟫` (a), b) of `cor1:step1` with
`α = 1`). If `⟪q, e⟫ = 1`, then `w (x₀ - s • e) = o(s)` as `s ↓ 0` (c) of `cor1:step1`) is
impossible, even along a sequence. -/
theorem tendsto_div_zero_of_inner_le_of_strict_min [NeZero n] {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam₁ lam₂ : ℝ}
    (hΩo : IsOpen Ω) (hw : ConvexOn ℝ Ω w) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    (hGE : DetHessianGE Ω w lam₁) (hLE : DetHessianLE Ω w lam₂)
    {x₀ q e : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hw0 : w x₀ = 0)
    (hpos : ∀ x ∈ Ω, x ≠ x₀ → 0 < w x) (hq : ∀ x ∈ Ω, ⟪q, x - x₀⟫_ℝ ≤ w x)
    (hqe : ⟪q, e⟫_ℝ = 1)
    (hsmall : ∀ ε > 0, ∀ δ > 0, ∃ s, 0 < s ∧ s < δ ∧ w (x₀ - s • e) < ε * s) : False := by
  have hcont : ContinuousOn w Ω := hw.continuousOn hΩo
  have hnonneg : ∀ x ∈ Ω, 0 ≤ w x := fun x hx => by
    rcases eq_or_ne x x₀ with rfl | h
    · exact hw0.ge
    · exact (hpos x hx h).le
  have he : e ≠ 0 := by
    rintro rfl
    simp at hqe
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hqe
  have hepos : 0 < ‖e‖ := norm_pos_iff.2 he
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_of_ne e 0 he
  -- Step 2: the radius `r` and `μ = min_{∂B_r} w > 0`.
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩo.mem_nhds hx₀)
  obtain ⟨z, hz, hzmin⟩ := (isCompact_sphere x₀ r).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 hr.le) (hcont.mono (sphere_subset_closedBall.trans hball))
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = w z := ⟨_, rfl⟩
  have hμ : 0 < μ := hμdef ▸ hpos z (hball (sphere_subset_closedBall hz))
    (ne_of_mem_sphere hz hr.ne')
  have hμle : ∀ x, dist x x₀ = r → μ ≤ w x := fun x hx => hμdef ▸ hzmin (mem_sphere.2 hx)
  obtain ⟨C, hCdef⟩ : ∃ C, C = affineRatioConst n lam₁ lam₂ := ⟨_, rfl⟩
  have hC : 0 < C := hCdef ▸ affineRatioConst_pos n h₁ h₂
  have hβ : 0 < betaN n := betaN_pos n
  obtain ⟨ε₀, hε₀def⟩ : ∃ ε₀ : ℝ, ε₀ = (1 / (2 * C)) ^ (1 / betaN n) / 4 := ⟨_, rfl⟩
  have hε₀ : 0 < ε₀ := by
    rw [hε₀def]
    positivity
  have hqr : 0 < ‖q‖ * r + 2 := by positivity
  -- Step 3: the choice of `σ = 2 s` and `τ = τ(σ) = w (x₀ - s • e) / s`.
  obtain ⟨s, hs, hsδ, hsw⟩ := hsmall (min (1 / 2) (min (μ / (‖q‖ * r + 2)) ε₀))
    (lt_min (by norm_num) (lt_min (div_pos hμ hqr) hε₀)) (min 1 (r / ‖e‖))
    (lt_min one_pos (div_pos hr hepos))
  have hs1 : s < 1 := hsδ.trans_le (min_le_left _ _)
  have hsr : s * ‖e‖ < r := by
    rw [← lt_div_iff₀ hepos]
    exact hsδ.trans_le (min_le_right _ _)
  obtain ⟨xs, hxs⟩ : ∃ xs, xs = x₀ - s • e := ⟨_, rfl⟩
  have hxsd : dist xs x₀ = s * ‖e‖ := by
    rw [dist_eq_norm, hxs, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.le]
  have hxsB : xs ∈ closedBall x₀ r := by
    rw [mem_closedBall, hxsd]
    exact hsr.le
  have hxsne : xs ≠ x₀ := by
    intro h
    rw [h, dist_self] at hxsd
    have := mul_pos hs hepos
    linarith
  rw [← hxs] at hsw
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = w xs / s := ⟨_, rfl⟩
  have hτpos : 0 < τ := hτ ▸ div_pos (hpos xs (hball hxsB) hxsne) hs
  have hτε : τ < min (1 / 2) (min (μ / (‖q‖ * r + 2)) ε₀) := by
    rw [hτ, div_lt_iff₀ hs]
    exact hsw
  have hτ2 : τ < 1 / 2 := hτε.trans_le (min_le_left _ _)
  have hτμ : τ * (‖q‖ * r + 2) < μ := by
    rw [← lt_div_iff₀ hqr]
    exact hτε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτε₀ : τ < ε₀ := hτε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hτs : τ * s = w xs := by rw [hτ, div_mul_cancel₀ _ hs.ne']
  -- Step 2: the function `w' = u_{σ,τ}` and the set `G`.
  obtain ⟨w', hw'def⟩ : ∃ w' : EuclideanSpace ℝ (Fin n) → ℝ,
      w' = fun x => w x - (⟪τ • q, x⟫_ℝ + τ * (2 * s - ⟪q, x₀⟫_ℝ)) := ⟨_, rfl⟩
  have hw' : ∀ x, w' x = w x - τ * (⟪q, x - x₀⟫_ℝ + 2 * s) := fun x => by
    rw [hw'def]
    simp only [real_inner_smul_left, inner_sub_right]
    ring
  have hw'conv : ConvexOn ℝ Ω w' := hw'def ▸ convexOn_sub_inner_add_const hw _ _
  have hw'cont : ContinuousOn w' Ω := hw'def ▸ hcont.sub
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) =>
      ⟪τ • q, x⟫_ℝ + τ * (2 * s - ⟪q, x₀⟫_ℝ)).continuousOn
  have hτspos : 0 < τ * s := mul_pos hτpos hs
  have hw'x₀ : w' x₀ = -(2 * τ * s) := by
    rw [hw', hw0, sub_self, inner_zero_right]
    ring
  have hqxs : ⟪q, xs - x₀⟫_ℝ = -s := by
    rw [hxs, sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, hqe, mul_one]
  have hw'xs : w' xs = 0 := by
    rw [hw', hqxs, ← hτs]
    ring
  have hw'ge : ∀ x ∈ Ω, -(2 * τ * s) ≤ w' x := by
    intro x hx
    rw [hw']
    have h1 := hq x hx
    have h2 := hnonneg x hx
    rcases le_total 0 ⟪q, x - x₀⟫_ℝ with h | h
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - τ) h]
    · nlinarith [mul_nonneg hτpos.le (neg_nonneg.2 h)]
  obtain ⟨G, hG⟩ : ∃ G : Set (EuclideanSpace ℝ (Fin n)),
      G = closedBall x₀ r ∩ w' ⁻¹' Iic 0 := ⟨_, rfl⟩
  have hGmem : ∀ x, x ∈ G ↔ x ∈ closedBall x₀ r ∧ w' x ≤ 0 := fun x => by
    rw [hG]
    rfl
  have hGB : G ⊆ closedBall x₀ r := fun x hx => ((hGmem x).1 hx).1
  have hGΩ : G ⊆ Ω := hGB.trans hball
  have hGclosed : IsClosed G :=
    hG ▸ (hw'cont.mono hball).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  have hGcomp : IsCompact G := (isCompact_closedBall x₀ r).of_isClosed_subset hGclosed hGB
  have hGconv : Convex ℝ G := by
    rw [hG]
    exact (hw'conv.subset hball (convex_closedBall x₀ r)).convex_le 0
  have hGball : G ⊆ ball x₀ r := by
    intro x hx
    rw [mem_ball]
    refine lt_of_le_of_ne (mem_closedBall.1 (hGB hx)) fun hd => ?_
    have h1 := hμle x hd
    have h2 := ((hGmem x).1 hx).2
    rw [hw'] at h2
    have h3 : ⟪q, x - x₀⟫_ℝ ≤ ‖q‖ * r := by
      have := real_inner_le_norm q (x - x₀)
      rwa [← dist_eq_norm, hd] at this
    have h4 : τ * (⟪q, x - x₀⟫_ℝ + 2 * s) ≤ τ * (‖q‖ * r + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hτpos.le
    linarith
  have hint : ∀ x ∈ ball x₀ r, w' x < 0 → x ∈ interior G := by
    intro x hx hneg
    have hopen : IsOpen ((Ω ∩ w' ⁻¹' Iio 0) ∩ ball x₀ r) :=
      (hw'cont.isOpen_inter_preimage hΩo isOpen_Iio).inter isOpen_ball
    exact interior_maximal
      (fun y (hy : y ∈ (Ω ∩ w' ⁻¹' Iio 0) ∩ ball x₀ r) =>
        (hGmem y).2 ⟨ball_subset_closedBall hy.2, le_of_lt hy.1.2⟩) hopen
      ⟨⟨hball (ball_subset_closedBall hx), hneg⟩, hx⟩
  have hx₀G : x₀ ∈ interior G := hint x₀ (mem_ball_self hr) (by rw [hw'x₀]; linarith)
  have hfr : ∀ x ∈ frontier G, w' x = 0 := by
    intro x hx
    have hxG : x ∈ G := hGclosed.frontier_subset hx
    refine le_antisymm ((hGmem x).1 hxG).2 (not_lt.1 fun hneg => ?_)
    exact hx.2 (hint x (hGball hxG) hneg)
  have hintΩ : interior G ⊆ Ω := interior_subset.trans hGΩ
  have hGE' : DetHessianGE (interior G) w' lam₁ :=
    hw'def ▸ (hGE.mono isOpen_interior hintΩ).sub_affine (τ • q) (τ * (2 * s - ⟪q, x₀⟫_ℝ))
  have hLE' : DetHessianLE (interior G) w' lam₂ :=
    hw'def ▸ (hLE.mono isOpen_interior hintΩ).sub_affine (τ • q) (τ * (2 * s - ⟪q, x₀⟫_ℝ))
  -- Step 3: the extreme values `a = C⁻`, `b = C⁺` of `ℓ = ⟪q, · - x₀⟫` on `G`.
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = -⟪q, x₀⟫_ℝ := ⟨_, rfl⟩
  have hℓ : ∀ x, ⟪q, x⟫_ℝ + c₀ = ⟪q, x - x₀⟫_ℝ := fun x => by
    rw [inner_sub_right, hc₀]
    ring
  have hℓc : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) => ⟪q, x⟫_ℝ + c₀) G :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) => ⟪q, x⟫_ℝ + c₀).continuousOn
  have hx₀G' : x₀ ∈ G := interior_subset hx₀G
  obtain ⟨xa, hxa, hamin⟩ := hGcomp.exists_isMinOn ⟨x₀, hx₀G'⟩ hℓc
  obtain ⟨xb, hxb, hbmax⟩ := hGcomp.exists_isMaxOn ⟨x₀, hx₀G'⟩ hℓc
  obtain ⟨a, ha⟩ : ∃ a, ⟪q, xa⟫_ℝ + c₀ = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, ⟪q, xb⟫_ℝ + c₀ = b := ⟨_, rfl⟩
  have hale : ∀ x ∈ G, a ≤ ⟪q, x⟫_ℝ + c₀ := fun x hx => ha ▸ hamin hx
  have hleb : ∀ x ∈ G, ⟪q, x⟫_ℝ + c₀ ≤ b := fun x hx => hb ▸ hbmax hx
  -- Step 4: Lemma K at `X = x₀`.
  obtain ⟨m, hm, hmle, ⟨xm, hxm, hxmeq⟩, hest⟩ :=
      div_min_le_affineRatioConst_mul_rpow h₁ h₂ G w' q c₀ a b x₀
    hGcomp hGconv ⟨x₀, hx₀G⟩ (hw'cont.mono hGΩ) (hw'conv.subset hGΩ hGconv) hfr hGE' hLE' hq0
    hale hleb ⟨xa, hxa, ha⟩ ⟨xb, hxb, hb⟩ hx₀G'
  have hmeq : m = w' x₀ := le_antisymm (hmle x₀ hx₀G') (by
    rw [hw'x₀, ← hxmeq]
    exact hw'ge xm (hGΩ hxm))
  have hx₀ℓ : ⟪q, x₀⟫_ℝ + c₀ = 0 := by rw [hℓ, sub_self, inner_zero_right]
  rw [hx₀ℓ, sub_zero, ← hmeq, ← hCdef] at hest
  have hone : 1 ≤ C * (b / (b - a)) ^ betaN n := by
    by_contra h
    push Not at h
    nlinarith
  have hb0 : 0 ≤ b := by
    have := hleb x₀ hx₀G'
    linarith
  have has : a ≤ -s := by
    have := hale xs ((hGmem xs).2 ⟨hxsB, hw'xs.le⟩)
    rw [hℓ, hqxs] at this
    exact this
  have hb4 : b ≤ 4 * τ * s := by
    have h1 := ((hGmem xb).1 hxb).2
    have h2 := hq xb (hGΩ hxb)
    rw [hw', ← hℓ, hb] at h1
    rw [← hℓ, hb] at h2
    nlinarith [mul_nonneg hb0 (by linarith : (0 : ℝ) ≤ 1 / 2 - τ)]
  have hba : 0 < b - a := by linarith
  have ht : b / (b - a) ≤ 4 * τ := by
    rw [div_le_iff₀ hba]
    have := mul_le_mul_of_nonneg_left (by linarith : s ≤ b - a)
      (by linarith : (0 : ℝ) ≤ 4 * τ)
    linarith
  have hrp : (b / (b - a)) ^ betaN n ≤ (4 * τ) ^ betaN n :=
    Real.rpow_le_rpow (div_nonneg hb0 hba.le) ht hβ.le
  have hrp2 : (4 * τ) ^ betaN n < (4 * ε₀) ^ betaN n :=
    Real.rpow_lt_rpow (by linarith) (by linarith) hβ
  have hrp3 : (4 * ε₀) ^ betaN n = 1 / (2 * C) := by
    have h4 : 4 * ε₀ = (1 / (2 * C)) ^ (1 / betaN n) := by
      rw [hε₀def]
      ring
    rw [h4, ← Real.rpow_mul (by positivity), one_div_mul_cancel hβ.ne', Real.rpow_one]
  have hlt : C * (b / (b - a)) ^ betaN n < 1 := by
    calc C * (b / (b - a)) ^ betaN n ≤ C * (4 * τ) ^ betaN n :=
          mul_le_mul_of_nonneg_left hrp hC.le
      _ < C * (1 / (2 * C)) := by
          rw [← hrp3]
          exact mul_lt_mul_of_pos_left hrp2 hC
      _ = 1 / 2 := by
          field_simp
      _ < 1 := by norm_num
  linarith

/-- Corollary 1 (`cor:1`), uniqueness: a convex viscosity solution of
`lam₁ ≤ det D²u ≤ lam₂` on an open set has at most one supporting plane at a point of strict
convexity. Step 1 (`cor1:step1`) is carried out here; Steps 2-4 are
`tendsto_div_zero_of_inner_le_of_strict_min`. -/
theorem IsSupportingAt.eq_of_strictConvexAt [NeZero n] {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam₁ lam₂ : ℝ} (hΩo : IsOpen Ω) (hu : ConvexOn ℝ Ω u) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    (hGE : DetHessianGE Ω u lam₁) (hLE : DetHessianLE Ω u lam₂)
    {x₀ p₁ p₂ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) (hsc : StrictConvexAt Ω u x₀)
    (hp₁ : IsSupportingAt Ω u x₀ p₁) (hp₂ : IsSupportingAt Ω u x₀ p₂) : p₁ = p₂ := by
  by_contra hne
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ = p₂ - p₁ := ⟨_, rfl⟩
  have he₀ne : e₀ ≠ 0 := he₀ ▸ sub_ne_zero.2 (Ne.symm hne)
  have he₀pos : 0 < ‖e₀‖ := norm_pos_iff.2 he₀ne
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩo.mem_nhds hx₀)
  -- points `x k = x₀ - t k • e₀ → x₀` and supporting slopes `p k` there
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℝ, t = fun k : ℕ => r / ‖e₀‖ * (1 / ((k : ℝ) + 1)) :=
    ⟨_, rfl⟩
  have htpos : ∀ k, 0 < t k := fun k => by
    rw [ht]
    exact mul_pos (div_pos hr he₀pos) (by positivity)
  have htle : ∀ k, t k * ‖e₀‖ ≤ r := fun k => by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    calc t k * ‖e₀‖ = r * (1 / ((k : ℝ) + 1)) := by
          rw [ht]
          field_simp
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left h1 hr.le
      _ = r := mul_one r
  have htlim : Tendsto t atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / ‖e₀‖)
    rw [mul_zero] at this
    rw [ht]
    exact this
  obtain ⟨x, hx⟩ : ∃ x : ℕ → EuclideanSpace ℝ (Fin n), x = fun k => x₀ - t k • e₀ := ⟨_, rfl⟩
  have e1 : ∀ k, x₀ - x k = t k • e₀ := fun k => by
    rw [hx]
    simp
  have e2 : ∀ k, x k - x₀ = -(t k • e₀) := fun k => by rw [← e1, neg_sub]
  have hxΩ : ∀ k, x k ∈ Ω := fun k => hball (by
    rw [mem_closedBall, dist_eq_norm, e2, norm_neg, norm_smul, Real.norm_of_nonneg (htpos k).le]
    exact htle k)
  have hxlim : Tendsto x atTop (𝓝 x₀) := by
    have := (tendsto_const_nhds (x := x₀)).sub (htlim.smul_const e₀)
    rw [zero_smul, sub_zero] at this
    rw [hx]
    exact this
  choose p hp using fun k => exists_isSupportingAt hΩo hu (hxΩ k)
  obtain ⟨p₀, hp₀, φ, hφ, hlim⟩ := exists_isSupportingAt_tendsto_subseq hΩo hu hx₀ hxlim hp
  -- monotonicity of the subdifferential: `p₀` minimizes `⟪·, e₀⟫` over `∂u(x₀)`
  have hmono : ∀ k, ∀ p', IsSupportingAt Ω u x₀ p' → ⟪p k, e₀⟫_ℝ ≤ ⟪p', e₀⟫_ℝ := by
    intro k p' hp'
    have h1 := hp k x₀ hx₀
    have h2 := hp' (x k) (hxΩ k)
    rw [e1, real_inner_smul_right] at h1
    rw [e2, inner_neg_right, real_inner_smul_right] at h2
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (htpos k) (sub_pos.2 hc)]
  have hinnerlim : Tendsto (fun k => ⟪p (φ k), e₀⟫_ℝ) atTop (𝓝 ⟪p₀, e₀⟫_ℝ) :=
    hlim.inner tendsto_const_nhds
  have hmin : ∀ p', IsSupportingAt Ω u x₀ p' → ⟪p₀, e₀⟫_ℝ ≤ ⟪p', e₀⟫_ℝ := fun p' hp' =>
    le_of_tendsto' hinnerlim fun k => hmono (φ k) p' hp'
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = ⟪p₂ - p₀, e₀⟫_ℝ := ⟨_, rfl⟩
  have hκ : 0 < κ := by
    have h1 := hmin p₁ hp₁
    have h2 : 0 < ⟪p₂ - p₁, e₀⟫_ℝ := by
      rw [← he₀]
      exact real_inner_self_pos.2 he₀ne
    rw [inner_sub_left] at h2
    rw [hκdef, inner_sub_left]
    linarith
  -- the normalized function `w` of Step 1
  obtain ⟨w, hwdef⟩ : ∃ w : EuclideanSpace ℝ (Fin n) → ℝ,
      w = fun x => u x - (⟪p₀, x⟫_ℝ + (u x₀ - ⟪p₀, x₀⟫_ℝ)) := ⟨_, rfl⟩
  have hwx : ∀ x, w x = u x - u x₀ - ⟪p₀, x - x₀⟫_ℝ := fun x => by
    rw [hwdef, inner_sub_right]
    ring
  have hwc : ConvexOn ℝ Ω w := hwdef ▸ convexOn_sub_inner_add_const hu p₀ _
  have hwGE : DetHessianGE Ω w lam₁ := hwdef ▸ hGE.sub_affine p₀ _
  have hwLE : DetHessianLE Ω w lam₂ := hwdef ▸ hLE.sub_affine p₀ _
  refine tendsto_div_zero_of_inner_le_of_strict_min hΩo hwc h₁ h₂ hwGE hwLE (q := p₂ - p₀)
      (e := κ⁻¹ • e₀) hx₀ ?_ ?_ ?_ ?_ ?_
  · simp [hwx]
  · intro y hy hyne
    rw [hwx]
    have h1 := hp₀ y hy
    have h2 : u y ≠ u x₀ + ⟪p₀, y - x₀⟫_ℝ := fun h => hyne (by
      have hmem : y ∈ {x ∈ Ω | u x = u x₀ + ⟪p₀, x - x₀⟫_ℝ} := ⟨hy, h⟩
      rw [hsc p₀ hp₀] at hmem
      exact hmem)
    have := lt_of_le_of_ne h1 (Ne.symm h2)
    linarith
  · intro y hy
    rw [hwx, inner_sub_left]
    linarith [hp₂ y hy]
  · rw [real_inner_smul_right, ← hκdef, inv_mul_cancel₀ hκ.ne']
  · intro ε hε δ hδ
    have hA : ∀ᶠ k in atTop, ⟪p₀, e₀⟫_ℝ - ⟪p (φ k), e₀⟫_ℝ < ε * κ := by
      have h0 : Tendsto (fun k => ⟪p₀, e₀⟫_ℝ - ⟪p (φ k), e₀⟫_ℝ) atTop (𝓝 0) := by
        have := (tendsto_const_nhds (x := ⟪p₀, e₀⟫_ℝ)).sub hinnerlim
        rwa [sub_self] at this
      exact h0.eventually (gt_mem_nhds (mul_pos hε hκ))
    have hB : ∀ᶠ k in atTop, κ * t (φ k) < δ := by
      have h0 : Tendsto (fun k => κ * t (φ k)) atTop (𝓝 0) := by
        have := (htlim.comp hφ.tendsto_atTop).const_mul κ
        rwa [mul_zero] at this
      exact h0.eventually (gt_mem_nhds hδ)
    obtain ⟨k, hkA, hkB⟩ := (hA.and hB).exists
    refine ⟨κ * t (φ k), mul_pos hκ (htpos _), hkB, ?_⟩
    have hpt : x₀ - (κ * t (φ k)) • κ⁻¹ • e₀ = x (φ k) := by
      rw [smul_smul, mul_comm κ, mul_assoc, mul_inv_cancel₀ hκ.ne', mul_one, ← e1, sub_sub_cancel]
    rw [hpt, hwx]
    have h1 := hp (φ k) x₀ hx₀
    rw [e1, real_inner_smul_right] at h1
    rw [e2, inner_neg_right, real_inner_smul_right]
    nlinarith [mul_lt_mul_of_pos_left hkA (htpos (φ k))]

/-- Corollary 1 (`cor:1`; Caffarelli 1990): let `u` be a convex viscosity solution of
`lam₁ ≤ det D²u ≤ lam₂` in the convex domain `Ω`. If `u` is strictly convex at `x₀ ∈ Ω`, it has
exactly one supporting affine function at `x₀`; if it is strictly convex at every point of `Ω`,
it is differentiable and `C¹` on `Ω` (by (F1), `F:conv`). -/
theorem existsUnique_isSupportingAt_and_contDiffOn_of_strictConvexAt [NeZero n]
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam₁ lam₂ : ℝ} (hΩo : IsOpen Ω)
    (hu : ConvexOn ℝ Ω u) (h₁ : 0 < lam₁) (h₂ : 0 < lam₂)
    (hGE : DetHessianGE Ω u lam₁) (hLE : DetHessianLE Ω u lam₂) :
    (∀ x₀ ∈ Ω, StrictConvexAt Ω u x₀ → ∃! p, IsSupportingAt Ω u x₀ p) ∧
      ((∀ x₀ ∈ Ω, StrictConvexAt Ω u x₀) → DifferentiableOn ℝ u Ω ∧ ContDiffOn ℝ 1 u Ω) := by
  refine ⟨fun x₀ hx₀ hsc => ?_, fun hsc => ?_⟩
  · obtain ⟨p, hp⟩ := exists_isSupportingAt hΩo hu hx₀
    exact ⟨p, hp, fun p' hp' =>
      IsSupportingAt.eq_of_strictConvexAt hΩo hu h₁ h₂ hGE hLE hx₀ hsc hp' hp⟩
  · exact differentiableOn_and_contDiffOn_one_of_unique_isSupportingAt hΩo hu
      fun x hx p p' hp hp' =>
        IsSupportingAt.eq_of_strictConvexAt hΩo hu h₁ h₂ hGE hLE hx (hsc x hx) hp hp'

end MongeAmpere

end
