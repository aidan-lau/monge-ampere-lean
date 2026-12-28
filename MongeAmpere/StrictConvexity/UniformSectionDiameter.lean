/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.StrictConvexity.SectionDiameterCompactness
public import MongeAmpere.StrictConvexity.EnvelopeBarrier
public import MongeAmpere.Convex.SupportingPlane

/-!
# Corollary 2(b): uniform smallness of sections

Corollary 2(b) (`cor2:b`).

* `MongeAmpere.exists_largeSectionConfig_of_not_diam_le`: the normalization `cor2b:step1`. A
  configuration `(Ω, f, u, X₀, p)` of the class of Corollary 2(b) whose section of height `ρ`
  has diameter larger than `η` yields a normalized configuration `MongeAmpere.LargeSectionConfig`.
  Lemmas F and H enter as the two hypotheses `hF`, `hH` (instances for this configuration).
* `MongeAmpere.exists_pos_forall_diam_section_le`: Corollary 2(b), in the form
  `∀ η > 0, ∃ ρ₀ > 0, …` of `σ(0⁺) = 0`.

The modulus `ω` enters only through `ω (2 R) ≥ osc f` (as the source remarks), so only its
monotonicity and nonnegativity on `[0, ∞)` are used.

Deviations from the source's Step 1, none of which changes the argument: the oscillation of
`u` is bounded by `2 ω(2R) + κ R² / 2` using an arbitrary boundary value in place of `min f`;
the point `Y` of the section is moved into `Ω` (at the cost of doubling the height and halving
the distance), so that convexity of `w` is only used on `Ω`; and `Γ(g) = Γ(f) - L` is replaced
by the function `Γ(f) - L` itself.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

/-- **Corollary 2(b), normalization** (`cor2b:step1`). Let `(Ω, f, u, X₀, p)` be a
configuration of the class of Corollary 2(b), with `osc f ≤ A`, for which Lemma F holds with
constant `B` (`hF`) and Lemma H with constant `C₂` (`hH`). If `C₂ (d₀^(1/2) + d₀^(1/n)) < δ`
then `dist (X₀, ∂Ω) ≥ d₀`, and if the section of height `ρ` at `X₀` has diameter larger than
`η`, the functions `w = u - L` and `G = Γ(f) - L`, `L x = u X₀ + ⟪p, x - X₀⟫`, form a
normalized configuration with a point `Y ∈ Ω`, `w Y ≤ 2ρ`, `dist X₀ Y ≥ η / 4`. -/
theorem exists_largeSectionConfig_of_not_diam_le [NeZero n] {R lam₁ lam₂ δ A B C₂ d₀ t η ρ : ℝ}
    (hC₂ : 0 ≤ C₂) (hd₀ : 0 < d₀) (hd₀1 : d₀ < 1)
    (hd₀δ : C₂ * (d₀ ^ (1 / 2 : ℝ) + d₀ ^ (1 / (n : ℝ))) < δ) (htd : t < d₀) (hη : 0 < η)
    (hρ : 0 < ρ) {Ω : Set (EuclideanSpace ℝ (Fin n))} {f u : EuclideanSpace ℝ (Fin n) → ℝ}
    {X₀ p : EuclideanSpace ℝ (Fin n)} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩR : Ω ⊆ ball 0 R) (hf : ContinuousOn f (frontier Ω))
    (hosc : ∀ x ∈ frontier Ω, ∀ z ∈ frontier Ω, |f x - f z| ≤ A)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_conv : ConvexOn ℝ Ω u)
    (hGE : DetHessianGE Ω u lam₁) (hLE : DetHessianLE Ω u lam₂)
    (hu_bd : ∀ x ∈ frontier Ω, u x = f x) (hX₀ : X₀ ∈ Ω)
    (henv : ((u X₀ + δ : ℝ) : EReal) ≤ convexEnvelope Ω f X₀) (hp : IsSupportingAt Ω u X₀ p)
    (hF : ∀ a : ℝ, (∀ z ∈ frontier Ω, a ≤ u z) → ∀ x ∈ Ω, a - B ≤ u x)
    (hH : ∀ z ∈ Ω, infDist z (frontier Ω) < 1 → convexEnvelope Ω f z ≤
      ((u z + C₂ * (infDist z (frontier Ω) ^ (1 / 2 : ℝ) +
        infDist z (frontier Ω) ^ (1 / (n : ℝ))) : ℝ) : EReal))
    (hdiam : ¬ diam {x ∈ closure Ω | u x ≤ u X₀ + ⟪p, x - X₀⟫_ℝ + ρ} ≤ η) :
    ∃ Y, LargeSectionConfig R (2 * A + B + 2 * R * ((2 * A + B) / d₀)) d₀ δ (η / 4) t
      (C₂ * (t ^ (1 / 2 : ℝ) + t ^ (1 / (n : ℝ)))) lam₁ lam₂ Ω
      (fun x => u x - (⟪p, x⟫_ℝ + (u X₀ - ⟪p, X₀⟫_ℝ)))
      (fun x => (convexEnvelope Ω f x).toReal - (⟪p, x⟫_ℝ + (u X₀ - ⟪p, X₀⟫_ℝ))) X₀ Y
      (2 * ρ) := by
  have hbdd : Bornology.IsBounded Ω := isBounded_ball.subset hΩR
  have hn : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hτ : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      C₂ * (a ^ (1 / 2 : ℝ) + a ^ (1 / (n : ℝ))) ≤
        C₂ * (b ^ (1 / 2 : ℝ) + b ^ (1 / (n : ℝ))) := fun ha hab =>
    mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow ha hab (by norm_num))
      (Real.rpow_le_rpow ha hab hn)) hC₂
  -- the boundary values lie in an interval of length `2 A`
  obtain ⟨v, t₁, t₂, -, -, hz₀, -⟩ :=
    exists_add_smul_mem_frontier_of_mem_closure hbdd (subset_closure hX₀)
  obtain ⟨m, hm⟩ : ∃ m, m = f (X₀ + t₁ • v) - A := ⟨_, rfl⟩
  have hfm : ∀ z ∈ frontier Ω, m ≤ f z ∧ f z ≤ m + 2 * A := fun z hz => by
    have := abs_le.1 (hosc z hz _ hz₀)
    constructor <;> linarith
  have hne : Ω ≠ univ := by
    rintro rfl
    simp at hz₀
  -- Lemma L
  have hΓ : ∀ x ∈ closure Ω,
      ((convexEnvelope Ω f x).toReal : EReal) = convexEnvelope Ω f x := fun x hx =>
    coe_toReal_convexEnvelope hbdd hf hx
  have hΓle : ∀ x ∈ closure Ω, (convexEnvelope Ω f x).toReal ≤ m + 2 * A := fun x hx => by
    have := convexEnvelope_le_of_forall_le hbdd (fun z hz => (hfm z hz).2) hx
    rw [← hΓ x hx] at this
    exact EReal.coe_le_coe_iff.1 this
  have huΓ : ∀ x ∈ Ω, u x ≤ (convexEnvelope Ω f x).toReal := fun x hx => by
    have := le_convexEnvelope_of_convexOn hΩ_open hu_cont hu_conv hu_bd hx
    rw [← hΓ x (subset_closure hx)] at this
    exact EReal.coe_le_coe_iff.1 this
  have hu_le : ∀ x ∈ Ω, u x ≤ m + 2 * A := fun x hx =>
    (huΓ x hx).trans (hΓle x (subset_closure hx))
  -- Lemma F
  have hu_ge : ∀ x ∈ Ω, m - B ≤ u x :=
    hF m fun z hz => by rw [hu_bd z hz]; exact (hfm z hz).1
  have hosc_u : ∀ y ∈ Ω, ∀ z ∈ Ω, u y - u z ≤ 2 * A + B := fun y hy z hz => by
    linarith [hu_le y hy, hu_ge z hz]
  have hM₀ : 0 ≤ 2 * A + B := by linarith [hosc_u X₀ hX₀ X₀ hX₀]
  -- Lemma H at `X₀`: `dist (X₀, ∂Ω) ≥ d₀`
  have hdX : d₀ ≤ infDist X₀ (frontier Ω) := by
    by_contra hcon
    rw [not_le] at hcon
    have h2 := henv.trans (hH X₀ hX₀ (hcon.trans hd₀1))
    rw [EReal.coe_le_coe_iff] at h2
    linarith [hτ (infDist_nonneg (x := X₀) (s := frontier Ω)) hcon.le]
  have hball : ball X₀ d₀ ⊆ Ω :=
    (ball_subset_ball hdX).trans (ball_infDist_frontier_subset hΩ_open hne hX₀)
  -- `F:lip`: the slope of the supporting plane
  have hpn : ‖p‖ ≤ (2 * A + B) / d₀ := norm_le_div_of_forall_inner_le hd₀ hball hosc_u hp
  have hR : 0 ≤ R := by
    have := mem_ball_zero_iff.1 (hΩR hX₀)
    linarith [norm_nonneg X₀]
  have hinner : ∀ x ∈ Ω, |⟪p, x - X₀⟫_ℝ| ≤ 2 * R * ((2 * A + B) / d₀) := fun x hx => by
    have h1 : ‖x - X₀‖ ≤ 2 * R := by
      have := mem_ball_zero_iff.1 (hΩR hx)
      have := mem_ball_zero_iff.1 (hΩR hX₀)
      linarith [norm_sub_le x X₀]
    calc |⟪p, x - X₀⟫_ℝ| ≤ ‖p‖ * ‖x - X₀‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * A + B) / d₀ * (2 * R) :=
        mul_le_mul hpn h1 (norm_nonneg _) (div_nonneg hM₀ hd₀.le)
      _ = 2 * R * ((2 * A + B) / d₀) := by ring
  have hL : ∀ x, ⟪p, x⟫_ℝ + (u X₀ - ⟪p, X₀⟫_ℝ) = u X₀ + ⟪p, x - X₀⟫_ℝ := fun x => by
    rw [inner_sub_right]
    ring
  -- a point of the section far from `X₀`, moved into `Ω`
  obtain ⟨S, hS⟩ : ∃ S, S = {x ∈ closure Ω | u x ≤ u X₀ + ⟪p, x - X₀⟫_ℝ + ρ} := ⟨_, rfl⟩
  rw [← hS] at hdiam
  have hSmem : ∀ x, x ∈ S ↔ x ∈ closure Ω ∧ u x ≤ u X₀ + ⟪p, x - X₀⟫_ℝ + ρ := fun x => by
    rw [hS]
    rfl
  obtain ⟨y, hy, hXy⟩ : ∃ y ∈ S, η / 2 < dist X₀ y := by
    by_contra hcon
    push Not at hcon
    refine hdiam (diam_le_of_forall_dist_le hη.le fun a ha b hb => ?_)
    linarith [dist_triangle_left a b X₀, hcon a ha, hcon b hb]
  rw [hSmem] at hy
  have hwcont : ContinuousOn (fun x => u x - (⟪p, x⟫_ℝ + (u X₀ - ⟪p, X₀⟫_ℝ))) (closure Ω) :=
    hu_cont.sub (Continuous.continuousOn (by fun_prop))
  have hneBot : (𝓝[Ω] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy.1
  have h1 : ∀ᶠ x in 𝓝[Ω] y, u x - (⟪p, x⟫_ℝ + (u X₀ - ⟪p, X₀⟫_ℝ)) <
      u y - (⟪p, y⟫_ℝ + (u X₀ - ⟪p, X₀⟫_ℝ)) + ρ :=
    (ContinuousWithinAt.tendsto ((hwcont y hy.1).mono subset_closure)).eventually
      (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ x in 𝓝[Ω] y, dist x y < η / 4 :=
    nhdsWithin_le_nhds (ball_mem_nhds y (by positivity))
  obtain ⟨Y, ⟨hY1, hY2⟩, hYΩ⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
  have hconvΓ : ConvexOn ℝ Ω fun x => (convexEnvelope Ω f x).toReal :=
    (convexOn_toReal_convexEnvelope hΩ_conv hbdd hf).subset subset_closure hΩ_conv
  refine ⟨Y, ?_⟩
  exact
    { isOpen := hΩ_open
      convex := hΩ_conv
      subset_ball := hΩR
      convexOn := convexOn_sub_inner_add_const hu_conv p _
      nonneg := fun x hx => by
        have := hp x hx
        simp only [hL]
        linarith
      le := fun x hx => by
        simp only [hL]
        linarith [hosc_u x hx X₀ hX₀, (abs_le.1 (hinner x hx)).1]
      detGE := hGE.sub_affine p _
      detLE := hLE.sub_affine p _
      ball_subset := hball
      apply_X := by ring
      mem_Y := hYΩ
      apply_Y_le := by
        have := hy.2
        rw [hL] at hY1 ⊢
        rw [hL] at hY1
        linarith
      le_dist := by
        have := dist_triangle X₀ Y y
        linarith
      convexOn_G := convexOn_sub_inner_add_const hconvΓ p _
      G_nonneg := fun x hx => by
        have := hp x hx
        simp only [hL]
        linarith [huΓ x hx]
      G_le := fun x hx => by
        simp only [hL]
        linarith [hΓle x (subset_closure hx), hu_ge X₀ hX₀, (abs_le.1 (hinner x hx)).1]
      le_G := by
        rw [← hΓ X₀ (subset_closure hX₀), EReal.coe_le_coe_iff] at henv
        simp only [hL, sub_self, inner_zero_right, add_zero]
        linarith
      G_le_add := fun z hz hzt => by
        have h3 := hH z hz (hzt.trans (htd.trans hd₀1))
        rw [← hΓ z (subset_closure hz), EReal.coe_le_coe_iff] at h3
        linarith [hτ (infDist_nonneg (x := z) (s := frontier Ω)) hzt.le] }

/-- **Corollary 2(b)** (`cor2:b`; Caffarelli 1990), uniformity: given `n`, `R`, `lam₁ ≤ lam₂`,
`δ`, a nondecreasing `ω : [0, ∞) → [0, ∞)` and `η > 0`, there is `ρ₀ > 0` such that for every
configuration `(Ω, f, u, X₀, p)` as in Corollary 2 with `Ω ⊆ B_R`, `|f x - f z| ≤ ω (dist x z)`
on `∂Ω`, `Γ(f)(X₀) - u X₀ ≥ δ` and `p` supporting `u` at `X₀`, the sections
`{x ∈ closure Ω | u x ≤ u X₀ + ⟪p, x - X₀⟫ + ρ}`, `0 < ρ < ρ₀`, have diameter at most `η`. -/
theorem exists_pos_forall_diam_section_le {n : ℕ} [NeZero n] {R lam₁ lam₂ δ : ℝ}
    (hR : 0 < R) (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) (hδ : 0 < δ)
    {ω : ℝ → ℝ} (hω_mono : MonotoneOn ω (Ici 0)) (_hω_nonneg : ∀ t, 0 ≤ t → 0 ≤ ω t)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (f u : EuclideanSpace ℝ (Fin n) → ℝ) (X₀ p : EuclideanSpace ℝ (Fin n)),
      IsOpen Ω → Ω.Nonempty → Convex ℝ Ω → Ω ⊆ Metric.ball 0 R →
      ContinuousOn f (frontier Ω) →
      (∀ x ∈ frontier Ω, ∀ z ∈ frontier Ω, |f x - f z| ≤ ω (dist x z)) →
      ContinuousOn u (closure Ω) → ConvexOn ℝ Ω u →
      DetHessianGE Ω u lam₁ → DetHessianLE Ω u lam₂ → (∀ x ∈ frontier Ω, u x = f x) →
      X₀ ∈ Ω → ((u X₀ + δ : ℝ) : EReal) ≤ convexEnvelope Ω f X₀ → IsSupportingAt Ω u X₀ p →
      ∀ ρ ∈ Ioo 0 ρ₀, Metric.diam {x ∈ closure Ω | u x ≤ u X₀ + ⟪p, x - X₀⟫_ℝ + ρ} ≤ η := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hlam
  -- the constants of `cor2b:step1`
  obtain ⟨A, hA⟩ : ∃ A, A = ω (2 * R) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (2 * lam₂) ^ (1 / (n : ℝ)) * R ^ 2 / 2 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ 2 * lam₂) (1 / (n : ℝ))
    positivity
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = max B (lam₂ / 2 ^ (n + 2) + R ^ 2) := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := hC₂ ▸ le_max_of_le_left hB0
  obtain ⟨d₀, hd₀, hd₀1, hd₀δ⟩ := exists_pos_lt_mul_rpow_add_lt (n := n) C₂ 0 hδ one_pos
  rw [zero_mul, add_zero] at hd₀δ
  obtain ⟨M, hM⟩ : ∃ M, M = 2 * A + B + 2 * R * ((2 * A + B) / d₀) := ⟨_, rfl⟩
  obtain ⟨t, ht, htd, htδ⟩ := exists_pos_lt_mul_rpow_add_lt (n := n) C₂ (M / d₀) hδ hd₀
  by_contra hcon
  have key : ∀ k : ℕ, ∃ (Ω : Set (EuclideanSpace ℝ (Fin n)))
      (w G : EuclideanSpace ℝ (Fin n) → ℝ) (X Y : EuclideanSpace ℝ (Fin n)) (ε : ℝ),
      LargeSectionConfig R M d₀ δ (η / 4) t (C₂ * (t ^ (1 / 2 : ℝ) + t ^ (1 / (n : ℝ)))) lam₁ lam₂
        Ω w G X Y ε ∧ 0 ≤ ε ∧ ε ≤ 2 * (1 / ((k : ℝ) + 1)) := by
    intro k
    by_contra hk
    refine hcon ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
    intro Ω f u X₀ p hΩ_open _ hΩ_conv hΩR hf hfω hu_cont hu_conv hGE hLE hu_bd hX₀ henv hp ρ hρ
    by_contra hdiam
    have hosc : ∀ x ∈ frontier Ω, ∀ z ∈ frontier Ω, |f x - f z| ≤ A := fun x hx z hz => by
      have hnorm : ∀ y ∈ frontier Ω, ‖y‖ ≤ R := fun y hy =>
        mem_closedBall_zero_iff.1
          (closure_ball_subset_closedBall (closure_mono hΩR (frontier_subset_closure hy)))
      have hd : dist x z ≤ 2 * R := by
        rw [dist_eq_norm]
        linarith [norm_sub_le x z, hnorm x hx, hnorm z hz]
      rw [hA]
      exact (hfω x hx z hz).trans
        (hω_mono (mem_Ici.2 dist_nonneg) (mem_Ici.2 (by linarith)) hd)
    have hF : ∀ a : ℝ, (∀ z ∈ frontier Ω, a ≤ u z) → ∀ x ∈ Ω, a - B ≤ u x := by
      intro a ha x hx
      have := affine_sub_le_of_detHessianLE hΩ_open hΩR hu_cont hlam₂ hLE (p := 0) (a := a)
        (fun z hz => by simpa using ha z hz) x hx
      rw [hB]
      simpa using this
    obtain ⟨Y, hY⟩ := exists_largeSectionConfig_of_not_diam_le (lam₁ := lam₁) (t := t) hC₂0 hd₀ hd₀1
      hd₀δ htd hη hρ.1 hΩ_open hΩ_conv hΩR hf hosc hu_cont hu_conv hGE hLE hu_bd hX₀ henv hp hF
      (fun z hz hd => by
        rw [hC₂, hB]
        exact convexEnvelope_le_add_of_detHessianLE hΩ_open hΩ_conv hΩR hu_cont hlam₂ hLE
          hu_bd hz hd)
      hdiam
    rw [← hM] at hY
    exact hk ⟨Ω, _, _, X₀, Y, 2 * ρ, hY, by linarith [hρ.1], by linarith [hρ.2]⟩
  choose Ω w G X Y ε hcfg hε0 hε1 using key
  have hε : Tendsto ε atTop (𝓝 0) := by
    refine squeeze_zero hε0 hε1 ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  exact LargeSectionConfig.false_of_tendsto_zero hd₀ (by positivity) ht hlam₁ hlam htδ hcfg hε

end MongeAmpere

end
