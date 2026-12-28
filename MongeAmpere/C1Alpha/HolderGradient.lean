/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorC1Alpha.ExistsSectionConeHalfLeMul
public import MongeAmpere.C1Alpha.DyadicSectionIteration
public import MongeAmpere.Statements.InteriorC1Alpha.HasSectionDoubling
import MongeAmpere.Convex.AffineNormalization
import MongeAmpere.C1Alpha.AffineSectionTransport
import MongeAmpere.C1Alpha.LimitContactCap
import MongeAmpere.AlexandrovMeasure.SupportingSlope

/-!
# Quantitative bounds from small sections

A ball inside a tilted section gives a quantitative bound on the change of
any supporting slope between its center and the concentric half ball.
-/

public section

namespace MongeAmpere

open Set
open scoped InnerProductSpace NNReal

variable {n : ℕ} {D : Set (Space n)} {u : Space n → ℝ}

/-- The slope test in the quantitative regularity argument. -/
theorem norm_sub_support_le_of_section_ball {x y p q : Space n} {R t : ℝ}
    (hR : 0 < R) (ht : 0 < t) (hy : dist y x ≤ R / 2)
    (hball : Metric.closedBall x R ⊆ D)
    (hp : ∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z)
    (hq : ∀ z ∈ D, u y + ⟪q, z - y⟫_ℝ ≤ u z)
    (hsection : ∀ z ∈ Metric.closedBall x R, u z - u x - ⟪p, z - x⟫_ℝ ≤ t) :
    ‖q - p‖ ≤ 2 * t / R := by
  let w : Space n → ℝ := fun z ↦ u z - u x - ⟪p, z - x⟫_ℝ
  have hsmall : Metric.closedBall y (R / 2) ⊆ Metric.closedBall x R := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    linarith [dist_triangle z y x]
  have hyD : y ∈ D := hball (Metric.mem_closedBall.mpr (by linarith))
  have hwy : 0 ≤ w y := by dsimp [w]; linarith [hp y hyD]
  have hupper : ∀ z ∈ Metric.closedBall y (R / 2), w z - w y ≤ t := by
    intro z hz
    exact (sub_le_self _ hwy).trans (hsection z (hsmall hz))
  have hsupport : ∀ z ∈ D, w y + ⟪q - p, z - y⟫_ℝ ≤ w z := by
    intro z hz
    dsimp only [w]
    simp only [inner_sub_left, inner_sub_right]
    have hqz := hq z hz
    rw [inner_sub_right] at hqz
    linarith
  have h := norm_support_le_div_of_closedBall (half_pos hR) ht.le
    (hsmall.trans hball) hupper hsupport
  rwa [div_div_eq_mul_div, mul_comm t] at h

private theorem gauge_image_linearEquiv (B : Space n ≃L[ℝ] Space n)
    (S : Set (Space n)) (v : Space n) : gauge (B '' S) (B v) = gauge S v := by
  rw [gauge_def', gauge_def']
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hr, w, hw, heq⟩
    refine ⟨hr, ?_⟩
    rw [← map_smul] at heq
    exact B.injective heq ▸ hw
  · rintro ⟨hr, hv⟩
    exact ⟨hr, r⁻¹ • v, hv, map_smul B _ _⟩

private theorem normalize_cone_halving [NeZero n] {A γ t : ℝ} {x : Space n}
    (hγ : ∀ (S : Set (Space n)) (v : Space n → ℝ) (x₀ : Space n),
      IsOpen S → Convex ℝ S → Metric.ball 0 1 ⊆ S → S ⊆ Metric.ball 0 (n : ℝ) →
      ConvexOn ℝ (closure S) v → ContinuousOn v (closure S) →
      Set.EqOn v (fun _ ↦ 1) (frontier S) →
      x₀ ∈ S → v x₀ = 0 → (∀ z ∈ closure S, 0 ≤ v z) →
      HasSectionDoubling S v A →
      ∀ w, sectionCone S v x₀ (1 / 2) w ≤ γ * sectionCone S v x₀ 1 w)
    (hD : IsOpen D) (hu : ConvexOn ℝ D u) (hP : HasSectionDoubling D u A)
    (hx : x ∈ D) (hux : u x = 0) (hu₀ : ∀ z ∈ D, 0 ≤ u z) (ht : 0 < t)
    (hK : IsCompact (closure {z ∈ D | u z < t}))
    (hcl : closure {z ∈ D | u z < t} ⊆ D)
    (hle : ∀ z ∈ closure {z ∈ D | u z < t}, u z ≤ t)
    (w : Space n) :
    sectionCone D u x (t / 2) w ≤ γ * sectionCone D u x t w := by
  let S := {z ∈ D | u z < t}
  have hxS : x ∈ S := ⟨hx, hux ▸ ht⟩
  have hSopen : IsOpen S := (hu.continuousOn hD).isOpen_inter_preimage hD isOpen_Iio
  have hSconv : Convex ℝ S := hu.convex_lt t
  have hSint : interior (closure S) = S := by
    have hne : (interior S).Nonempty := by rw [hSopen.interior_eq]; exact ⟨x, hxS⟩
    rw [hSconv.interior_closure_eq_interior_of_nonempty_interior hne, hSopen.interior_eq]
  obtain ⟨B, b, hinner, houter⟩ :
      ∃ (B : Space n ≃L[ℝ] Space n) (b : Space n),
        Metric.ball 0 1 ⊆ (fun z ↦ B z + b) '' closure S ∧
        (fun z ↦ B z + b) '' closure S ⊆ Metric.closedBall 0 (n : ℝ) :=
    MongeAmpere.exists_affine_normalization hK hSconv.closure (hSint.symm ▸ ⟨x, hxS⟩)
  let T := sectionAffineHomeomorph B b
  let S' := T '' S
  have hS'open : IsOpen S' := T.isOpenMap _ hSopen
  have hS'conv : Convex ℝ S' := MongeAmpere.convex_image_equiv_add_const B b hSconv
  have hInt : interior (T '' closure S) = S' := by
    rw [← T.image_interior, hSint]
  have hinner' : Metric.ball 0 1 ⊆ S' :=
    hInt ▸ interior_maximal hinner Metric.isOpen_ball
  have houter' : S' ⊆ Metric.ball 0 (n : ℝ) := by
    rw [← hInt, ← interior_closedBall' (0 : Space n) (n : ℝ)]
    exact interior_mono houter
  let v : Space n → ℝ := fun y ↦ t⁻¹ * u (T.symm y)
  let invAffine : Space n →ᵃ[ℝ] Space n :=
    B.symm.toLinearEquiv.toLinearMap.toAffineMap.comp
      (AffineMap.id ℝ (Space n) - AffineMap.const ℝ (Space n) b)
  have h_inv (y : Space n) : invAffine y = T.symm y := by simp [invAffine, T]
  have h_pre : invAffine ⁻¹' closure S = closure S' := by
    ext y
    change y ∈ invAffine ⁻¹' closure S ↔ y ∈ closure (T '' S)
    rw [← T.image_closure]
    change invAffine y ∈ closure S ↔ y ∈ T '' closure S
    rw [h_inv, T.image_eq_preimage_symm]
    rfl
  have hvconv : ConvexOn ℝ (closure S') v := by
    rw [← h_pre]
    simpa only [v, h_inv, Function.comp_apply, smul_eq_mul] using
      (((hu.subset hcl hSconv.closure).comp_affineMap invAffine).smul
        (inv_nonneg.mpr ht.le))
  have hmaps : MapsTo T.symm (closure S') (closure S) := by
    intro y hy
    rw [← h_pre] at hy
    change invAffine y ∈ closure S at hy
    rwa [h_inv] at hy
  have hvcont : ContinuousOn v (closure S') :=
    continuousOn_const.mul
      (((hu.continuousOn hD).mono hcl).comp T.symm.continuous.continuousOn hmaps)
  have hvT (z : Space n) : v (T z) = t⁻¹ * u z := by simp [v]
  have hfront : Set.EqOn v (fun _ ↦ 1) (frontier S') := by
    intro y hy
    change y ∈ frontier (T '' S) at hy
    rw [← T.image_frontier] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have hzcl := frontier_subset_closure hz
    have hzt : u z = t := by
      apply le_antisymm (hle z hzcl)
      apply le_of_not_gt
      intro hlt
      have hzS : z ∈ S := ⟨hcl hzcl, hlt⟩
      rw [frontier, hSopen.interior_eq] at hz
      exact hz.2 hzS
    simp [hvT, hzt, ht.ne']
  have hx' : T x ∈ S' := mem_image_of_mem T hxS
  have hvx : v (T x) = 0 := by simp [hvT, hux]
  have hv₀ : ∀ y ∈ closure S', 0 ≤ v y :=
    fun y hy ↦ mul_nonneg (inv_nonneg.mpr ht.le) (hu₀ _ (hcl (hmaps hy)))
  have hvP : HasSectionDoubling S' v A := by
    have hSD : S ⊆ D := subset_closure.trans hcl
    change HasSectionDoubling ((fun z ↦ B z + b) '' S)
      (fun y ↦ t⁻¹ * u (B.symm (y - b))) A
    exact (hP.restrict hD hu hSopen hSD).affine_transport hSopen (hu.subset hSD hSconv)
      B b (inv_pos.mpr ht)
  have himage (a : ℝ) (ha : a ≤ 1) :
      {y ∈ S' | v y < a} = T '' {z ∈ D | u z < t * a} := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hv⟩
      refine ⟨z, ⟨hz.1, ?_⟩, rfl⟩
      rw [hvT, ← div_eq_inv_mul] at hv
      exact (div_lt_iff₀ ht).mp hv |>.trans_eq (mul_comm a t)
    · rintro ⟨z, ⟨hz, hva⟩, rfl⟩
      refine ⟨mem_image_of_mem T ⟨hz, hva.trans_le ?_⟩, ?_⟩
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left ha ht.le
      · rw [hvT, ← div_eq_inv_mul]
        exact (div_lt_iff₀ ht).mpr (hva.trans_eq (mul_comm t a))
  have hcone (a : ℝ) (ha : a ≤ 1) :
      sectionCone D u x (t * a) w = t * sectionCone S' v (T x) a (B w) := by
    have heqImg : (fun y ↦ y - T x) '' {y ∈ S' | v y < a} =
        B '' ((fun z ↦ z - x) '' {z ∈ D | u z < t * a}) := by
      rw [himage a ha, image_image, image_image]
      congr 1
      funext z
      simp [T, map_sub]
    unfold sectionCone
    rw [heqImg, gauge_image_linearEquiv]
    ring
  have hh := hγ S' v (T x) hS'open hS'conv hinner' houter' hvconv hvcont hfront
    hx' hvx hv₀ hvP (B w)
  rw [show t / 2 = t * (1 / 2) by ring, hcone _ (by norm_num),
    show sectionCone D u x t w = sectionCone D u x (t * 1) w by rw [mul_one],
    hcone _ le_rfl, mul_left_comm γ t]
  exact mul_le_mul_of_nonneg_left hh ht.le

/-- The analytic and affine-normalization parts of the regularity argument,
conditional on uniform cone improvement on John-normalized sections. -/
theorem quantitative_holder_gradient_of_normalized_cone_improvement {n : ℕ} [NeZero n]
    {A : ℝ}
    (hImprovement : ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ (S : Set (Space n)) (v : Space n → ℝ) (x₀ : Space n),
        IsOpen S → Convex ℝ S → Metric.ball 0 1 ⊆ S → S ⊆ Metric.ball 0 (n : ℝ) →
        ConvexOn ℝ (closure S) v → ContinuousOn v (closure S) →
        Set.EqOn v (fun _ ↦ 1) (frontier S) →
        x₀ ∈ S → v x₀ = 0 → (∀ z ∈ closure S, 0 ≤ v z) →
        HasSectionDoubling S v A →
        ∀ w, sectionCone S v x₀ (1 / 2) w ≤ γ * sectionCone S v x₀ 1 w) :
    ∃ γ : ℝ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) < γ ∧ γ < 1 ∧
      let a := -Real.log γ / Real.log 2
      let β := a / (1 - a)
      0 < β ∧
      ∀ (r t₀ : ℝ) (L : ℝ≥0), 0 < r → 0 < t₀ → 1 ≤ L →
        let ρ := min (r / 2) (t₀ / (4 * (L : ℝ)))
        let R₀ := ρ / 2
        let C₀ := t₀ / ρ
        let Cnear := 4 * C₀ * ((2 : ℝ) ^ (2 - a) / R₀) ^ β
        let C := max Cnear (2 * (L : ℝ) * (2 / R₀) ^ β)
        ∀ (D K : Set (Space n)) (u : Space n → ℝ),
          IsOpen D → D.Nonempty → StrictConvexOn ℝ D u →
          HasSectionDoubling D u A → IsCompact K → K ⊆ D →
          (∀ x ∈ K, Metric.closedBall x (2 * r) ⊆ D) →
          (∀ x ∈ K, LipschitzOnWith L u (Metric.closedBall x r)) →
          (∀ x ∈ K, ∀ p : Space n,
            (∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) →
            ∀ y ∈ Metric.sphere x r, t₀ < u y - u x - ⟪p, y - x⟫_ℝ) →
          (∀ x ∈ K, DifferentiableAt ℝ u x) ∧
          (∀ x ∈ K, ∀ y ∈ K, ‖gradient u y - gradient u x‖ ≤ C * dist y x ^ β) ∧
          (∀ x ∈ K, ∀ y, dist y x ≤ R₀ / 2 →
            |u y - u x - ⟪gradient u x, y - x⟫_ℝ| ≤ Cnear * dist y x ^ (1 + β)) := by
  obtain ⟨γ₀, _, hγ₁, hcone⟩ := hImprovement
  let γmin : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hγmin : γmin < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hmax : max γ₀ γmin < 1 := max_lt hγ₁ hγmin
  let γ : ℝ := (max γ₀ γmin + 1) / 2
  have hγ : γ < 1 := by dsimp [γ]; linarith
  have hγgt : max γ₀ γmin < γ := by dsimp [γ]; linarith
  have hγmin' : γmin < γ := (le_max_right γ₀ γmin).trans_lt hγgt
  have hγ₀γ : γ₀ ≤ γ := (le_max_left γ₀ γmin).trans hγgt.le
  let a := -Real.log γ / Real.log 2
  have ⟨ha, ha₁, hγeq⟩ := cone_factor_eq_dyadic_decay hγmin' hγ
  refine ⟨γ, hγmin', hγ, div_pos ha (sub_pos.mpr ha₁), ?_⟩
  intro r t₀ L hr ht₀ hL ρ R₀ C₀ _ _ D K u hD _ huc hP _ hKD hB hlip hgap
  have hu := huc.convexOn
  have hL₀ : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hρ : 0 < ρ := lt_min (half_pos hr) (div_pos ht₀ (by positivity))
  have hR₀ : 0 < R₀ := half_pos hρ
  have hC₀ : 0 ≤ C₀ := (div_pos ht₀ hρ).le
  have hB₀ (x : Space n) (hx : x ∈ K) : Metric.closedBall x r ⊆ D :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans (hB x hx)
  have hρle : ρ ≤ r / 2 := min_le_left _ _
  have hsmallBall (x : Space n) (hx : x ∈ K) : Metric.closedBall x (R₀ / 2) ⊆ D :=
    (Metric.closedBall_subset_closedBall (by dsimp [R₀]; linarith)).trans (hB₀ x hx)
  refine holder_gradient_of_dyadic_support_bounds (u := u) (a := a) (R₀ := R₀)
    (C₀ := C₀) (L := (L : ℝ)) ha ha₁ hR₀ hC₀ hKD
    (fun x hx ↦ exists_supportingSlope hD hu hx) hsmallBall
    (fun x hx p hp ↦ norm_support_le_of_lipschitzOn_closedBall hr
      (hB₀ x hx) (hlip x hx) hp) ?_
  intro x hx p hp k y q hy hq
  let ℓ := capHeightAffine p x (u x)
  let w : Space n → ℝ := fun z ↦ u z - ℓ z
  have hℓ (z : Space n) : ℓ z = u x + ⟪p, z - x⟫_ℝ := by
    rw [show ℓ = capHeightAffine p x (u x) from rfl, capHeightAffine_apply,
      MongeAmpere.capHeight_apply, add_comm]
  have hw (z : Space n) : w z = u z - u x - ⟪p, z - x⟫_ℝ := by
    rw [show w z = u z - ℓ z from rfl, hℓ]
    ring
  have hwc : ConvexOn ℝ D w := convexOn_sub_affineMap hu ℓ
  have hwP : HasSectionDoubling D w A := hP.sub_affine ℓ
  have hw₀ : ∀ z ∈ D, 0 ≤ w z := by
    intro z hz
    rw [hw]
    linarith [hp z hz]
  have hwx : w x = 0 := by simp [hw]
  have hstart : Metric.ball x ρ ⊆ {z ∈ D | w z < t₀} := by
    simpa only [hw] using ball_subset_initial_tiltSection hr ht₀ hL₀
      (hB₀ x hx) (hlip x hx) hp
  have hstep (j : ℕ) (v : Space n) :
      sectionCone D w x (t₀ / (2 : ℝ) ^ (j + 1)) v ≤
        (2 : ℝ) ^ (-a) * sectionCone D w x (t₀ / (2 : ℝ) ^ j) v := by
    let t := t₀ / (2 : ℝ) ^ j
    have ht : 0 < t := by dsimp [t]; positivity
    have ht_le : t ≤ t₀ := div_le_self ht₀.le (one_le_pow₀ (by norm_num))
    have hcut : IsCompact (closure {z ∈ D | w z < t}) ∧
        closure {z ∈ D | w z < t} ⊆ Metric.ball x r ∧
        ∀ z ∈ closure {z ∈ D | w z < t}, w z ≤ t := by
      exact closure_section_subset_ball hD hwc (AffineMap.const ℝ (Space n) t)
        (P := x) (X := x) (hB₀ x hx) (Metric.mem_ball_self hr) (by simpa [hwx] using ht)
        (fun z hz ↦ ht_le.trans_lt (by simpa only [hw] using hgap x hx p hp z hz))
    have hhalf : t₀ / (2 : ℝ) ^ (j + 1) = t / 2 := by
      dsimp [t]
      rw [pow_succ]
      ring
    rw [hhalf]
    calc
      _ ≤ γ₀ * sectionCone D w x t v :=
        normalize_cone_halving hcone hD hwc hwP (hKD hx) hwx hw₀ ht hcut.1
          (hcut.2.1.trans (Metric.ball_subset_closedBall.trans (hB₀ x hx))) hcut.2.2 v
      _ ≤ γ * sectionCone D w x t v :=
        mul_le_mul_of_nonneg_right hγ₀γ (mul_nonneg ht.le (gauge_nonneg _))
      _ = _ := by rw [hγeq]
  have hclose := closedBall_subset_dyadicSection_of_cone_decrease hD hwc
    (hwc.continuousOn hD) (hKD hx) hwx ht₀ hρ hstart hstep k
  have hcloseD : Metric.closedBall x (R₀ * ((2 : ℝ) ^ (-(1 - a))) ^ k) ⊆ D :=
    fun _ hz ↦ (hclose hz).1
  have hsection : ∀ z ∈ Metric.closedBall x (R₀ * ((2 : ℝ) ^ (-(1 - a))) ^ k),
      u z - u x - ⟪p, z - x⟫_ℝ ≤ t₀ / (2 : ℝ) ^ k := by
    intro z hz
    rw [← hw]
    exact (hclose hz).2.le
  have hbound := norm_sub_support_le_of_section_ball
    (mul_pos hR₀ (pow_pos (Real.rpow_pos_of_pos (by norm_num) _) _))
    (div_pos ht₀ (by positivity)) hy hcloseD hp hq hsection
  rw [dyadic_height_div_radius a t₀ hρ k] at hbound
  exact hbound

end MongeAmpere

namespace MongeAmpere

open Set
open scoped InnerProductSpace NNReal

/-- Source node `srp:thm:2`, assembled from the cone-halving lemma `srp:lem:2`:
the hypothesis `hLemma2` is the statement of that lemma, and the conclusion is
the quantitative interior `C^{1,β}` estimate with its explicit constants. -/
theorem quantitative_holder_gradient_of_sectionCone_half_lt {n : ℕ} [NeZero n]
    {A : ℝ} (hA : 1 ≤ A)
    (hLemma2 : ∀ {A : ℝ}, 1 ≤ A →
      ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
        ∀ (S : Set (Space n)) (u : Space n → ℝ) (x₀ : Space n),
          IsOpen S → Convex ℝ S → Metric.ball 0 1 ⊆ S → S ⊆ Metric.ball 0 (n : ℝ) →
          ConvexOn ℝ (closure S) u → ContinuousOn u (closure S) →
          Set.EqOn u (fun _ ↦ 1) (frontier S) →
          x₀ ∈ S → u x₀ = 0 → (∀ x ∈ closure S, 0 ≤ u x) →
          HasSectionDoubling S u A →
          ∀ w, sectionCone S u x₀ (1 / 2) w ≤ γ * sectionCone S u x₀ 1 w ∧
            (w ≠ 0 → sectionCone S u x₀ (1 / 2) w < γ * sectionCone S u x₀ 1 w)) :
    ∃ γ : ℝ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) < γ ∧ γ < 1 ∧
      let a := -Real.log γ / Real.log 2
      let β := a / (1 - a)
      0 < β ∧
      ∀ (r t₀ : ℝ) (L : ℝ≥0), 0 < r → 0 < t₀ → 1 ≤ L →
        let ρ := min (r / 2) (t₀ / (4 * (L : ℝ)))
        let R₀ := ρ / 2
        let C₀ := t₀ / ρ
        let Cnear := 4 * C₀ * ((2 : ℝ) ^ (2 - a) / R₀) ^ β
        let C := max Cnear (2 * (L : ℝ) * (2 / R₀) ^ β)
        ∀ (D K : Set (Space n)) (u : Space n → ℝ),
          IsOpen D → D.Nonempty → StrictConvexOn ℝ D u →
          HasSectionDoubling D u A → IsCompact K → K ⊆ D →
          (∀ x ∈ K, Metric.closedBall x (2 * r) ⊆ D) →
          (∀ x ∈ K, LipschitzOnWith L u (Metric.closedBall x r)) →
          (∀ x ∈ K, ∀ p : Space n,
            (∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) →
            ∀ y ∈ Metric.sphere x r, t₀ < u y - u x - ⟪p, y - x⟫_ℝ) →
          (∀ x ∈ K, DifferentiableAt ℝ u x) ∧
          (∀ x ∈ K, ∀ y ∈ K, ‖gradient u y - gradient u x‖ ≤ C * dist y x ^ β) ∧
          (∀ x ∈ K, ∀ y, dist y x ≤ R₀ / 2 →
            |u y - u x - ⟪gradient u x, y - x⟫_ℝ| ≤ Cnear * dist y x ^ (1 + β)) := by
  obtain ⟨γ, hγ₀, hγ₁, h⟩ := hLemma2 hA
  exact quantitative_holder_gradient_of_normalized_cone_improvement
    ⟨γ, hγ₀, hγ₁, fun S v x₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ w ↦
      (h S v x₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ w).1⟩

end MongeAmpere

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-- Source node `srp:thm:2`, proved at the exact public statement. -/
theorem Proofs.exists_holder_gradient_bound_of_hasSectionDoubling {n : ℕ} [NeZero n]
    {A : ℝ} (hA : 1 ≤ A) :
    ∃ γ : ℝ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) < γ ∧ γ < 1 ∧
      let a := -Real.log γ / Real.log 2
      let β := a / (1 - a)
      0 < β ∧
      ∀ (r t₀ : ℝ) (L : ℝ≥0), 0 < r → 0 < t₀ → 1 ≤ L →
        let ρ := min (r / 2) (t₀ / (4 * (L : ℝ)))
        let R₀ := ρ / 2
        let C₀ := t₀ / ρ
        let Cnear := 4 * C₀ * ((2 : ℝ) ^ (2 - a) / R₀) ^ β
        let C := max Cnear (2 * (L : ℝ) * (2 / R₀) ^ β)
        ∀ (D K : Set (Space n)) (u : Space n → ℝ),
          IsOpen D → D.Nonempty → StrictConvexOn ℝ D u →
          HasSectionDoubling D u A → IsCompact K → K ⊆ D →
          (∀ x ∈ K, Metric.closedBall x (2 * r) ⊆ D) →
          (∀ x ∈ K, LipschitzOnWith L u (Metric.closedBall x r)) →
          (∀ x ∈ K, ∀ p : Space n,
            (∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) →
            ∀ y ∈ Metric.sphere x r, t₀ < u y - u x - ⟪p, y - x⟫_ℝ) →
          (∀ x ∈ K, DifferentiableAt ℝ u x) ∧
          (∀ x ∈ K, ∀ y ∈ K, ‖gradient u y - gradient u x‖ ≤ C * dist y x ^ β) ∧
          (∀ x ∈ K, ∀ y, dist y x ≤ R₀ / 2 →
            |u y - u x - ⟪gradient u x, y - x⟫_ℝ| ≤ Cnear * dist y x ^ (1 + β)) :=
  quantitative_holder_gradient_of_sectionCone_half_lt hA
    (fun hA ↦ MongeAmpere.exists_sectionCone_half_le_mul hA)

end MongeAmpere
