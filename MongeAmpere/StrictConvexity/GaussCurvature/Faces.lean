/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.StrictConvexity.GaussCurvature.LocalGraph
public import MongeAmpere.Statements.StrictConvexity.ExtremePointsZeroSetEqEmpty
public import MongeAmpere.StrictConvexity.UniqueSupportingPlane
public import MongeAmpere.Viscosity.Basic
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Corollary 3 (a): faces are points and normals are unique

Steps 2 and 3 of Corollary 3 (`cor3:step2`, `cor3:step3`) and Lemma J (c) (`lem:J`).

Throughout, `Γ` is compact and convex with `B̄₁ ⊆ Γ ⊆ B̄ₙ`, `n ≥ 2`, and `Γ` has Gauss
curvature between `lam₁` and `lam₂` in the viscosity sense (`def:gauss`).

## Main results

* `face_eq_singleton`: Step 2, every supporting hyperplane meets `Γ` in a single point.
* `existsUnique_normal`: Step 3, every boundary point has exactly one outward unit normal.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- Inner products in the frame `(J, e)`: `⟪J a + b e, J y + t e⟫ = ⟪a, y⟫ + b t`. -/
theorem inner_frame {m : ℕ} {e : EuclideanSpace ℝ (Fin n)}
    {J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hJ : ∀ y, ⟪J y, e⟫ = 0) (a y : EuclideanSpace ℝ (Fin m)) (b t : ℝ) :
    ⟪J a + b • e, J y + t • e⟫ = ⟪a, y⟫ + b * t := by
  rw [inner_add_left, inner_add_right, inner_add_right, LinearIsometry.inner_map_map,
    real_inner_smul_right, hJ, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm (J y) e, hJ, real_inner_self_eq_norm_sq, he]
  ring

/-- `⟪ν, a x + b y - p⟫ = a ⟪ν, x - p⟫ + b ⟪ν, y - p⟫` when `a + b = 1`. -/
theorem inner_combo_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν x y p : E) {a b : ℝ} (hab : a + b = 1) :
    ⟪ν, a • x + b • y - p⟫ = a * ⟪ν, x - p⟫ + b * ⟪ν, y - p⟫ := by
  have e1 : a • x + b • y - p = a • (x - p) + b • (y - p) := by
    rw [smul_sub, smul_sub]
    have : p = a • p + b • p := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [this]
    abel
  rw [e1, inner_add_right, real_inner_smul_right, real_inner_smul_right]

variable {Γ : Set (EuclideanSpace ℝ (Fin n))} {lam₁ lam₂ : ℝ}

/-- The constant of Step 1 (`cor3:step1`): `lam₂' = lam₂ (1 + (2n)²)^((n+1)/2)`. -/
theorem upperConst_pos (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) :
    0 < lam₂ * (1 + (2 * (n : ℝ)) ^ 2) ^ (((n : ℝ) + 1) / 2) :=
  mul_pos (hlam₁.trans_le hlam) (Real.rpow_pos_of_pos (by positivity) _)

/-- **Step 2** (`cor3:step2`): every supporting hyperplane of `Γ` meets `Γ` in a single
point. -/
theorem face_eq_singleton (hn : 2 ≤ n) (hΓ_compact : IsCompact Γ) (hΓ_conv : Convex ℝ Γ)
    (hΓ_in : closedBall 0 1 ⊆ Γ) (hΓ_out : Γ ⊆ closedBall 0 n) (hlam₁ : 0 < lam₁)
    (hlam : lam₁ ≤ lam₂) (hΓ : HasGaussCurvatureBetween Γ lam₁ lam₂) :
    ∀ p ∈ Γ, ∀ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → (∀ x ∈ Γ, ⟪ν, x - p⟫ ≤ 0) →
      {x ∈ Γ | ⟪ν, x - p⟫ = 0} = {p} := by
  intro p hp ν hν hsupp
  have hΓc : IsClosed Γ := hΓ_compact.isClosed
  set F := {x ∈ Γ | ⟪ν, x - p⟫ = 0} with hF
  have hpF : p ∈ F := ⟨hp, by simp⟩
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hpF, fun q hq => ?_⟩
  by_contra hqp
  have hFc : IsCompact F :=
    hΓ_compact.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hFconv : Convex ℝ F := by
    intro x hx y hy a b ha hb hab
    refine ⟨hΓ_conv hx.1 hy.1 ha hb hab, ?_⟩
    rw [inner_combo_sub ν x y p hab, hx.2, hy.2]
    ring
  obtain ⟨ps, hps⟩ := hFc.extremePoints_nonempty ⟨p, hpF⟩
  have hpsF : ps ∈ F := hps.1
  obtain ⟨q', hq'F, hq'ne⟩ : ∃ q' ∈ F, q' ≠ ps := by
    by_cases h : q = ps
    · exact ⟨p, hpF, fun h' => hqp (h.trans h'.symm)⟩
    · exact ⟨q, hq, h⟩
  have hh1 : 1 ≤ ⟪ν, p⟫ := by
    have h := hsupp ν (hΓ_in (by rw [mem_closedBall_zero_iff, hν]))
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hν] at h
    linarith
  have hFinner : ∀ x ∈ F, ⟪ν, x⟫ = ⟪ν, p⟫ := fun x hx => by
    have h := hx.2
    rw [inner_sub_right] at h
    linarith
  set r := ‖ps‖ with hr
  have hr1 : 1 ≤ r := by
    have h1 := real_inner_le_norm ν ps
    rw [hν, one_mul, hFinner ps hpsF] at h1
    linarith
  have hr0 : 0 < r := by linarith
  set e := r⁻¹ • ps with he_def
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, norm_norm, ← hr, inv_mul_cancel₀ hr0.ne']
  have hpse : ps = r • e := by rw [he_def, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  set c := ⟪ν, e⟫ with hc_def
  have hrc : ⟪ν, p⟫ = r * c := by
    rw [← hFinner ps hpsF, hpse, real_inner_smul_right]
  have hc : 0 < c := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨J, hJ, hdec⟩ := exists_linearIsometry_orthogonal (m := n - 1) (by omega) he
  -- the face is the graph of `ψ_e` over its projection
  have hfh : ∀ y t, J y + t • e ∈ F → height Γ e J y = t := by
    intro y t hx
    refine le_antisymm (csSup_le ⟨t, hx.1⟩ fun s hs => ?_) (le_height he hJ hΓ_out hx.1)
    have h1 := hsupp _ hs
    have h2 := hx.2
    rw [inner_sub_right, inner_add_right, real_inner_smul_right] at h1 h2
    nlinarith
  obtain ⟨yν, hyν⟩ := hdec ν
  have hνJ : ∀ y, ⟪ν, J y⟫ = ⟪yν, y⟫ := fun y => by
    have h := inner_frame he hJ yν y ⟪e, ν⟫ 0
    rw [hyν, zero_smul, add_zero] at h
    rw [h]
    ring
  set Ω : Set (EuclideanSpace ℝ (Fin (n - 1))) := ball 0 (1 / 2) with hΩ
  set u : EuclideanSpace ℝ (Fin (n - 1)) → ℝ :=
    fun y => (fun y => -height Γ e J y) y - (⟪c⁻¹ • yν, y⟫ + -(⟪ν, p⟫ / c)) with hu
  have hu_eq : ∀ y, u y = -⟪ν, J y + height Γ e J y • e - p⟫ / c := by
    intro y
    simp only [hu]
    rw [inner_sub_right, inner_add_right, hνJ, real_inner_smul_right, real_inner_smul_left,
      ← hc_def]
    field_simp
    ring
  have hΩ1 : ∀ y ∈ Ω, ‖y‖ ≤ 1 := fun y hy => by
    rw [hΩ, mem_ball_zero_iff] at hy
    linarith
  have hu_nonneg : ∀ y ∈ Ω, 0 ≤ u y := fun y hy => by
    rw [hu_eq]
    exact div_nonneg (neg_nonneg.2 (hsupp _ (height_mem hΓc hΓ_in he hJ hΓ_out (hΩ1 y hy))))
      hc.le
  have hu_zero : ∀ y ∈ Ω, u y = 0 → J y + height Γ e J y • e ∈ F := fun y hy h0 => by
    refine ⟨height_mem hΓc hΓ_in he hJ hΓ_out (hΩ1 y hy), ?_⟩
    rw [hu_eq, div_eq_zero_iff, neg_eq_zero] at h0
    exact h0.resolve_right hc.ne'
  have hzero_u : ∀ y, J y + height Γ e J y • e ∈ F → u y = 0 := fun y h => by
    rw [hu_eq, h.2, neg_zero, zero_div]
  set Z := {y ∈ Ω | u y = 0} with hZdef
  have h0Ω : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ Ω := by
    rw [hΩ]
    exact mem_ball_self (by norm_num)
  have hps0 : J 0 + r • e ∈ F := by rw [map_zero, zero_add, ← hpse]; exact hpsF
  have hh0 : height Γ e J 0 = r := hfh 0 r hps0
  have h0Z : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ Z :=
    ⟨h0Ω, hzero_u 0 (by rw [hh0]; exact hps0)⟩
  -- on `Z`, `ψ_e` is affine
  have hZh : ∀ y ∈ Z, height Γ e J y = (⟪ν, p⟫ - ⟪yν, y⟫) / c := fun y hy => by
    have h := hFinner _ (hu_zero y hy.1 hy.2)
    rw [inner_add_right, hνJ, real_inner_smul_right, ← hc_def] at h
    field_simp
    linarith
  have hext : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ Z.extremePoints ℝ := by
    refine mem_extremePoints.2 ⟨h0Z, fun y₁ hy₁ y₂ hy₂ hseg => ?_⟩
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
    have hA₁ := hu_zero y₁ hy₁.1 hy₁.2
    have hA₂ := hu_zero y₂ hy₂.1 hy₂.2
    have hmid : ps ∈ openSegment ℝ (J y₁ + height Γ e J y₁ • e)
        (J y₂ + height Γ e J y₂ • e) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have hlin : a • (J y₁ + height Γ e J y₁ • e) + b • (J y₂ + height Γ e J y₂ • e) =
          J (a • y₁ + b • y₂) + (a * height Γ e J y₁ + b * height Γ e J y₂) • e := by
        rw [map_add, map_smul, map_smul, add_smul, mul_smul, mul_smul]
        simp only [smul_add]
        abel
      have hsum : a * height Γ e J y₁ + b * height Γ e J y₂ = r := by
        rw [hZh y₁ hy₁, hZh y₂ hy₂]
        have h1 : a * ⟪yν, y₁⟫ + b * ⟪yν, y₂⟫ = 0 := by
          rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
            inner_zero_right]
        rw [hrc]
        field_simp
        have hb' : b = 1 - a := by linarith
        subst hb'
        linarith
      rw [hlin, hcomb, hsum, map_zero, zero_add, hpse]
    obtain ⟨h₁, h₂⟩ := (mem_extremePoints.1 hps).2 _ hA₁ _ hA₂ hmid
    have key : ∀ y, J y + height Γ e J y • e = ps → y = 0 := fun y hy => by
      have h : J y = J 0 + (r - height Γ e J y) • e := by
        rw [map_zero, zero_add, sub_smul, ← hpse, ← hy]
        abel
      exact (eq_of_map_eq_add_smul he hJ h).1
    exact ⟨key y₁ h₁, key y₂ h₂⟩
  -- `Z` contains a point other than `0`
  set w := q' - ps with hw
  obtain ⟨yw, hyw⟩ := hdec w
  have hyw0 : yw ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_add] at hyw
    have h1 : ⟪ν, w⟫ = 0 := by rw [hw, inner_sub_right, hFinner q' hq'F, hFinner ps hpsF]; ring
    rw [← hyw, real_inner_smul_right, ← hc_def] at h1
    have h2 : ⟪e, w⟫ = 0 := (mul_eq_zero.1 h1).resolve_right hc.ne'
    rw [h2, zero_smul] at hyw
    exact hq'ne (sub_eq_zero.1 (hw ▸ hyw.symm))
  set s : ℝ := 1 / (4 * (‖yw‖ + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]
    nlinarith [norm_nonneg yw]
  have hsyw : s * ‖yw‖ < 1 / 2 := by
    rw [hs, div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg yw]
  have hxs : ps + s • w ∈ F :=
    hFconv.add_smul_mem hpsF (by rw [hw, add_sub_cancel]; exact hq'F) ⟨hs0.le, hs1⟩
  have hxs' : ps + s • w = J (s • yw) + (r + s * ⟪e, w⟫) • e := by
    conv_lhs => rw [hpse, ← hyw]
    rw [map_smul, smul_add, add_smul, smul_smul s]
    abel
  rw [hxs'] at hxs
  have hyZ : s • yw ∈ Z := by
    refine ⟨?_, hzero_u _ (by rw [hfh _ _ hxs]; exact hxs)⟩
    rw [hΩ, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le]
    exact hsyw
  have hsyw0 : s • yw ≠ 0 := smul_ne_zero hs0.ne' hyw0
  have hZ : ∀ x, Z ≠ {x} := fun x hx => by
    have h1 : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ ({x} : Set _) := hx ▸ h0Z
    have h2 : s • yw ∈ ({x} : Set _) := hx ▸ hyZ
    exact hsyw0 (h2.trans h1.symm)
  -- Theorem 1
  have : NeZero (n - 1) := ⟨by omega⟩
  have hv_conv : ConvexOn ℝ Ω (fun y => -height Γ e J y) :=
    (convexOn_neg_height hΓc hΓ_conv hΓ_in he hJ hΓ_out).subset
      (ball_subset_ball (by norm_num)) (convex_ball 0 _)
  have hu_conv : ConvexOn ℝ Ω u := convexOn_sub_inner_add_const hv_conv _ _
  have hGE : DetHessianGE Ω u lam₁ :=
    (detHessianGE_of_hasGaussCurvatureBetween hlam₁ hΓ he hJ).sub_affine _ _
  have hLE : DetHessianLE Ω u (lam₂ * (1 + (2 * (n : ℝ)) ^ 2) ^ (((n : ℝ) + 1) / 2)) :=
    (detHessianLE_of_hasGaussCurvatureBetween hΓc hΓ_conv hΓ_in hΓ_out (by positivity)
      (hlam₁.le.trans hlam) hΓ he hJ).sub_affine _ _
  have hthm := MongeAmpere.extremePoints_zeroSet_eq_empty isOpen_ball ⟨0, h0Ω⟩
    (convex_ball 0 _) hu_conv hu_nonneg hlam₁ (upperConst_pos hlam₁ hlam) hGE hLE hZ
  have hthm' : Z.extremePoints ℝ = ∅ := hthm
  rw [hthm'] at hext
  exact hext

/-- **Step 3** (`cor3:step3`): every boundary point of `Γ` has exactly one outward unit
normal. Lemma J (c) turns supporting hyperplanes at `q` into supporting affine functions of
`v_e` at `0` (`e = q / |q|`) and back; Step 2 makes `v_e` strictly convex at `0`, and
Corollary 1 makes its supporting affine function unique. -/
theorem existsUnique_normal (hn : 2 ≤ n) (hΓ_compact : IsCompact Γ) (hΓ_conv : Convex ℝ Γ)
    (hΓ_in : closedBall 0 1 ⊆ Γ) (hΓ_out : Γ ⊆ closedBall 0 n) (hlam₁ : 0 < lam₁)
    (hlam : lam₁ ≤ lam₂) (hΓ : HasGaussCurvatureBetween Γ lam₁ lam₂) :
    ∀ p ∈ frontier Γ, ∃! ν : EuclideanSpace ℝ (Fin n),
      ‖ν‖ = 1 ∧ ∀ x ∈ Γ, ⟪ν, x - p⟫ ≤ 0 := by
  intro q hq
  have hΓc : IsClosed Γ := hΓ_compact.isClosed
  have hqΓ : q ∈ Γ := hΓc.frontier_subset hq
  have hball : ball (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ interior Γ :=
    interior_maximal (ball_subset_closedBall.trans hΓ_in) isOpen_ball
  set r := ‖q‖ with hr
  have hr1 : 1 ≤ r := by
    by_contra h
    exact hq.2 (hball (mem_ball_zero_iff.2 (not_le.1 h)))
  have hr0 : 0 < r := by linarith
  obtain ⟨e, he_def⟩ : ∃ e : EuclideanSpace ℝ (Fin n), e = r⁻¹ • q := ⟨_, rfl⟩
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, norm_norm, ← hr, inv_mul_cancel₀ hr0.ne']
  have hqe : q = r • e := by rw [he_def, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  obtain ⟨J, hJ, hdec⟩ := exists_linearIsometry_orthogonal (m := n - 1) (by omega) he
  have hqJ : q = J 0 + r • e := by rw [map_zero, zero_add, hqe]
  have hh0 : height Γ e J 0 = r := by
    refine le_antisymm (csSup_le ⟨r, show J 0 + r • e ∈ Γ by rw [← hqJ]; exact hqΓ⟩ fun t ht => ?_)
      (le_height he hJ hΓ_out (by rw [← hqJ]; exact hqΓ))
    by_contra hlt
    rw [not_le] at hlt
    have ht0 : 0 < t := hr0.trans hlt
    have ht' : t • e ∈ Γ := by simpa using ht
    have hint := hΓ_conv.combo_interior_self_mem_interior
      (hball (mem_ball_self one_pos)) ht' (a := 1 - r / t) (b := r / t)
      (by rw [sub_pos, div_lt_one ht0]; exact hlt) (by positivity) (by ring)
    rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ ht0.ne', ← hqe] at hint
    exact hq.2 hint
  set Ω : Set (EuclideanSpace ℝ (Fin (n - 1))) := ball 0 (1 / 2) with hΩ
  set v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun y => -height Γ e J y with hv
  have hΩ1 : ∀ y ∈ Ω, ‖y‖ ≤ 1 := fun y hy => by
    rw [hΩ, mem_ball_zero_iff] at hy
    linarith
  have h0Ω : (0 : EuclideanSpace ℝ (Fin (n - 1))) ∈ Ω := by
    rw [hΩ]
    exact mem_ball_self (by norm_num)
  have hsub : ∀ (y : EuclideanSpace ℝ (Fin (n - 1))) (t : ℝ),
      J y + t • e - q = J y + (t - r) • e := fun y t => by
    rw [hqe, sub_smul]
    abel
  -- Lemma J (c), from supporting affine functions to supporting hyperplanes
  have hconv : ∀ P, IsSupportingAt Ω v 0 P → ∀ x ∈ Γ, ⟪e + J P, x - q⟫ ≤ 0 := by
    intro P hP x hx
    obtain ⟨yx, hyx⟩ := hdec x
    have hx' : x - q = J yx + (⟪e, x⟫ - r) • e := by rw [← hsub, hyx]
    set s : ℝ := 1 / (4 * (‖yx‖ + 1)) with hs
    have hs0 : 0 < s := by positivity
    have hs1 : s ≤ 1 := by
      rw [hs, div_le_one (by positivity)]
      nlinarith [norm_nonneg yx]
    have hsyx : s * ‖yx‖ < 1 / 2 := by
      rw [hs, div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg yx]
    have hxs : q + s • (x - q) ∈ Γ :=
      hΓ_conv.add_smul_mem hqΓ (by rw [add_sub_cancel]; exact hx) ⟨hs0.le, hs1⟩
    have hxs' : q + s • (x - q) = J (s • yx) + (r + s * (⟪e, x⟫ - r)) • e := by
      rw [hx', hqe, map_smul, smul_add, add_smul, smul_smul s]
      abel
    rw [hxs'] at hxs
    have h1 := le_height he hJ hΓ_out hxs
    have hmem : s • yx ∈ Ω := by
      rw [hΩ, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs0.le]
      exact hsyx
    have h2 := hP _ hmem
    simp only [hv, hh0, sub_zero, real_inner_smul_right] at h2
    have h3 : ⟪e + J P, x - q⟫ = ⟪P, yx⟫ + (⟪e, x⟫ - r) := by
      rw [hx']
      have := inner_frame he hJ P yx 1 (⟪e, x⟫ - r)
      rw [one_smul, add_comm (J P)] at this
      rw [this]
      ring
    rw [h3]
    nlinarith
  have hNe : ∀ P : EuclideanSpace ℝ (Fin (n - 1)), 0 < ‖e + J P‖ := fun P => by
    refine norm_pos_iff.2 fun h0 => ?_
    have h := inner_frame he hJ P 0 1 1
    rw [one_smul, map_zero, zero_add, inner_zero_right, add_comm (J P), h0,
      inner_zero_left] at h
    norm_num at h
  -- Lemma J (c), from supporting hyperplanes to supporting affine functions
  have hnormal : ∀ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → (∀ x ∈ Γ, ⟪ν, x - q⟫ ≤ 0) →
      ∃ c : ℝ, 0 < c ∧ ∃ P, IsSupportingAt Ω v 0 P ∧ ν = c • (e + J P) := by
    intro ν hν hsupp
    obtain ⟨yν, hyν⟩ := hdec ν
    set c := ⟪e, ν⟫ with hc_def
    have hc : 0 < c := by
      have h := hsupp ν (hΓ_in (by rw [mem_closedBall_zero_iff, hν]))
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hν, hqe, real_inner_smul_right,
        real_inner_comm, ← hc_def] at h
      nlinarith
    refine ⟨c, hc, c⁻¹ • yν, fun y hy => ?_, ?_⟩
    · have h := hsupp _ (height_mem hΓc hΓ_in he hJ hΓ_out (hΩ1 y hy))
      rw [hsub, ← hyν, inner_frame he hJ] at h
      change -height Γ e J 0 + ⟪c⁻¹ • yν, y - 0⟫ ≤ -height Γ e J y
      rw [hh0, sub_zero, real_inner_smul_left]
      have h4 : c⁻¹ * ⟪yν, y⟫ ≤ r - height Γ e J y := by
        rw [inv_mul_eq_div, div_le_iff₀ hc]
        nlinarith
      linarith
    · rw [smul_add, map_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul, add_comm, hyν]
  -- strict convexity of `v_e` at `0` (Step 2)
  have hstrict : StrictConvexAt Ω v 0 := by
    intro P hP
    ext y
    constructor
    · rintro ⟨hyΩ, hyeq⟩
      have hxΓ := height_mem hΓc hΓ_in he hJ hΓ_out (hΩ1 y hyΩ)
      have hN := hNe P
      have hsupp : ∀ x ∈ Γ, ⟪‖e + J P‖⁻¹ • (e + J P), x - q⟫ ≤ 0 := fun x hx => by
        rw [real_inner_smul_left]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hN.le) (hconv P hP x hx)
      have hface := face_eq_singleton hn hΓ_compact hΓ_conv hΓ_in hΓ_out hlam₁ hlam hΓ q hqΓ
        _ (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne']) hsupp
      have hmem : J y + height Γ e J y • e ∈
          {x ∈ Γ | ⟪‖e + J P‖⁻¹ • (e + J P), x - q⟫ = 0} := by
        refine ⟨hxΓ, ?_⟩
        rw [real_inner_smul_left, hsub]
        have h := inner_frame he hJ P y 1 (height Γ e J y - r)
        rw [one_smul, add_comm (J P)] at h
        rw [h]
        have hyeq' : -height Γ e J y = -height Γ e J 0 + ⟪P, y - 0⟫ := hyeq
        rw [hh0, sub_zero] at hyeq'
        rw [mul_eq_zero]
        right
        linarith
      rw [hface] at hmem
      have h := hmem.symm
      rw [hqJ] at h
      have h' : J y = J 0 + (r - height Γ e J y) • e := by
        rw [sub_smul, ← add_sub_assoc, h]
        abel
      exact (eq_of_map_eq_add_smul he hJ h').1
    · rintro rfl
      exact ⟨h0Ω, by simp⟩
  -- Corollary 1
  have : NeZero (n - 1) := ⟨by omega⟩
  have hv_conv : ConvexOn ℝ Ω v :=
    (convexOn_neg_height hΓc hΓ_conv hΓ_in he hJ hΓ_out).subset
      (ball_subset_ball (by norm_num)) (convex_ball 0 _)
  have hGE : DetHessianGE Ω v lam₁ := detHessianGE_of_hasGaussCurvatureBetween hlam₁ hΓ he hJ
  have hLE : DetHessianLE Ω v (lam₂ * (1 + (2 * (n : ℝ)) ^ 2) ^ (((n : ℝ) + 1) / 2)) :=
    detHessianLE_of_hasGaussCurvatureBetween hΓc hΓ_conv hΓ_in hΓ_out (by positivity)
      (hlam₁.le.trans hlam) hΓ he hJ
  obtain ⟨P₀, hP₀, huniq⟩ :=
    (MongeAmpere.existsUnique_isSupportingAt_and_contDiffOn_of_strictConvexAt isOpen_ball
      hv_conv hlam₁ (upperConst_pos hlam₁ hlam) hGE hLE).1 0 h0Ω hstrict
  have hN₀ := hNe P₀
  refine ⟨‖e + J P₀‖⁻¹ • (e + J P₀),
    ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN₀.ne'], fun x hx => by
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hN₀.le) (hconv P₀ hP₀ x hx)⟩, ?_⟩
  rintro ν ⟨hν, hsupp⟩
  obtain ⟨c, hc, P, hP, rfl⟩ := hnormal ν hν hsupp
  rw [huniq P hP] at hν ⊢
  rw [norm_smul, Real.norm_of_nonneg hc.le] at hν
  have hc' : c = ‖e + J P₀‖⁻¹ := by
    exact eq_inv_of_mul_eq_one_left hν
  rw [hc']

end MongeAmpere

end
