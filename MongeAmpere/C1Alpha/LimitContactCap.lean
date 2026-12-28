/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.StrictConvexity.CapConstruction
public import MongeAmpere.C1Alpha.SectionInvariance

/-!
# Caps for locally uniform limits

A strict inequality on the sphere keeps the full affine section of an
approximant inside the test ball.
-/

public section

namespace MongeAmpere

open Filter Metric Set
open scoped InnerProductSpace Topology

variable {n : ℕ} {D : Set (Space n)} {u : Space n → ℝ}

noncomputable def capHeightAffine (ν e : Space n) (s : ℝ) : Space n →ᵃ[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ (Space n) ν).toLinearMap.toAffineMap +
    AffineMap.const ℝ (Space n) (s - ⟪ν, e⟫_ℝ)

@[simp]
theorem capHeightAffine_apply (ν e : Space n) (s : ℝ) (x : Space n) :
    capHeightAffine ν e s x = MongeAmpere.capHeight ν e s x := by
  change ⟪ν, x⟫_ℝ + (s - ⟪ν, e⟫_ℝ) = ⟪ν, x - e⟫_ℝ + s
  rw [inner_sub_right]
  ring

/-- A section through a point inside a test ball has compact closure inside
the ball if the convex function exceeds the cutting affine function on the sphere. -/
theorem closure_section_subset_ball (hD : IsOpen D) (hu : ConvexOn ℝ D u)
    (ℓ : Space n →ᵃ[ℝ] ℝ) {P X : Space n} {r : ℝ}
    (hball : closedBall P r ⊆ D) (hX : X ∈ ball P r) (hx : u X < ℓ X)
    (hsphere : ∀ z ∈ sphere P r, ℓ z < u z) :
    let S := {x ∈ D | u x < ℓ x}
    IsCompact (closure S) ∧ closure S ⊆ ball P r ∧
      ∀ z ∈ closure S, u z ≤ ℓ z := by
  let S := {x ∈ D | u x < ℓ x}
  change IsCompact (closure S) ∧ closure S ⊆ ball P r ∧ ∀ z ∈ closure S, u z ≤ ℓ z
  have hconv : Convex ℝ S := by
    simpa only [S, sub_lt_zero] using (convexOn_sub_affineMap hu ℓ).convex_lt 0
  have hXS : X ∈ S := ⟨hball (ball_subset_closedBall hX), hx⟩
  have hsub : S ⊆ ball P r := by
    intro z hz
    by_contra hNot
    have hzdist : r ≤ dist z P := le_of_not_gt hNot
    obtain ⟨t, _, hw, hdist⟩ := MongeAmpere.exists_add_smul_mem_dist_eq hconv hXS hz hX hzdist
    exact (not_lt_of_ge (hsphere _ (mem_sphere.mpr hdist)).le) hw.2
  have hclosed : closure S ⊆ closedBall P r :=
    closure_minimal (hsub.trans ball_subset_closedBall) isClosed_closedBall
  let T := closedBall P r ∩ {z | u z - ℓ z ∈ Iic (0 : ℝ)}
  have hTclosed : IsClosed T := by
    have hcont := ((hu.continuousOn hD).mono hball).sub
      ℓ.continuous_of_finiteDimensional.continuousOn
    exact hcont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
  have hT : closure S ⊆ T := closure_minimal
    (fun z hz ↦ ⟨ball_subset_closedBall (hsub hz), (sub_lt_zero.mpr hz.2).le⟩) hTclosed
  refine ⟨(isCompact_closedBall P r).of_isClosed_subset isClosed_closure hclosed, ?_,
    fun z hz ↦ sub_nonpos.mp (hT hz).2⟩
  intro z hz
  rw [mem_ball]
  apply lt_of_le_of_ne (hclosed hz)
  exact fun heq ↦ (not_lt_of_ge (sub_nonpos.mp (hT hz).2)) (hsphere z (mem_sphere.mpr heq))

section Approximation

open MongeAmpere

variable {P ν e : Space n} {r s : ℝ}

/-- Cap data supply both a maximal contact height and an interior contact
at height `s / 2`. -/
theorem exists_cap_contact_heights (hcap : IsCapData D u P r ν e s)
    (hD : IsOpen D) (hu : ConvexOn ℝ D u) (hu₀ : ∀ x ∈ D, 0 ≤ u x) :
    ∃ X ∈ ball P r, u X = 0 ∧ s ≤ capHeight ν e s X ∧
      (∀ x ∈ D, u x = 0 → capHeight ν e s x ≤ capHeight ν e s X) ∧
      ∃ Y ∈ ball P r, u Y = 0 ∧ capHeight ν e s Y = s / 2 := by
  obtain ⟨X, hXD, hXu, hXy, hmax⟩ := hcap.exists_max (hu.continuousOn hD)
  have hXy₀ := hcap.s_pos.le.trans hXy
  have hXdist := hcap.dist_lt_of_nonneg X hXD hXu hXy₀
  have hr := hcap.r_pos
  refine ⟨X, mem_ball.mpr (by linarith only [hXdist, hr]), hXu, hXy, hmax, ?_⟩
  obtain ⟨Z, hZD, hZu, hZy⟩ := hcap.exists_capHeight_eq_zero
  let Y := (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • Z
  have hY : Y ∈ {x ∈ D | u x = 0} :=
    convex_zeroSet hu hu₀ ⟨hcap.mem, hcap.apply_eq_zero⟩ ⟨hZD, hZu⟩
      (by norm_num) (by norm_num) (by norm_num)
  have hYy : capHeight ν e s Y = s / 2 := by
    dsimp only [Y]
    rw [capHeight_combo ν e s e Z (by norm_num), capHeight_self, hZy]
    ring
  have hYdist := hcap.dist_lt_of_nonneg Y hY.1 hY.2
    (hYy ▸ (half_pos hcap.s_pos).le)
  exact ⟨Y, mem_ball.mpr (by linarith only [hYdist, hr]), hY.2, hYy⟩

/-- For a fixed positive height tolerance, compactness gives one cutting
height and a margin for both the sphere and the high part of the ball. -/
theorem exists_cap_perturbation_margins (hcap : IsCapData D u P r ν e s)
    (hcont : ContinuousOn u D) (hu : ConvexOn ℝ D u) (hu₀ : ∀ x ∈ D, 0 ≤ u x)
    {y₀ τ k : ℝ} (hτ : 0 < τ) (hk : 0 < k)
    (hmax : ∀ x ∈ D, u x = 0 → capHeight ν e s x ≤ y₀) :
    ∃ ε > 0, ∃ η > 0, η ≤ ε * k ∧
      (∀ z ∈ sphere P r, ε * capHeight ν e s z + η ≤ u z) ∧
      (∀ z ∈ closedBall P r, y₀ + τ ≤ capHeight ν e s z →
        ε * capHeight ν e s z + η ≤ u z) := by
  let H := closedBall P r ∩ capHeight ν e s ⁻¹' Ici (y₀ + τ)
  have hH : IsCompact H :=
    (isCompact_closedBall P r).inter_right
      (isClosed_Ici.preimage (continuous_capHeight ν e s))
  have hHD : H ⊆ D := inter_subset_left.trans hcap.closedBall_subset
  have hHpos : ∀ z ∈ H, 0 < u z := by
    intro z hz
    refine lt_of_le_of_ne (hu₀ z (hHD hz)) (fun hzero ↦ ?_)
    have hy : y₀ + τ ≤ capHeight ν e s z := hz.2
    linarith only [hy, hmax z (hHD hz) hzero.symm, hτ]
  obtain ⟨m, hm, hml⟩ := exists_pos_forall_le_of_isCompact hH (hcont.mono hHD) hHpos
  obtain ⟨ε₀, hε₀, hcapSub⟩ := hcap.exists_capSet_subset_ball hcont hu hu₀
  let A := 2 * r + s + k
  have hA : 0 < A := by dsimp only [A]; linarith [hcap.r_pos, hcap.s_pos]
  let ε := min ε₀ (m / A) / 2
  have hmin : 0 < min ε₀ (m / A) := lt_min hε₀ (div_pos hm hA)
  have hε : 0 < ε := half_pos hmin
  have hεsmall : ε < ε₀ := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hεA : ε * A < m :=
    (lt_div_iff₀ hA).mp ((half_lt_self hmin).trans_le (min_le_right _ _))
  have hsphereD : sphere P r ⊆ D :=
    sphere_subset_closedBall.trans hcap.closedBall_subset
  have hspherePos : ∀ z ∈ sphere P r, 0 < u z - ε * capHeight ν e s z := by
    intro z hz
    by_cases hy : 0 ≤ capHeight ν e s z
    · apply sub_pos.mpr
      by_contra! hle
      have hzcap : z ∈ capSet D u ν e s ε := ⟨hsphereD hz, hle, hy⟩
      have hzball : dist z P < r := hcapSub ε ⟨hε, hεsmall⟩ hzcap
      exact hzball.ne (mem_sphere.mp hz)
    · have hneg := mul_neg_of_pos_of_neg hε (lt_of_not_ge hy)
      linarith only [hneg, hu₀ z (hsphereD hz)]
  have hsphereCont : ContinuousOn (fun z ↦ u z - ε * capHeight ν e s z) (sphere P r) :=
    (hcont.mono hsphereD).sub
      (continuous_const.mul (continuous_capHeight ν e s)).continuousOn
  obtain ⟨mₛ, hmₛ, hmlₛ⟩ := exists_pos_forall_le_of_isCompact (isCompact_sphere P r)
    hsphereCont hspherePos
  let η := min (ε * k) mₛ
  have hη : 0 < η := lt_min (mul_pos hε hk) hmₛ
  have hηk : η ≤ ε * k := min_le_left _ _
  refine ⟨ε, hε, η, hη, hηk, ?_, ?_⟩
  · intro z hz
    have hle := (min_le_right (ε * k) mₛ).trans (hmlₛ z hz)
    linarith only [hle]
  · intro z hz hy
    have hheight := mul_le_mul_of_nonneg_left (hcap.capHeight_le hz) hε.le
    have hbound := hml z ⟨hz, hy⟩
    dsimp only [A] at hεA
    linarith only [hεA, hheight, hηk, hbound]

end Approximation

end MongeAmpere
