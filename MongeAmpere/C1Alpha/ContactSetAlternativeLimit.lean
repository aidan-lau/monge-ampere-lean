/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.C1Alpha.LimitContactCap
public import MongeAmpere.Statements.InteriorC1Alpha.HasContactSetAlternative
import MongeAmpere.C1Alpha.SectionWidth

/-!
# Convexity and contact sets under locally uniform limits

Convexity passes to the limit by testing the convexity inequality on a
compact set containing the two endpoints and their convex combination.
-/

public section

namespace MongeAmpere

open Filter Set
open scoped Topology

theorem convexOn_of_locallyUniformLimit {n : ℕ}
    {D : Set (Space n)} {u : Space n → ℝ}
    {Dseq : ℕ → Set (Space n)} {useq : ℕ → Space n → ℝ}
    (hD : Convex ℝ D) (huseq : ∀ j, ConvexOn ℝ (Dseq j) (useq j))
    (hdomains : ∀ K ⊆ D, IsCompact K → ∀ᶠ j in atTop, K ⊆ Dseq j)
    (hlimit : ∀ K ⊆ D, IsCompact K → TendstoUniformlyOn useq u atTop K) :
    ConvexOn ℝ D u := by
  refine ⟨hD, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  let K : Set (Space n) := {x, y, z}
  have hz : z ∈ D := hD hx hy ha hb hab
  have hKD : K ⊆ D := by
    intro w hw
    simp only [K, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
  have hK : IsCompact K := (isCompact_singleton (x := z)).insert y |>.insert x
  have hlim := hlimit K hKD hK
  have hxK : x ∈ K := by simp [K]
  have hyK : y ∈ K := by simp [K]
  have hzK : z ∈ K := by simp [K]
  have hleft := hlim.tendsto_at hzK
  have hright : Tendsto (fun j ↦ a * useq j x + b * useq j y) atTop
      (𝓝 (a * u x + b * u y)) :=
    (tendsto_const_nhds.mul (hlim.tendsto_at hxK)).add
      (tendsto_const_nhds.mul (hlim.tendsto_at hyK))
  apply le_of_tendsto_of_tendsto hleft hright
  filter_upwards [hdomains K hKD hK] with j hj
  exact (huseq j).2 (hj hxK) (hj hyK) ha hb hab

namespace LimitContact

open Metric MongeAmpere

/-- A uniform normalized section-width estimate rules out a nonsingleton
contact set with an extreme point in the locally uniform limit. -/
theorem contactAlternative_of_uniform_width {n : ℕ} [NeZero n] {A C : ℝ}
    (hC : 0 < C)
    (hwidth : ∀ {U : Set (Space n)} {w : Space n → ℝ},
      IsOpen U → ConvexOn ℝ U w → HasSectionDoubling U w A →
      ∀ (ℓ y : Space n →ᵃ[ℝ] ℝ),
        let S := {x ∈ U | w x < ℓ x}
        IsCompact (closure S) → closure S ⊆ U →
        ∀ {X B T : Space n}, X ∈ S →
          B ∈ closure S → IsMaxOn y (closure S) B →
          T ∈ closure S → IsMinOn y (closure S) T →
          y T < y B →
          ∀ {H : Space n}, H ∈ closure S →
            IsMaxOn (fun x ↦ ℓ x - w x) (closure S) H →
            (ℓ X - w X) / (ℓ H - w H) ≤
              C * ((y B - y X) / (y B - y T)) ^ (1 / (n : ℝ)))
    {D : Set (Space n)} {u : Space n → ℝ}
    {Dseq : ℕ → Set (Space n)} {useq : ℕ → Space n → ℝ}
    (hD : IsOpen D) (hu : ConvexOn ℝ D u) (hDseq : ∀ j, IsOpen (Dseq j))
    (huseq : ∀ j, ConvexOn ℝ (Dseq j) (useq j) ∧ HasSectionDoubling (Dseq j) (useq j) A)
    (hdomains : ∀ K ⊆ D, IsCompact K → ∀ᶠ j in atTop, K ⊆ Dseq j)
    (hlimit : ∀ K ⊆ D, IsCompact K → TendstoUniformlyOn useq u atTop K) :
    HasContactSetAlternative D u := by
  classical
  intro L x₀ hx₀ hL hxeq
  let Z := {x ∈ D | u x = L x}
  change Z = {x₀} ∨ Z.extremePoints ℝ = ∅
  by_cases hsingle : Z = {x₀}
  · exact Or.inl hsingle
  right
  by_contra hnonempty
  obtain ⟨P, hP⟩ := Set.nonempty_iff_ne_empty.mpr hnonempty
  let w : Space n → ℝ := fun x ↦ u x - L x
  have hw : ConvexOn ℝ D w := convexOn_sub_affineMap hu L
  have hw₀ : ∀ x ∈ D, 0 ≤ w x := fun x hx ↦ sub_nonneg.mpr (hL x hx)
  have hZeq : {x ∈ D | w x = 0} = Z := by
    ext x
    simp only [Z, w, mem_ofPred_eq, sub_eq_zero]
  have hPz : P ∈ {x ∈ D | w x = 0}.extremePoints ℝ := hZeq.symm ▸ hP
  have hZn : ∀ x, {x ∈ D | w x = 0} ≠ {x} := by
    intro x hx
    rw [hZeq] at hx
    have hx₀Z : x₀ ∈ Z := ⟨hx₀, hxeq⟩
    rw [hx, mem_singleton_iff] at hx₀Z
    exact hsingle (hx₀Z.symm ▸ hx)
  obtain ⟨r, ν, e, s, hcap⟩ := exists_isCapData hD hw hw₀ hPz hZn
  obtain ⟨X, hX, hXu, hXy, hmax, Y, hY, hYu, hYy⟩ :=
    exists_cap_contact_heights hcap hD hw hw₀
  let y := capHeightAffine ν e s
  let y₀ := y X
  have hy₀s : s ≤ y₀ := by simpa only [y₀, y, capHeightAffine_apply] using hXy
  have hs := hcap.s_pos
  have hy₀ : 0 < y₀ := hs.trans_le hy₀s
  let g := 1 / (4 * C)
  have hg : 0 < g := by dsimp only [g]; positivity
  let τ := min y₀ ((s / 2) * g ^ n)
  have hτ : 0 < τ := lt_min hy₀ (mul_pos (half_pos hs) (pow_pos hg _))
  let k := min (y₀ / 8) (s / 4)
  have hk : 0 < k := lt_min (by positivity) (by positivity)
  obtain ⟨ε, hε, η, hη, hηk, hmargin, htop⟩ :=
    exists_cap_perturbation_margins hcap (hw.continuousOn hD) hw hw₀ hτ hk hmax
  have hmargin' : ∀ z ∈ sphere P r, ε * y z + η ≤ w z := by
    simpa only [y, capHeightAffine_apply] using hmargin
  have htop' : ∀ z ∈ closedBall P r, y₀ + τ ≤ y z → ε * y z + η ≤ w z := by
    simpa only [y₀, y, capHeightAffine_apply] using htop
  let K := closedBall P r
  have hK : IsCompact K := isCompact_closedBall P r
  have hclose := Metric.tendstoUniformlyOn_iff.mp
    (hlimit K hcap.closedBall_subset hK) η hη
  obtain ⟨j, hjDom, hjClose⟩ := ((hdomains K hcap.closedBall_subset hK).and hclose).exists
  let v : Space n → ℝ := fun z ↦ useq j z - L z
  have hv : ConvexOn ℝ (Dseq j) v := convexOn_sub_affineMap (huseq j).1 L
  have hP1 : HasSectionDoubling (Dseq j) v A := (huseq j).2.sub_affine L
  have herr (z : Space n) (hz : z ∈ K) : w z - η < v z ∧ v z < w z + η := by
    have habs := abs_lt.mp (by simpa only [Real.dist_eq] using hjClose z hz :
      |u z - useq j z| < η)
    dsimp only [v, w]
    constructor <;> linarith only [habs.1, habs.2]
  let ℓ : Space n →ᵃ[ℝ] ℝ := ε • y
  have hℓ (z : Space n) : ℓ z = ε * y z := rfl
  have hηX : η ≤ ε * (y₀ / 8) :=
    hηk.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hε.le)
  have hηY : η ≤ ε * (s / 4) :=
    hηk.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hε.le)
  have hxub := (herr X (ball_subset_closedBall hX)).2
  have hyub := (herr Y (ball_subset_closedBall hY)).2
  have hYval : y Y = s / 2 := by simpa only [y, capHeightAffine_apply] using hYy
  have hXlt : v X < ℓ X := by
    rw [hℓ]
    change v X < ε * y₀
    linarith only [hxub, hXu, hηX, mul_pos hε hy₀]
  have hYlt : v Y < ℓ Y := by
    rw [hℓ, hYval]
    linarith only [hyub, hYu, hηY, mul_pos hε hs]
  have hsphere : ∀ z ∈ sphere P r, ℓ z < v z := by
    intro z hz
    rw [hℓ]
    linarith only [hmargin' z hz, (herr z (sphere_subset_closedBall hz)).1]
  let S := {x ∈ Dseq j | v x < ℓ x}
  have hXS : X ∈ S := ⟨hjDom (ball_subset_closedBall hX), hXlt⟩
  have hYS : Y ∈ S := ⟨hjDom (ball_subset_closedBall hY), hYlt⟩
  obtain ⟨hS, hSsub, hSbound⟩ :=
    closure_section_subset_ball (hDseq j) hv ℓ hjDom hX hXlt hsphere
  have hSsubK : closure S ⊆ K := hSsub.trans ball_subset_closedBall
  have hSsubD : closure S ⊆ Dseq j := hSsubK.trans hjDom
  obtain ⟨B, hBS, hBmax⟩ := hS.exists_isMaxOn ⟨X, subset_closure hXS⟩
    y.continuous_of_finiteDimensional.continuousOn
  obtain ⟨T, hTS, hTmin⟩ := hS.exists_isMinOn ⟨X, subset_closure hXS⟩
    y.continuous_of_finiteDimensional.continuousOn
  obtain ⟨H, hHS, hHmax⟩ := hS.exists_isMaxOn ⟨X, subset_closure hXS⟩
    (ℓ.continuous_of_finiteDimensional.continuousOn.sub
      ((hv.continuousOn (hDseq j)).mono hSsubD))
  have hBX : y₀ ≤ y B := hBmax (subset_closure hXS)
  have hTY : y T ≤ y Y := hTmin (subset_closure hYS)
  have hgap : s / 2 ≤ y B - y T := by linarith only [hTY, hYval, hy₀s, hBX]
  have hgap₀ : 0 < y B - y T := (half_pos hs).trans_le hgap
  have hBtop : y B < y₀ + τ := by
    by_contra! hy
    have htb := htop' B (hSsubK hBS) hy
    have hvB := hSbound B hBS
    rw [hℓ] at hvB
    linarith only [htb, hvB, (herr B (hSsubK hBS)).1]
  have hHheight : y H ≤ y B := hBmax hHS
  have hHdepth : ℓ H - v H ≤ ε * y H + η := by
    have hlb := (herr H (hSsubK hHS)).1
    have hwH := hw₀ H (hcap.closedBall_subset (hSsubK hHS))
    rw [hℓ]
    linarith only [hlb, hwH]
  have hHmax' : ℓ X - v X ≤ ℓ H - v H := hHmax (subset_closure hXS)
  have hdepth₀ : 0 < ℓ H - v H := (sub_pos.mpr hXlt).trans_le hHmax'
  have hdepthRatio : (1 / 3 : ℝ) ≤ (ℓ X - v X) / (ℓ H - v H) := by
    apply (le_div_iff₀ hdepth₀).mpr
    have hHle : y H ≤ 2 * y₀ := by
      have hτy : τ ≤ y₀ := min_le_left _ _
      linarith only [hHheight, hBtop, hτy]
    have hεH := mul_le_mul_of_nonneg_left hHle hε.le
    rw [hℓ]
    change (1 / 3 : ℝ) * (ℓ H - v H) ≤ ε * y₀ - v X
    linarith only [hHdepth, hεH, hxub, hXu, hηX, mul_pos hε hy₀]
  have hwidthRatio : (y B - y X) / (y B - y T) ≤ g ^ n := by
    apply (div_le_iff₀ hgap₀).mpr
    have hτg : τ ≤ (s / 2) * g ^ n := min_le_right _ _
    calc
      y B - y X ≤ τ := by change y B - y₀ ≤ τ; linarith only [hBtop]
      _ ≤ (s / 2) * g ^ n := hτg
      _ ≤ g ^ n * (y B - y T) := by
        rw [mul_comm (g ^ n)]
        exact mul_le_mul_of_nonneg_right hgap (pow_nonneg hg.le _)
  have hratio₀ : 0 ≤ (y B - y X) / (y B - y T) :=
    div_nonneg (sub_nonneg.mpr hBX) hgap₀.le
  have hpow := Real.rpow_le_rpow hratio₀ hwidthRatio
    (by positivity : 0 ≤ (1 / (n : ℝ)))
  rw [one_div, Real.pow_rpow_inv_natCast hg.le (NeZero.ne n)] at hpow
  have hest := hwidth (hDseq j) hv hP1 ℓ y hS hSsubD hXS hBS hBmax hTS hTmin
    (sub_pos.mp hgap₀) hHS hHmax
  rw [one_div] at hest
  have hsmall := hest.trans (mul_le_mul_of_nonneg_left hpow hC.le)
  have hCg : C * g = 1 / 4 := by dsimp only [g]; field_simp
  rw [hCg] at hsmall
  linarith only [hdepthRatio, hsmall]

end LimitContact

end MongeAmpere

public section

namespace MongeAmpere

open Filter Set
open scoped Topology

/-- The locally uniform limit on eventually containing convex domains
is convex and has the contact-set alternative. -/
theorem Proofs.hasContactSetAlternative_of_tendstoUniformlyOn {n : ℕ} [NeZero n]
    {D : Set (Space n)} {u : Space n → ℝ} {A : ℝ}
    {Dseq : ℕ → Set (Space n)} {useq : ℕ → Space n → ℝ}
    (hD : IsOpen D) (_hDne : D.Nonempty) (hDconv : Convex ℝ D)
    (hDseq : ∀ j, IsOpen (Dseq j) ∧ (Dseq j).Nonempty)
    (huseq : ∀ j, ConvexOn ℝ (Dseq j) (useq j) ∧ HasSectionDoubling (Dseq j) (useq j) A)
    (hdomains : ∀ K ⊆ D, IsCompact K → ∀ᶠ j in atTop, K ⊆ Dseq j)
    (hlimit : ∀ K ⊆ D, IsCompact K → TendstoUniformlyOn useq u atTop K) :
    ConvexOn ℝ D u ∧ HasContactSetAlternative D u := by
  have hu := convexOn_of_locallyUniformLimit hDconv (fun j ↦ (huseq j).1) hdomains hlimit
  obtain ⟨_, hC, hwidth⟩ := section_width_estimate (n := n) (huseq 0).2.1
  refine ⟨hu, LimitContact.contactAlternative_of_uniform_width hC ?_ hD hu
    (fun j ↦ (hDseq j).1) huseq hdomains hlimit⟩
  exact hwidth

end MongeAmpere
