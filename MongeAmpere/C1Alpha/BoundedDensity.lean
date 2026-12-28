/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorC1Alpha.ExistsHolderGradientBoundOfHasSectionDoubling
public import MongeAmpere.Statements.InteriorC1Alpha.HasSectionDoubling
public import MongeAmpere.Statements.InteriorC1Alpha.IsAlexandrovMeasure
public import MongeAmpere.C1Alpha.CentroidContraction
import MongeAmpere.AlexandrovMeasure.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Convex.Continuous

/-!
# Section doubling for bounded Alexandrov density
-/

public section

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal

variable {n : ℕ} {D S : Set (Space n)} {u : Space n → ℝ}

private theorem isOpen_section (hD : IsOpen D) (hu : ConvexOn ℝ D u)
    (L : Space n →ᵃ[ℝ] ℝ) : IsOpen {x ∈ D | u x < L x} := by
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have hcont := (hu.continuousOn hD).sub hL.continuousOn
  simpa only [mem_Iio, Set.inter_def, mem_preimage, Pi.sub_apply, sub_neg] using
    hcont.isOpen_inter_preimage hD (isOpen_Iio (a := (0 : ℝ)))

private theorem convex_section (hu : ConvexOn ℝ D u) (L : Space n →ᵃ[ℝ] ℝ) :
    Convex ℝ {x ∈ D | u x < L x} := by
  have hL : ConcaveOn ℝ D L := by
    refine ⟨hu.1, fun x _ y _ a b _ _ hab ↦ ?_⟩
    have hcoeff : 1 - b = a := by linarith
    simpa only [AffineMap.lineMap_apply_module, hcoeff] using (L.apply_lineMap x y b).symm.le
  simpa only [Pi.sub_apply, sub_neg] using (hu.sub hL).convex_lt 0

private theorem volume_subgradientImage_bounds {f : Space n → ℝ≥0∞} {lo hi : ℝ}
    (hb : ∀ᵐ x ∂volume.restrict D, ENNReal.ofReal lo ≤ f x ∧ f x ≤ ENNReal.ofReal hi)
    (hMA : IsAlexandrovMeasure D u ((volume.restrict D).withDensity f))
    (hS : MeasurableSet S) (hSD : S ⊆ D) :
    ENNReal.ofReal lo * volume S ≤ volume (subgradientImage D u S) ∧
      volume (subgradientImage D u S) ≤ ENNReal.ofReal hi * volume S := by
  have hbounds := ae_restrict_of_ae_restrict_of_subset hSD hb
  rw [← hMA S hS, withDensity_apply _ hS, Measure.restrict_restrict hS,
    inter_eq_left.mpr hSD]
  constructor
  · have h := lintegral_mono_ae (hbounds.mono fun _ hx ↦ hx.1)
    simpa only [lintegral_const, Measure.restrict_apply_univ] using h
  · have h := lintegral_mono_ae (hbounds.mono fun _ hx ↦ hx.2)
    simpa only [lintegral_const, Measure.restrict_apply_univ] using h

/-- Positive upper and lower Alexandrov density bounds imply Property P1. -/
theorem hasSectionDoubling_of_bounded_density {lo hi : ℝ}
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hD : IsOpen D) (hu : ConvexOn ℝ D u)
    {f : Space n → ℝ≥0∞}
    (hb : ∀ᵐ x ∂volume.restrict D, ENNReal.ofReal lo ≤ f x ∧ f x ≤ ENNReal.ofReal hi)
    (hMA : IsAlexandrovMeasure D u ((volume.restrict D).withDensity f)) :
    HasSectionDoubling D u ((2 : ℝ) ^ n * hi / lo) := by
  have hhi₀ : 0 < hi := hlo.trans_le hhi
  have hp : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hA : 1 ≤ (2 : ℝ) ^ n * hi / lo := by
    rw [le_div_iff₀ hlo, one_mul]
    exact hhi.trans (le_mul_of_one_le_left hhi₀.le hp)
  refine ⟨hA, fun L hs hcompact _ ↦ ?_⟩
  let s : Set (Space n) := {x ∈ D | u x < L x}
  change volume (subgradientImage D u s) ≤
    ENNReal.ofReal ((2 : ℝ) ^ n * hi / lo) *
      volume (subgradientImage D u (centroidContraction s (1 / 2)))
  have hso : IsOpen s := isOpen_section hD hu L
  have hsc : Convex ℝ s := convex_section hu L
  have hsd : s ⊆ D := fun _ hx ↦ hx.1
  have hhalf : centroidContraction s (1 / 2) ⊆ D :=
    (centroidHalf_subset hso hsc hs hcompact).trans hsd
  have hupper := (volume_subgradientImage_bounds hb hMA hso.measurableSet hsd).2
  have hlower := (volume_subgradientImage_bounds hb hMA
    (centroidHalf_isOpen hso).measurableSet hhalf).1
  have hprod : ((2 : ℝ) ^ n * hi / lo) * lo * (1 / 2 : ℝ) ^ n = hi := by
    rw [div_mul_cancel₀ _ hlo.ne']
    calc
      (2 : ℝ) ^ n * hi * (1 / 2 : ℝ) ^ n =
          ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * hi := by ring
      _ = hi := by rw [← mul_pow]; norm_num
  have hA₀ : 0 ≤ (2 : ℝ) ^ n * hi / lo := zero_le_one.trans hA
  refine hupper.trans (le_trans ?_ (mul_le_mul_right hlower _))
  rw [volume_centroidHalf, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul hA₀, ← ENNReal.ofReal_mul (mul_nonneg hA₀ hlo.le), hprod]

private theorem support_gap_pos (hu : StrictConvexOn ℝ D u) {x y p : Space n}
    (hx : x ∈ D) (hy : y ∈ D) (hxy : x ≠ y)
    (hp : ∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) :
    0 < u y - u x - ⟪p, y - x⟫_ℝ := by
  let z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hz : z ∈ D := hu.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hstrict := hu.2 hx hy hxy hhalf hhalf hsum
  change u z < _ at hstrict
  have hs := hp z hz
  rw [show z - x = (1 / 2 : ℝ) • (y - x) by dsimp [z]; module,
    inner_smul_right] at hs
  simp only [smul_eq_mul] at hstrict
  linarith

/-- The spatial scale, Lipschitz constant, and support separation can be
chosen uniformly on a compact subset of a strictly convex function's domain. -/
theorem exists_strictConvex_compact_parameters {K : Set (Space n)}
    (hD : IsOpen D) (hu : StrictConvexOn ℝ D u) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ (r t₀ : ℝ) (L : ℝ≥0), 0 < r ∧ 0 < t₀ ∧ 1 ≤ L ∧
      (∀ x ∈ K, Metric.closedBall x (2 * r) ⊆ D) ∧
      (∀ x ∈ K, LipschitzOnWith L u (Metric.closedBall x r)) ∧
      (∀ x ∈ K, ∀ p : Space n,
        (∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) →
        ∀ y ∈ Metric.sphere x r, t₀ < u y - u x - ⟪p, y - x⟫_ℝ) := by
  by_cases hne : K.Nonempty
  · obtain ⟨δ, hδ, hthick⟩ := hK.exists_cthickening_subset_open hD hKD
    let r := δ / 2
    have hr : 0 < r := half_pos hδ
    let T := Metric.cthickening δ K
    have hTsub : T ⊆ D := hthick
    have hKsub : K ⊆ T := Metric.self_subset_cthickening K
    have hTK (x : Space n) (hx : x ∈ K) : Metric.closedBall x (2 * r) ⊆ T := by
      rw [show 2 * r = δ by dsimp [r]; ring]
      exact Metric.closedBall_subset_cthickening hx δ
    have hcont := (hu.convexOn.continuousOn hD)
    have hTabs : ContinuousOn (fun x ↦ |u x|) T := hcont.abs.mono hTsub
    obtain ⟨xmax, _, hmax⟩ := hK.cthickening.exists_isMaxOn (hne.mono hKsub) hTabs
    let M := |u xmax|
    let L : ℝ≥0 := max 1 ((2 * M / (r / 2)).toNNReal)
    have hL : 1 ≤ L := le_max_left _ _
    have hlip (x : Space n) (hx : x ∈ K) : LipschitzOnWith L u (Metric.closedBall x r) := by
      have hxb : Metric.ball x (2 * r) ⊆ T :=
        Metric.ball_subset_closedBall.trans (hTK x hx)
      have hcv := hu.convexOn.subset (hxb.trans hTsub) (convex_ball x (2 * r))
      have hsmall : Metric.closedBall x r ⊆ Metric.ball x (2 * r - r / 2) :=
        Metric.closedBall_subset_ball (by linarith)
      have hbound (v : Space n) (hv : dist v x < 2 * r) : |u v| ≤ M := hmax (hxb hv)
      have hlip := (hcv.lipschitzOnWith_of_abs_le (half_pos hr) hbound).mono hsmall
      intro a ha b hb
      exact (hlip ha hb).trans (mul_le_mul_left
        (ENNReal.coe_le_coe.mpr (le_max_right (1 : ℝ≥0) ((2 * M / (r / 2)).toNNReal))) _)
    obtain ⟨R, hR⟩ := MongeAmpere.subgradientImage_subset_closedBall_of_isCompact
      hD hu.convexOn hK hKD
    let B := K ×ˢ Metric.closedBall (0 : Space n) R
    have hB : IsCompact B := hK.prod (isCompact_closedBall _ _)
    let q (z : Space n) (xp : Space n × Space n) := u xp.1 + ⟪xp.2, z - xp.1⟫_ℝ
    let G := B ∩ ⋂ z : D, B ∩ q z ⁻¹' Iic (u z)
    have hG : IsCompact G := by
      have hq (z : D) : ContinuousOn (q z) B := by
        have hfirst : ContinuousOn (fun xp : Space n × Space n ↦ u xp.1) B :=
          hcont.comp continuous_fst.continuousOn (fun _ hx ↦ hKD hx.1)
        exact hfirst.add (continuous_snd.inner (continuous_const.sub continuous_fst)).continuousOn
      exact hB.of_isClosed_subset
        (hB.isClosed.inter (isClosed_iInter fun z ↦
          (hq z).preimage_isClosed_of_isClosed hB.isClosed isClosed_Iic))
        inter_subset_left
    have hGmem (x : Space n) (hx : x ∈ K) (p : Space n)
        (hp : ∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) : (x, p) ∈ G := by
      have hpB : p ∈ Metric.closedBall 0 R := hR ⟨x, ⟨hx, hKD hx⟩, hp⟩
      exact ⟨⟨hx, hpB⟩, mem_iInter.mpr fun z ↦ ⟨⟨hx, hpB⟩, hp z z.property⟩⟩
    let W := G ×ˢ Metric.sphere (0 : Space n) r
    have hW : IsCompact W := hG.prod (isCompact_sphere _ _)
    let gap (b : (Space n × Space n) × Space n) :=
      u (b.1.1 + b.2) - u b.1.1 - ⟪b.1.2, b.2⟫_ℝ
    have hadd (b : (Space n × Space n) × Space n) (hb : b ∈ W) : b.1.1 + b.2 ∈ D := by
      apply hTsub (hTK b.1.1 hb.1.1.1 ?_)
      have hv : dist b.2 0 = r := hb.2
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right, hv]
      linarith
    have hgap : ContinuousOn gap W := by
      have hm₁ := hcont.comp (continuous_fst.fst.add continuous_snd).continuousOn hadd
      have hm₂ := hcont.comp continuous_fst.fst.continuousOn
        (fun b (hb : b ∈ W) ↦ hKD hb.1.1.1)
      exact (hm₁.sub hm₂).sub (continuous_fst.snd.inner continuous_snd).continuousOn
    have hgap_pos (b : (Space n × Space n) × Space n) (hb : b ∈ W) : 0 < gap b := by
      have hx : b.1.1 ∈ D := hKD hb.1.1.1
      have hneq : b.1.1 ≠ b.1.1 + b.2 := by
        intro he
        have hzero : b.2 = 0 := add_left_cancel (he.symm.trans (add_zero b.1.1).symm)
        have hd : dist b.2 0 = r := hb.2
        simp [hzero] at hd
        exact hr.ne' hd.symm
      have hs (z : Space n) (hz : z ∈ D) :
          u b.1.1 + ⟪b.1.2, z - b.1.1⟫_ℝ ≤ u z :=
        (mem_iInter.mp hb.1.2 ⟨z, hz⟩).2
      have hg := support_gap_pos hu hx (hadd b hb) hneq hs
      rwa [add_sub_cancel_left] at hg
    have hPack (x : Space n) (hx : x ∈ K) (p : Space n)
        (hp : ∀ z ∈ D, u x + ⟪p, z - x⟫_ℝ ≤ u z) (y : Space n) (hy : y ∈ Metric.sphere x r) :
        ((x, p), y - x) ∈ W := by
      refine ⟨hGmem x hx p hp, ?_⟩
      simpa only [Metric.mem_sphere, dist_eq_norm, sub_zero] using hy
    by_cases hw : W.Nonempty
    · obtain ⟨b, hb, hmin⟩ := hW.exists_isMinOn hw hgap
      refine ⟨r, gap b / 2, L, hr, half_pos (hgap_pos b hb), hL,
        fun x hx ↦ (hTK x hx).trans hTsub, hlip, ?_⟩
      intro x hx p hp y hy
      have hle := hmin (hPack x hx p hp y hy)
      exact (half_lt_self (hgap_pos b hb)).trans_le
        (by simpa [gap] using hle)
    · refine ⟨r, 1, L, hr, zero_lt_one, hL,
        fun x hx ↦ (hTK x hx).trans hTsub, hlip, ?_⟩
      exact fun x hx p hp y hy ↦ (hw ⟨_, hPack x hx p hp y hy⟩).elim
  · have hEmpty : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst K
    exact ⟨1, 1, 1, zero_lt_one, zero_lt_one, le_rfl,
      fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩

/-- Source node `srp:bounded-density`, assembled from the quantitative theorem
`srp:thm:2`: the hypothesis `hThm2` is the statement of that theorem. Bounded
Alexandrov density gives Property P1 with `A = 2 ^ n * lam₂ / lam₁`, and a
strictly convex solution is differentiable with locally Hölder gradient. -/
theorem regularity_of_bounded_density_of_quantitative_holder_gradient {n : ℕ} [NeZero n]
    {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : lam₁ ≤ lam₂)
    (hThm2 : ∀ {A : ℝ}, 1 ≤ A →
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
              |u y - u x - ⟪gradient u x, y - x⟫_ℝ| ≤ Cnear * dist y x ^ (1 + β))) :
    ∃ β : ℝ≥0, 0 < β ∧
      ∀ (D : Set (Space n)) (u : Space n → ℝ) (f : Space n → ℝ≥0∞),
        IsOpen D → D.Nonempty → ConvexOn ℝ D u →
        AEMeasurable f (volume.restrict D) →
        (∀ᵐ x ∂volume.restrict D, ENNReal.ofReal lam₁ ≤ f x ∧ f x ≤ ENNReal.ofReal lam₂) →
        IsAlexandrovMeasure D u ((volume.restrict D).withDensity f) →
        HasSectionDoubling D u ((2 : ℝ) ^ n * lam₂ / lam₁) ∧
          (StrictConvexOn ℝ D u → DifferentiableOn ℝ u D ∧
            ∀ K ⊆ D, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C β (gradient u) K) := by
  have hA : 1 ≤ (2 : ℝ) ^ n * lam₂ / lam₁ := by
    rw [le_div_iff₀ h₁, one_mul]
    exact h₂.trans (le_mul_of_one_le_left (h₁.trans_le h₂).le (one_le_pow₀ (by norm_num)))
  obtain ⟨γ, -, -, hβ, hmain⟩ := hThm2 hA
  refine ⟨(-Real.log γ / Real.log 2 / (1 - -Real.log γ / Real.log 2)).toNNReal,
    Real.toNNReal_pos.mpr hβ, ?_⟩
  intro D u f hD hDne hu _ hb hMA
  have hP := hasSectionDoubling_of_bounded_density h₁ h₂ hD hu hb hMA
  refine ⟨hP, fun hsc ↦ ⟨?_, ?_⟩⟩
  · intro x hx
    have hK : ({x} : Set (Space n)) ⊆ D := singleton_subset_iff.mpr hx
    obtain ⟨r, t₀, L, hr, ht₀, hL, hball, hlip, hgap⟩ :=
      exists_strictConvex_compact_parameters hD hsc isCompact_singleton hK
    exact ((hmain r t₀ L hr ht₀ hL D {x} u hD hDne hsc hP isCompact_singleton hK
      hball hlip hgap).1 x rfl).differentiableWithinAt
  · intro K hK hKc
    obtain ⟨r, t₀, L, hr, ht₀, hL, hball, hlip, hgap⟩ :=
      exists_strictConvex_compact_parameters hD hsc hKc hK
    obtain ⟨C, hH⟩ : ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖gradient u y - gradient u x‖ ≤
        C * dist y x ^ (-Real.log γ / Real.log 2 / (1 - -Real.log γ / Real.log 2)) :=
      ⟨_, (hmain r t₀ L hr ht₀ hL D K u hD hDne hsc hP hKc hK hball hlip hgap).2.1⟩
    refine ⟨C.toNNReal, fun x hx y hy ↦ ?_⟩
    have hpow : 0 ≤ dist x y ^ (-Real.log γ / Real.log 2 / (1 - -Real.log γ / Real.log 2)) :=
      Real.rpow_nonneg dist_nonneg _
    have hd : dist (gradient u x) (gradient u y) ≤ C.toNNReal *
        dist x y ^ (-Real.log γ / Real.log 2 / (1 - -Real.log γ / Real.log 2)) := by
      rw [dist_eq_norm]
      exact (hH y hy x hx).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) hpow)
    rw [Real.coe_toNNReal _ hβ.le, edist_dist, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hβ.le,
      ← ENNReal.ofReal_coe_nnreal (p := C.toNNReal),
      ← ENNReal.ofReal_mul NNReal.zero_le_coe]
    exact ENNReal.ofReal_le_ofReal hd

end MongeAmpere

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

/-- Source node `srp:bounded-density`, proved at the exact public statement. -/
theorem Proofs.exists_holderOnWith_gradient_of_density_bounds {n : ℕ} [NeZero n]
    {lam₁ lam₂ : ℝ} (h₁ : 0 < lam₁) (h₂ : lam₁ ≤ lam₂) :
    ∃ β : ℝ≥0, 0 < β ∧
      ∀ (D : Set (Space n)) (u : Space n → ℝ) (f : Space n → ℝ≥0∞),
        IsOpen D → D.Nonempty → ConvexOn ℝ D u →
        AEMeasurable f (volume.restrict D) →
        (∀ᵐ x ∂volume.restrict D, ENNReal.ofReal lam₁ ≤ f x ∧ f x ≤ ENNReal.ofReal lam₂) →
        IsAlexandrovMeasure D u ((volume.restrict D).withDensity f) →
        HasSectionDoubling D u ((2 : ℝ) ^ n * lam₂ / lam₁) ∧
          (StrictConvexOn ℝ D u → DifferentiableOn ℝ u D ∧
            ∀ K ⊆ D, IsCompact K → ∃ C : ℝ≥0, HolderOnWith C β (gradient u) K) :=
  regularity_of_bounded_density_of_quantitative_holder_gradient h₁ h₂
    (fun hA ↦ MongeAmpere.exists_holder_gradient_bound_of_hasSectionDoubling hA)

end MongeAmpere
