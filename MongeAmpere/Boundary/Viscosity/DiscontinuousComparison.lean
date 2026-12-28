/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Viscosity.BoundaryValues
public import MongeAmpere.Boundary.Viscosity.SubsolutionPerturbation
public import MongeAmpere.Viscosity.Alexandrov.AlexandrovOfViscosity
public import MongeAmpere.Dirichlet.Alexandrov.Uniqueness
public import MongeAmpere.Statements.Classical.ExistsUniqueSmoothDirichlet

/-!
# Savin's comparison principle with discontinuous boundary values (Prop. 2.2)

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), Prop. 2.2: if `det D²u ≥ f ≥ det D²v` in `Ω` in the
viscosity sense and `u|_{∂Ω} ≤ v|_{∂Ω}` (Def. 2.1), then `u ≤ v` in `Ω`. Stated here for constant
right-hand sides, `det D²u ≥ a`, `det D²v ≤ b`, `b ≤ a`, `a > 0` (the forms used here), for convex
`u, v` on a bounded open convex `Ω`, with the viscosity predicates
`MongeAmpere.DetHessianGE`/`DetHessianLE` of the `MongeAmpere` library.

## Proof

Fix `x ∈ Ω` with `v x < u x`. Savin first replaces `u` by continuous subsolutions; we use his
dilation directly, `u_ε(X) = (1-ε)⁻¹ u(ε x + (1-ε) X) - δ` (`detHessianGE_dilate`), which is
continuous on `Ω̄`, satisfies `det D²u_ε ≥ a (1-ε)ⁿ`, and lies below `u|_{∂Ω} - (δ - ε(1-ε)⁻¹ u x)`
on `∂Ω` (`apply_combo_le_of_mem_closure_upperGraph`; the factor `(1-ε)⁻¹` makes this exact,
without any bound on the boundary data). The strict perturbation `+ k/2 (‖X - x‖² - R²)`
(`detHessianGE_add_quadratic`) raises the determinant to `a (1-ε)ⁿ + kⁿ > a` for `ε` small. The
resulting `w` is `< v` near `∂Ω` in the sense of Def. 2.1, and `w x > v x`. The "standard
comparison principle" is the Alexandrov form `le_of_mAMeasureGE_of_mAMeasureLE`: the library's
Lemma 3(b), 3(c) (`mAMeasureLE_of_detHessianLE`, `mAMeasureGE_of_detHessianGE`, whose premise
(F7) is the library's proved `existsUnique_smooth_dirichlet`) turn the viscosity inequalities into
Monge–Ampère measure bounds, and Gutiérrez's Lemma 1.4.1 (`subgradientImage_subset_of_lt`) on
`G = {v < w}` gives `a' |G| ≤ |∂w(G)| ≤ |∂v(G)| ≤ a |G|`, so `G = ∅`.

## Main results

* `le_of_mAMeasureGE_of_mAMeasureLE`: strict Alexandrov comparison on `{v < w} ⋐ U`.
* `le_of_detHessianGE_of_detHessianLE`: **Prop. 2.2** (Def. 2.1 boundary values).
* `le_of_hasBdryValues`, `le_of_hasBdryData`: Prop. 2.2 with boundary data given in the sense of
  Def. 2.1 / Def. 2.5 (`φ ≤ ψ ⇒ u ≤ v`, [S] p. 6).
* `eqOn_of_hasBdryValues`: uniqueness ([S] p. 4: a solution is determined by `u|_{∂Ω}`).
-/

public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

namespace MongeAmpere.BoundaryViscosity

variable {n : ℕ}

/-! ### Strict comparison for Monge–Ampère measures -/

/-- **Strict Alexandrov comparison.** Let `U` be open and bounded, `v` convex on `U` with
`MA_v ≤ b`, `w` continuous on `U` with `MA_w ≥ a` (`0 ≤ b < a`). If the set `{v < w}` has its
closure inside `U`, then `w ≤ v` in `U`. -/
theorem le_of_mAMeasureGE_of_mAMeasureLE {U : Set (EuclideanSpace ℝ (Fin n))}
    {w v : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hv : ConvexOn ℝ U v) (hw : ContinuousOn w U)
    (hGE : MongeAmpere.MAMeasureGE U w a)
    (hLE : MongeAmpere.MAMeasureLE U v b) (hb : 0 ≤ b) (hba : b < a)
    (hcl : closure {y | y ∈ U ∧ v y < w y} ⊆ U) : ∀ x ∈ U, w x ≤ v x := by
  intro x hx
  by_contra hlt
  push Not at hlt
  have hvc : ContinuousOn v U := hv.continuousOn hUo
  set G := {y | y ∈ U ∧ v y < w y} with hG
  have hGeq : G = U ∩ (fun y => w y - v y) ⁻¹' Ioi 0 := by
    ext y
    simp [hG, sub_pos]
  have hGo : IsOpen G := by
    rw [hGeq]
    exact (hw.sub hvc).isOpen_inter_preimage hUo isOpen_Ioi
  have hGU : G ⊆ U := fun y hy => hy.1
  have hGc : IsCompact (closure G) := (hUb.subset hGU).isCompact_closure
  have hxG : x ∈ G := ⟨hx, hlt⟩
  have heq : ∀ y ∈ frontier G, v y = w y := by
    intro y hy
    have hycl : y ∈ closure G := frontier_subset_closure hy
    have hyU : y ∈ U := hcl hycl
    have h1 : v y ≤ w y :=
      ContinuousWithinAt.closure_le hycl
        (hvc.continuousAt (hUo.mem_nhds hyU)).continuousWithinAt
        (hw.continuousAt (hUo.mem_nhds hyU)).continuousWithinAt fun z hz => hz.2.le
    have h2 : y ∉ G := by
      rw [hGo.frontier_eq] at hy
      exact hy.2
    have h3 : ¬ v y < w y := fun h => h2 ⟨hyU, h⟩
    exact le_antisymm h1 (not_lt.1 h3)
  have hsub := MongeAmpere.subgradientImage_subset_of_lt (U := U) (w := v) (v := w)
    hGo hGc hcl hv (hvc.mono hcl) (fun y hy => hy.2) heq
  have hGm : MeasurableSet G := hGo.measurableSet
  have h1 := hGE G hGm hGU
  have h2 := hLE G hGm hGU
  have hle : ENNReal.ofReal a * volume G ≤ ENNReal.ofReal b * volume G :=
    h1.trans ((measure_mono hsub).trans h2)
  have hpos : 0 < volume G := hGo.measure_pos volume ⟨x, hxG⟩
  have hfin : volume G ≠ ∞ := (hUb.subset hGU).measure_lt_top.ne
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hb.trans hba.le),
    ENNReal.toReal_ofReal hb] at hreal
  have hV : 0 < (volume G).toReal := ENNReal.toReal_pos hpos.ne' hfin
  nlinarith

/-! ### Proposition 2.2 -/

/-- **Savin, Proposition 2.2** (comparison principle), constant right-hand sides. Let `Ω` be a
bounded open convex set, `u, v` convex on `Ω` with `det D²u ≥ a` and `det D²v ≤ b` in `Ω` in the
viscosity sense, `b ≤ a`, `0 < a`. If `u|_{∂Ω} ≤ v|_{∂Ω}` in the sense of Definition 2.1, then
`u ≤ v` in `Ω`. -/
theorem le_of_detHessianGE_of_detHessianLE [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {a b : ℝ} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hΩb : Bornology.IsBounded Ω) (hu : ConvexOn ℝ Ω u) (hv : ConvexOn ℝ Ω v) (ha : 0 < a)
    (hba : b ≤ a) (hGE : MongeAmpere.DetHessianGE Ω u a) (hLE : MongeAmpere.DetHessianLE Ω v b)
    (hbd : BdryLE Ω u v) : ∀ x ∈ Ω, u x ≤ v x := by
  intro x hx
  by_contra hlt
  push Not at hlt
  set g := u x - v x with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  -- Monge–Ampère measure bound for `v`
  have hMv : MongeAmpere.MAMeasureLE Ω v a :=
    (MongeAmpere.mAMeasureLE_of_detHessianLE
      MongeAmpere.existsUnique_smooth_dirichlet hΩo hv ha (hLE.mono_const hba)).1
  -- the radius
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall x
  have hclR : closure Ω ⊆ Metric.closedBall x R := closure_minimal hR Metric.isClosed_closedBall
  -- parameters
  set k : ℝ := g / (2 * (R ^ 2 + 1)) with hk
  have hk0 : 0 < k := by positivity
  have hkR : k / 2 * R ^ 2 ≤ g / 4 := by
    rw [hk, div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg R]
  set M := |u x| with hM
  have hM0 : 0 ≤ M := abs_nonneg _
  set ε : ℝ := min (1 / 2) (min (g / (8 * (2 * M + 1))) (k ^ n / (2 * (a * n + 1))))
    with hε
  have hkn : 0 < k ^ n := pow_pos hk0 n
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hε12 : ε ≤ 1 / 2 := min_le_left _ _
  have hε1 : ε < 1 := by linarith
  have hεg : ε ≤ g / (8 * (2 * M + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hεk : ε ≤ k ^ n / (2 * (a * n + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have h1ε : 0 < 1 - ε := by linarith
  set s : ℝ := (1 - ε)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 h1ε
  have hs1 : s * (1 - ε) = 1 := inv_mul_cancel₀ h1ε.ne'
  have hs2 : s ≤ 2 := by
    rw [hs, inv_le_comm₀ h1ε (by norm_num)]
    linarith
  set δ : ℝ := s * ε * (M + 1) with hδ
  set c : ℝ := -(k / 2 * R ^ 2) with hc
  -- the comparison function
  set f : EuclideanSpace ℝ (Fin n) → ℝ := fun X => s * u (ε • x + (1 - ε) • X) - δ with hf
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun X => f X + (k / 2 * ‖X - x‖ ^ 2 + c) with hw
  have hfGE : MongeAmpere.DetHessianGE Ω f (a * (1 - ε) ^ n) :=
    detHessianGE_dilate hΩo hΩc hGE hx hε0 hε1 δ
  have hfconv : ConvexOn ℝ Ω f := convexOn_dilate hΩc hu hx hε0 hε1 δ
  have hwGE : MongeAmpere.DetHessianGE Ω w (a * (1 - ε) ^ n + k ^ n) :=
    detHessianGE_add_quadratic hΩo hfconv hfGE hk0.le x c
  have hqconv : ConvexOn ℝ Ω (fun X : EuclideanSpace ℝ (Fin n) => k / 2 * ‖X - x‖ ^ 2 + c) := by
    have h := MongeAmpere.convexOn_of_hessian_nonneg (n := n) (s := Ω)
      (φ := fun X => k / 2 * ‖X - x‖ ^ 2 + ⟪(0 : EuclideanSpace ℝ (Fin n)), X⟫ + c) hΩo hΩc
      (MongeAmpere.contDiff_quadratic k c 0 x).contDiffOn fun y _ v => by
        rw [MongeAmpere.hessian_quadratic]
        simp only [smul_apply, ContinuousLinearMap.id_apply,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
        positivity
    simpa using h
  have hwconv : ConvexOn ℝ Ω w := hfconv.add hqconv
  -- the determinant bound `a < a (1-ε)ⁿ + kⁿ`
  have hbern : 1 - n * ε ≤ (1 - ε) ^ n := by
    have := one_add_mul_le_pow (a := -ε) (by linarith) n
    simpa [sub_eq_add_neg] using this
  have hdet : a < a * (1 - ε) ^ n + k ^ n := by
    have h1 : a * (n * ε) < k ^ n := by
      have h2 : (a * n + 1) * ε ≤ k ^ n / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul_of_nonneg_left hεk (by positivity : (0 : ℝ) ≤ 2 * (a * n + 1))
        rw [mul_div_cancel₀ _ (by positivity)] at this
        linarith
      nlinarith
    nlinarith
  have hwMA : MongeAmpere.MAMeasureGE Ω w (a * (1 - ε) ^ n + k ^ n) :=
    MongeAmpere.mAMeasureGE_of_detHessianGE
      MongeAmpere.existsUnique_smooth_dirichlet hΩo hwconv (by linarith) hwGE
  -- continuity of `w` on `Ω̄`
  have hwc : ContinuousOn w (closure Ω) := by
    have h1 := continuousOn_combo hΩo hΩc hu hx hε0 hε1.le
    exact ((continuousOn_const.mul h1).sub continuousOn_const).add (by fun_prop)
  -- `w` lies strictly below `u|_{∂Ω}` on `∂Ω`
  have hq_nonpos : ∀ z ∈ closure Ω, k / 2 * ‖z - x‖ ^ 2 + c ≤ 0 := by
    intro z hz
    have hzR : ‖z - x‖ ≤ R := by
      have := hclR hz
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    have h0 : 0 ≤ ‖z - x‖ := norm_nonneg _
    have hsq : ‖z - x‖ ^ 2 ≤ R ^ 2 := by nlinarith
    rw [hc]
    nlinarith
  have hcl : closure {y | y ∈ Ω ∧ v y < w y} ⊆ Ω := by
    intro z hz
    by_contra hzΩ
    have hGΩ : {y | y ∈ Ω ∧ v y < w y} ⊆ Ω := fun y hy => hy.1
    have hzcl : z ∈ closure Ω := closure_mono hGΩ hz
    have hzfr : z ∈ frontier Ω := by
      rw [hΩo.frontier_eq]
      exact ⟨hzcl, hzΩ⟩
    set F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × ℝ := fun y => (y, w y)
      with hF
    have hFc : ContinuousOn F (closure {y | y ∈ Ω ∧ v y < w y}) :=
      continuousOn_id.prodMk (hwc.mono (closure_mono hGΩ))
    have hFz : F z ∈ closure (upperGraph Ω v) := by
      have h1 := hFc.image_closure ⟨z, hz, rfl⟩
      refine closure_mono ?_ h1
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨hy.1, hy.2.le⟩
    have hFu : F z ∈ closure (upperGraph Ω u) :=
      (hbd ⟨hFz, mem_prod.2 ⟨hzfr, mem_univ _⟩⟩).1
    have key := apply_combo_le_of_mem_closure_upperGraph hΩo hΩc hu hx hε0 hε1.le hFu
    simp only [hF] at key
    have hqz := hq_nonpos z hzcl
    have hwz : w z = s * u (ε • x + (1 - ε) • z) - δ + (k / 2 * ‖z - x‖ ^ 2 + c) := rfl
    have h3 : s * u (ε • x + (1 - ε) • z) ≤ s * (ε * u x) + w z := by
      have := mul_le_mul_of_nonneg_left key hs0.le
      rw [mul_add, ← mul_assoc s (1 - ε), hs1, one_mul] at this
      exact this
    have h4 : s * (ε * u x) < δ := by
      rw [hδ, mul_assoc]
      refine mul_lt_mul_of_pos_left ?_ hs0
      have : u x ≤ M := le_abs_self _
      nlinarith
    linarith
  -- comparison on `Ω` and the contradiction at `x`
  have hwv := le_of_mAMeasureGE_of_mAMeasureLE hΩo hΩb hv (hwc.mono subset_closure) hwMA hMv
    ha.le hdet hcl x hx
  have hwx : w x = s * u x - δ + c := by
    simp only [hw, hf, sub_self, norm_zero]
    have : ε • x + (1 - ε) • x = x := by
      rw [← add_smul]
      simp
    rw [this]
    ring
  have hsu : s * u x - δ ≥ u x - g / 2 := by
    have e1 : s * u x - u x = s * ε * u x := by
      have : s - 1 = s * ε := by
        have := hs1
        linarith
      linear_combination u x * this
    have h5 : ε * (2 * M + 1) ≤ g / 8 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (2 * M + 1))).1 hεg
      linarith
    have hsε : 0 ≤ s * ε := (mul_pos hs0 hε0).le
    have e2 : s * ε * (2 * M + 1) ≤ g / 2 := by
      have h6 : s * (ε * (2 * M + 1)) ≤ 2 * (ε * (2 * M + 1)) :=
        mul_le_mul_of_nonneg_right hs2 (by positivity)
      rw [mul_assoc]
      linarith
    have h7 : s * ε * (-M) ≤ s * ε * u x :=
      mul_le_mul_of_nonneg_left (neg_abs_le _) hsε
    rw [hδ]
    nlinarith
  have : w x > v x := by
    rw [hwx, hc]
    linarith
  linarith

/-! ### Corollaries -/

/-- Prop. 2.2 with boundary data in the sense of Definition 2.1: `u|_{∂Ω} = φ`, `v|_{∂Ω} = ψ`,
`φ ≤ ψ` on `∂Ω`. -/
theorem le_of_hasBdryValues [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {φ ψ : EuclideanSpace ℝ (Fin n) → EReal} {a b : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω) (hu : ConvexOn ℝ Ω u)
    (hv : ConvexOn ℝ Ω v) (ha : 0 < a) (hba : b ≤ a) (hGE : MongeAmpere.DetHessianGE Ω u a)
    (hLE : MongeAmpere.DetHessianLE Ω v b) (huφ : HasBdryValues Ω u φ)
    (hvψ : HasBdryValues Ω v ψ) (hφψ : ∀ z ∈ frontier Ω, φ z ≤ ψ z) : ∀ x ∈ Ω, u x ≤ v x :=
  le_of_detHessianGE_of_detHessianLE hΩo hΩc hΩb hu hv ha hba hGE hLE
    (bdryLE_of_hasBdryValues huφ hvψ hφψ)

/-- Prop. 2.2 with boundary data in the sense of Definition 2.5 ([S] p. 6): `u = φ`, `v = ψ` on
`∂Ω` and `φ ≤ ψ` give `u ≤ v`. -/
theorem le_of_hasBdryData [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {φ ψ : EuclideanSpace ℝ (Fin n) → EReal} {a b : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω) (hu : ConvexOn ℝ Ω u)
    (hv : ConvexOn ℝ Ω v) (ha : 0 < a) (hba : b ≤ a) (hGE : MongeAmpere.DetHessianGE Ω u a)
    (hLE : MongeAmpere.DetHessianLE Ω v b) (huφ : HasBdryData Ω u φ)
    (hvψ : HasBdryData Ω v ψ) (hφψ : ∀ z ∈ frontier Ω, φ z ≤ ψ z) : ∀ x ∈ Ω, u x ≤ v x :=
  le_of_detHessianGE_of_detHessianLE hΩo hΩc hΩb hu hv ha hba hGE hLE
    (bdryLE_of_hasBdryData huφ hvψ hφψ)

/-- Uniqueness ([S] p. 4): two convex viscosity solutions of `det D²u = a` (`a > 0`) with the
same boundary values in the sense of Definition 2.1 coincide. -/
theorem eqOn_of_hasBdryValues [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {φ : EuclideanSpace ℝ (Fin n) → EReal} {a : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω) (hu : ConvexOn ℝ Ω u)
    (hv : ConvexOn ℝ Ω v) (ha : 0 < a) (huGE : MongeAmpere.DetHessianGE Ω u a)
    (huLE : MongeAmpere.DetHessianLE Ω u a) (hvGE : MongeAmpere.DetHessianGE Ω v a)
    (hvLE : MongeAmpere.DetHessianLE Ω v a) (huφ : HasBdryValues Ω u φ)
    (hvφ : HasBdryValues Ω v φ) : EqOn u v Ω := fun x hx =>
  le_antisymm
    (le_of_hasBdryValues hΩo hΩc hΩb hu hv ha le_rfl huGE hvLE huφ hvφ (fun _ _ => le_rfl) x hx)
    (le_of_hasBdryValues hΩo hΩc hΩb hv hu ha le_rfl hvGE huLE hvφ huφ (fun _ _ => le_rfl) x hx)

end MongeAmpere.BoundaryViscosity

end
