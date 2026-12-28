/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Global.PointwiseEstimateRotation
public import MongeAmpere.Boundary.Global.SavinSettingGeometry
public import MongeAmpere.Compat.Viscosity

/-!
# Savin's Theorem 7.1 in the shape of `PointwiseC2AlphaSep`

Source: Savin, JAMS 2013 (arXiv 1101.5436), Theorem 7.1 (pp. 27–28).

* `pointwiseC2AlphaBoundAt_of_quadraticApproximation`: for a fixed unit `e` and data `ρ, λ, Λ, M`,
  there is `C` with `PointwiseC2AlphaBoundAt (m+1) α ρ λ Λ M C e`. From
  `BoundaryExpansion.exists_pointwise_c2Alpha_of_quadraticApproximation` (with `μ = min ρ 1`,
  `M_q = M_p = M`, quadratic forms `q/2`, `p/2`):
  - classical → viscosity (`MABridge`), `SavinSetting` from (7.1)–(7.4);
  - `f(0)` replaced by `f₀` (`0 ∉ Ω`, so `f` may be changed at `0`);
  - the face bounds `μ |y|² ≤ p(y, y)/2 ≤ μ⁻¹ |y|²` from `face_bounds`;
  - from `Ω ∩ B_{r₁}` to `Ω ∩ B_ρ`: `0 ≤ u ≤ ρ⁻³` there (`le_of_sep_upper`), so the error is
    bounded by a constant, absorbed into `C |x|^{2+α}` for `|x| ≥ r₁`;
  - `c = 0`, `b = 0`.
* `pointwiseC2AlphaSep_of_quadraticApproximation`: **[S] Thm 7.1** in the form
  `PointwiseC2AlphaSep d α` (lower separation on all of `∂Ω`, see
  `Boundary/Global/PointwiseEstimateRotation.lean`), constants uniform in `e` by
  `pointwiseC2AlphaBoundSep_of_at` (rotation), conditional only on the premise
  `QuadraticApproximation`.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.GlobalRegularity

open MongeAmpere.BoundaryLocalization MongeAmpere.BoundaryExpansion

/-- The premise of the adapter: `QuadraticApproximation` (Savin's Lemma 7.5) for all data
`0 < λ ≤ Λ`, `0 < μ ≤ 1` and all `k > 0`. -/
@[expose] def QuadraticApproximationFamily (m : ℕ) (α : ℝ) : Prop :=
  ∀ lam Λ μ : ℝ, 0 < lam → lam ≤ Λ → 0 < μ → μ ≤ 1 → ∀ k > 0, QuadraticApproximation m k α lam Λ μ

theorem half_smul_apply {m : ℕ} (B : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    ((1 / 2 : ℝ) • B) v v = B v v / 2 := by
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- **[S] Thm 7.1 for a fixed inner normal** (global-separation form), from
`exists_pointwise_c2Alpha_of_quadraticApproximation`. -/
theorem pointwiseC2AlphaBoundAt_of_quadraticApproximation {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1)
    (h75 : QuadraticApproximationFamily m α) {e : EuclideanSpace ℝ (Fin (m + 1))} (he : ‖e‖ = 1)
    {ρ lam Λ M : ℝ} (hρ : 0 < ρ) (hlam : 0 < lam) (hlΛ : lam ≤ Λ) (hM : 0 ≤ M) :
    ∃ C : ℝ, PointwiseC2AlphaBoundAt (m + 1) α ρ lam Λ M C e := by
  set μ := min ρ 1 with hμdef
  have hμ : 0 < μ := lt_min hρ one_pos
  have hμ1 : μ ≤ 1 := min_le_right _ _
  have hμρ : μ ≤ ρ := min_le_left _ _
  obtain ⟨C, hC, r₁, hr₁, H⟩ :=
    exists_pointwise_c2Alpha_of_quadraticApproximation hμ hlam hα hα1
        (h75 lam Λ μ hlam hlΛ hμ hμ1) he ρ hρ M M M hM hM hM
  set U := ρ⁻¹ * (1 / ρ) ^ 2 with hU
  set K := U + C * ρ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hrp : 0 < r₁ ^ (2 + α) := by positivity
  refine ⟨C + K / r₁ ^ (2 + α), ?_⟩
  intro Ω u f f₀ q p hΩo hΩc hball hsub hconv hcont hC2 hdet hfb hnn hu0 hslope hsep hf0l hf0u
    hfH hq hp hqe hpe
  have hconvΩ : ConvexOn ℝ Ω u := hconv.subset subset_closure hΩc
  have hΛ0 : 0 < Λ := hlam.trans_le hlΛ
  have hS : SavinSetting ρ μ lam Λ e Ω u :=
    { norm_e := he
      rho_pos := hρ
      mu_pos := hμ
      mu_le_one := hμ1
      lam_pos := hlam
      isOpen := hΩo
      convex := hΩc
      ball_subset := hball
      inner_pos := fun x hx => (hsub hx).1
      norm_lt := fun x hx => by rw [one_div]; exact mem_ball_zero_iff.1 (hsub hx).2
      continuousOn := hcont
      convexOn := hconv
      detGE := Compat.detHessianGE_of_le_det_hessianMatrix hΩo hΩc hconvΩ hC2 hlam
        fun x hx => by rw [hdet x hx]; exact (hfb x hx).1
      detLE := Compat.detHessianLE_of_det_hessianMatrix_le hΩo hΩc hconvΩ hC2 hΛ0
        fun x hx => by rw [hdet x hx]; exact (hfb x hx).2
      nonneg := hnn
      zero := hu0
      tangent := hslope
      sep_lower := fun x hx =>
        (mul_le_mul_of_nonneg_right hμρ (sq_nonneg _)).trans (hsep x hx).1
      sep_upper := fun x hx hxn => ((hsep x hx).2 hxn).trans
        (mul_le_mul_of_nonneg_right (inv_anti₀ hμ hμρ) (sq_nonneg _)) }
  -- `f` with the value `f₀` at `0 ∉ Ω`
  set f' : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x => if x = 0 then f₀ else f x with hf'def
  have hf'Ω : ∀ x ∈ Ω, f' x = f x := fun x hx => by
    have : x ≠ 0 := fun h => hS.zero_not_mem (h ▸ hx)
    simp only [hf'def, this, ite_false]
  have hf'0 : f' 0 = f₀ := by simp only [hf'def, ite_true]
  have hdet' : ∀ x ∈ Ω, (hessianMatrix u x).det = f' x := fun x hx => by
    rw [hf'Ω x hx, hdet x hx]
  have hcf : ContinuousOn f' Ω := (continuousOn_det_hessianMatrix hΩo hC2).congr fun x hx => by
    change f' x = (hessianMatrix u x).det
    rw [hdet' x hx]
  have hfb' : ∀ x ∈ Ω, lam ≤ f' x ∧ f' x ≤ Λ := fun x hx => by rw [hf'Ω x hx]; exact hfb x hx
  obtain ⟨hGE, hLE⟩ := Compat.detHessianFun_of_det_hessianMatrix_eq hΩo hΩc hconvΩ hC2 hcf
    (fun x hx => hlam.trans_le (hfb' x hx).1) hdet'
  have hhalf : ∀ B : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ,
      ‖B‖ ≤ M → ‖(1 / 2 : ℝ) • B‖ ≤ M := fun B hB => by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith [norm_nonneg B]
  have hp' : ∀ x ∈ frontier Ω, ‖x‖ < ρ →
      |u x - ((1 / 2 : ℝ) • p) (tanPart e x) (tanPart e x)| ≤ M * ‖x‖ ^ (2 + α) :=
    fun x hx hxr => by
      rw [half_smul_apply]; exact hpe x ⟨hx, mem_ball_zero_iff.2 hxr⟩
  have hsep' : ∀ x ∈ frontier Ω, ⟪x, e⟫ ≤ ρ → ρ * ‖x‖ ^ 2 ≤ u x ∧ u x ≤ ρ⁻¹ * ‖x‖ ^ 2 :=
    fun x hx hxn => ⟨(hsep x hx).1, (hsep x hx).2 hxn⟩
  have hface := fun x => face_bounds hS hα hM hsep' hp' (inner_tanPart he x)
  obtain ⟨A, hAs, -, hAd, hAn, hloc⟩ := H Ω u f' ((1 / 2 : ℝ) • q) ((1 / 2 : ℝ) • p) hS hGE hLE
    hfb' (fun x hx hxr => by
      rw [hf'Ω x hx, hf'0]; exact hfH x ⟨hx, mem_ball_zero_iff.2 hxr⟩)
    (hhalf q hq) (hhalf p hp)
    (fun x hx hxr => by
      rw [half_smul_apply]; exact hqe x ⟨hx, mem_ball_zero_iff.2 hxr⟩)
    hp'
    (fun x => (mul_le_mul_of_nonneg_right hμρ (sq_nonneg _)).trans (hface x).1)
    (fun x => (hface x).2.trans
      (mul_le_mul_of_nonneg_right (inv_anti₀ hμ hμρ) (sq_nonneg _)))
  refine ⟨0, 0, A, hAs, by rw [hAd, hf'0], hAn.trans (le_add_of_nonneg_right (by positivity)),
    fun x hx => ?_⟩
  simp only [inner_zero_left, zero_add]
  have hxρ : ‖x‖ < ρ := mem_ball_zero_iff.1 hx.2
  have hpow : 0 ≤ ‖x‖ ^ (2 + α) := by positivity
  rcases lt_or_ge ‖x‖ r₁ with h | h
  · refine (hloc x hx.1 h).trans ?_
    have : 0 ≤ K / r₁ ^ (2 + α) * ‖x‖ ^ (2 + α) := by positivity
    rw [add_mul]; linarith
  · have hu0x : 0 ≤ u x := hnn x (subset_closure hx.1)
    have hux : u x ≤ U := le_of_sep_upper hS hm (fun y hy hyn => (hsep y hy).2 hyn) hx.1
      ((hS.inner_le_norm x).trans hxρ.le)
    have hAx : |⟪A x, x⟫| ≤ C * ρ ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h1 := A.le_opNorm x
      have h2 : ‖A x‖ * ‖x‖ ≤ C * ‖x‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right hAn (norm_nonneg _)))
          (norm_nonneg _)
      have h3 : C * ‖x‖ * ‖x‖ ≤ C * ρ * ρ := by
        have := norm_nonneg x
        gcongr
      nlinarith
    have hbd : |u x - ⟪A x, x⟫ / 2| ≤ K := by
      rw [abs_le] at hAx ⊢
      constructor <;> linarith [hAx.1, hAx.2]
    have hr : r₁ ^ (2 + α) ≤ ‖x‖ ^ (2 + α) := Real.rpow_le_rpow hr₁.le h (by linarith)
    calc |u x - ⟪A x, x⟫ / 2| ≤ K := hbd
      _ = K / r₁ ^ (2 + α) * r₁ ^ (2 + α) := by field_simp
      _ ≤ K / r₁ ^ (2 + α) * ‖x‖ ^ (2 + α) := by gcongr
      _ ≤ (C + K / r₁ ^ (2 + α)) * ‖x‖ ^ (2 + α) := by
        rw [add_mul]; linarith [mul_nonneg hC.le hpow]

/-- **Savin, Theorem 7.1** ([S] pp. 27–28) in the form `PointwiseC2AlphaSep d α` (lower quadratic
separation on all of `∂Ω`; constants uniform in the unit normal `e`), for `d ≥ 2`,
`0 < α < 1`, conditional only on the premise `QuadraticApproximation` (Savin's Lemma 7.5) for
`d = m + 1`. -/
theorem pointwiseC2AlphaSep_of_quadraticApproximation {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1)
    (h75 : ∀ m : ℕ, m + 1 = d → QuadraticApproximationFamily m α) : PointwiseC2AlphaSep d α := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  intro ρ lam Λ M hρ hlam hlΛ hM
  set e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1 with he₀def
  have he₀ : ‖e₀‖ = 1 := by simp [he₀def]
  obtain ⟨C, hC⟩ :=
    pointwiseC2AlphaBoundAt_of_quadraticApproximation
        (by omega) hα hα1 (h75 m rfl) he₀ hρ hlam hlΛ hM
  exact ⟨C, pointwiseC2AlphaBoundSep_of_at he₀ hC⟩

end MongeAmpere.GlobalRegularity

end
