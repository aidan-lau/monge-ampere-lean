/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.InteriorC2Alpha.Applications.ViscosityOfAlexandrov
public import MongeAmpere.InteriorC2Alpha.Applications.OneDimensionalCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Caffarelli's interior estimate in dimension `d = 1`

The library's Theorem 2 needs `n ≥ 2`. On the line, `det D²V = V''`: a viscosity solution of
`V'' = Fb` (`Fb` continuous, positive) agrees near each point `x₀` with `k ∘ π`, where
`k'' = Fb` (`local_rep`: `k` is a double primitive of `Fb` plus the affine function matching `V`
at `x₀ ± r`; strict comparison with `k ± ε((t - t₀)² - r²)` and `ε → 0`). Hence `V ∈ C²` with
`D²V = Fb ⊗ π ⊗ π`, so `‖D²V‖ ≤ Λ` and `[D²V]_γ ≤ K` (`core_one`).
-/

public section

open MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology ContDiff

namespace MongeAmpere.InteriorC2Alpha

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- A viscosity solution of `V'' = Fb` on the line is locally `k ∘ π` with `k'' = Fb ∘ ι`. -/
theorem local_rep {G : Set E1} {V Fb : E1 → ℝ} (hG : IsOpen G) (hVc : ContinuousOn V G)
    (hGE : MongeAmpere.DetHessianGEFun G V Fb)
    (hLE : MongeAmpere.DetHessianLEFun G V Fb) (hFbc : Continuous Fb)
    (hFbpos : ∀ x, 0 < Fb x) {x₀ : E1} (hx₀ : x₀ ∈ G) :
    ∃ k k' k'' : ℝ → ℝ, (∀ t, HasDerivAt k (k' t) t) ∧ (∀ t, HasDerivAt k' (k'' t) t) ∧
      (∀ t, k'' t = Fb (t • e1)) ∧ Continuous k'' ∧ V =ᶠ[𝓝 x₀] fun y => k (π1 y) := by
  obtain ⟨R, hR, hRG⟩ := Metric.isOpen_iff.1 hG x₀ hx₀
  set r := R / 2 with hrdef
  have hr0 : 0 < r := half_pos hR
  have hcb : closedBall x₀ r ⊆ G := (closedBall_subset_ball (half_lt_self hR)).trans hRG
  set t₀ := π1 x₀ with ht₀
  set f : ℝ → ℝ := fun t => Fb (t • e1) with hf
  have hfc : Continuous f := hFbc.comp (continuous_id.smul continuous_const)
  have hFbf : ∀ y : E1, Fb y = f (π1 y) := fun y => by
    simp only [hf]; rw [← eq_smul_e1]
  set h : ℝ → ℝ := fun t => ∫ τ in t₀..t, f τ with hh
  have hhd : ∀ t, HasDerivAt h (f t) t := fun t =>
    (hfc.integral_hasStrictDerivAt t₀ t).hasDerivAt
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun t => (hhd t).continuousAt
  set w : ℝ → ℝ := fun t => ∫ s in t₀..t, h s with hw
  have hwd : ∀ t, HasDerivAt w (h t) t := fun t =>
    (hhc.integral_hasStrictDerivAt t₀ t).hasDerivAt
  obtain ⟨α, β, hp, hm⟩ : ∃ α β : ℝ, w (t₀ + r) + α + β * r = V ((t₀ + r) • e1) ∧
      w (t₀ - r) + α - β * r = V ((t₀ - r) • e1) := by
    refine ⟨((V ((t₀ + r) • e1) - w (t₀ + r)) + (V ((t₀ - r) • e1) - w (t₀ - r))) / 2,
      ((V ((t₀ + r) • e1) - w (t₀ + r)) - (V ((t₀ - r) • e1) - w (t₀ - r))) / (2 * r), ?_, ?_⟩
    · field_simp; ring
    · field_simp; ring
  have hkd : ∀ c t : ℝ, HasDerivAt
      (fun t => w t + α + β * (t - t₀) + c * ((t - t₀) ^ 2 - r ^ 2))
      (h t + β + c * (2 * (t - t₀))) t := fun c t => by
    have h1 := ((hwd t).add_const α).add (((hasDerivAt_id' t).sub_const t₀).const_mul β)
    have h2 := ((HasDerivAt.fun_pow ((hasDerivAt_id' t).sub_const t₀) 2).sub_const
      (r ^ 2)).const_mul c
    exact (h1.add h2).congr_deriv (by push_cast; ring)
  have hk'd : ∀ c t : ℝ, HasDerivAt (fun t => h t + β + c * (2 * (t - t₀)))
      (f t + 2 * c) t := fun c t => by
    have := ((hhd t).add_const β).add
      ((((hasDerivAt_id' t).sub_const t₀).const_mul 2).const_mul c)
    exact this.congr_deriv (by ring)
  have hk''c : ∀ c : ℝ, Continuous fun t => f t + 2 * c := fun c => hfc.add continuous_const
  -- boundary values on the sphere `{x₀ ± r e₁}`
  have hsph : ∀ y ∈ sphere x₀ r, ∀ c : ℝ,
      w (π1 y) + α + β * (π1 y - t₀) + c * ((π1 y - t₀) ^ 2 - r ^ 2) = V y := by
    intro y hy c
    have hn : |π1 y - t₀| = r := by
      rw [mem_sphere, dist_eq_norm, norm_eq_abs_π1, map_sub] at hy
      exact hy
    have hq : (π1 y - t₀) ^ 2 - r ^ 2 = 0 := by rw [← sq_abs, hn]; ring
    rw [hq, mul_zero, add_zero]
    rcases (abs_eq hr0.le).1 hn with h1 | h1
    · have hy' : y = (t₀ + r) • e1 := by
        rw [eq_smul_e1 y]; congr 1; linarith
      rw [h1, hy', show π1 ((t₀ + r) • e1) = t₀ + r by simp]
      exact hp
    · have hy' : y = (t₀ - r) • e1 := by
        rw [eq_smul_e1 y]; congr 1; linarith
      rw [h1, hy', show π1 ((t₀ - r) • e1) = t₀ - r by simp]
      linarith [hm]
  -- two-sided comparison
  have hlow : ∀ ε > 0, ∀ y ∈ ball x₀ r,
      w (π1 y) + α + β * (π1 y - t₀) + ε * ((π1 y - t₀) ^ 2 - r ^ 2) ≤ V y := by
    intro ε hε
    refine le_of_detHessianLEFun_ball hLE hcb hVc (hkd ε) (hk'd ε) (hk''c ε)
      (fun t => by have := hFbpos (t • e1); simp only [hf]; linarith)
      (fun y _ => by rw [hFbf y]; linarith) (fun y hy => (hsph y hy ε).le)
  have hup : ∀ ε > 0, ∀ y ∈ ball x₀ r,
      V y ≤ w (π1 y) + α + β * (π1 y - t₀) + -ε * ((π1 y - t₀) ^ 2 - r ^ 2) := by
    intro ε hε
    refine le_of_detHessianGEFun_ball hGE hcb hVc (hkd (-ε)) (hk'd (-ε)) (hk''c (-ε))
      (fun y _ => by rw [hFbf y]; linarith) (fun y hy => (hsph y hy (-ε)).ge)
  refine ⟨fun t => w t + α + β * (t - t₀) + 0 * ((t - t₀) ^ 2 - r ^ 2),
    fun t => h t + β + 0 * (2 * (t - t₀)), fun t => f t + 2 * 0, hkd 0, hk'd 0,
    fun t => by simp [hf], hk''c 0, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr0)] with y hy
  simp only [zero_mul, add_zero]
  set K0 := w (π1 y) + α + β * (π1 y - t₀)
  set Q := (π1 y - t₀) ^ 2 - r ^ 2
  by_contra hne
  have hδ : 0 < |V y - K0| := abs_pos.2 (sub_ne_zero.2 hne)
  set ε := |V y - K0| / (2 * (|Q| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have h1 := hlow ε hε0 y hy
  have h2 := hup ε hε0 y hy
  have hεQ : ε * |Q| < |V y - K0| := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg Q]
  have : |V y - K0| ≤ ε * |Q| := by
    rw [abs_le]
    constructor
    · nlinarith [neg_abs_le Q, le_abs_self Q]
    · nlinarith [neg_abs_le Q, le_abs_self Q]
  linarith

theorem norm_smulRight_π1_le (c : ℝ) : ‖(c • π1).smulRight π1‖ ≤ |c| := by
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
  have h1 := norm_π1_le
  have h0 := norm_nonneg π1
  calc |c| * ‖π1‖ * ‖π1‖ ≤ |c| * 1 * 1 := by gcongr
    _ = |c| := by ring

/-- `d = 1`: the pointwise interior estimate with `C = max Λ K`. -/
theorem core_one {lam Λ D : ℝ} {γ K : ℝ≥0} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
    (hγ : γ ∈ Ioo (0 : ℝ≥0) 1) (ϱ' : ℝ) (_hϱ' : 0 < ϱ') :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Set E1) (V F : E1 → ℝ),
      IsOpen G → Convex ℝ G → ball 0 1 ⊆ G → G ⊆ ball 0 D →
      ConvexOn ℝ G V → ContinuousOn V (closure G) → (∀ x ∈ frontier G, V x = 0) →
      (∀ x ∈ G, lam ≤ F x ∧ F x ≤ Λ) → HolderNormLE 0 γ G F K →
      IsMongeAmpereMeasure G V (volume.withDensity fun x => ENNReal.ofReal (F x)) →
      ∀ x ∈ G, ϱ' < infDist x (frontier G) → ∀ y ∈ G, ϱ' < infDist y (frontier G) →
        ContDiffAt ℝ 2 V x ∧ ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ V) y‖ ≤ C * dist x y ^ (γ : ℝ) := by
  refine ⟨max Λ K, le_max_of_le_left (hlam.le.trans hlamΛ), ?_⟩
  intro G V F hG hGc hB1 hBD hV hVc hV0 hFb hFh hMA x hx _ y hy _
  have hFc : ContinuousOn F G := (Compat.holderNormLE_zero_iff.1 hFh).1
  obtain ⟨hGE, hLE⟩ := detHessianFun_of_isMongeAmpereMeasure hG hV hFc
    (fun z hz => hlam.trans_le (hFb z hz).1) hMA
  obtain ⟨Fb, hFFb, hFbb, hFbh⟩ := exists_clamped_extension hγ hlamΛ hFh hFb
  have hFbc : Continuous Fb := by
    have hH : HolderWith K γ Fb := by
      rw [← holderOnWith_univ]
      exact Compat.holderOnWith_of_dist_le fun x _ y _ => by
        rw [Real.dist_eq]; exact hFbh x y
    exact hH.continuous hγ.1
  have hrep : ∀ z ∈ G, ContDiffAt ℝ 2 V z ∧
      fderiv ℝ (fderiv ℝ V) z = (Fb z • π1).smulRight π1 := by
    intro z hz
    obtain ⟨k, k', k'', hk, hk', hk''e, hk''c, hev⟩ := local_rep hG (hVc.mono subset_closure)
      (detHessianGEFun_congr hGE hFFb) (detHessianLEFun_congr hLE hFFb) hFbc
      (fun w => hlam.trans_le (hFbb w).1) hz
    have hk2 := contDiff_two_of_hasDerivAt hk hk' hk''c
    refine ⟨(hk2.comp π1.contDiff).contDiffAt.congr_of_eventuallyEq hev, ?_⟩
    rw [hev.fderiv.fderiv_eq, fderiv_fderiv_comp_π1 hk hk', hk''e, ← eq_smul_e1]
  obtain ⟨hcx, hDx⟩ := hrep x hx
  obtain ⟨-, hDy⟩ := hrep y hy
  refine ⟨hcx, ?_, ?_⟩
  · rw [hDx]
    refine (norm_smulRight_π1_le _).trans ?_
    rw [← hFFb hx, abs_of_pos (hlam.trans_le (hFb x hx).1)]
    exact (hFb x hx).2.trans (le_max_left _ _)
  · have e : fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ V) y =
        ((Fb x - Fb y) • π1).smulRight π1 := by
      rw [hDx, hDy]
      ext v w
      simp [sub_mul]
    rw [e]
    refine (norm_smulRight_π1_le _).trans ((hFbh x y).trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right Λ K)
      (Real.rpow_nonneg dist_nonneg _)

end MongeAmpere.InteriorC2Alpha

end
