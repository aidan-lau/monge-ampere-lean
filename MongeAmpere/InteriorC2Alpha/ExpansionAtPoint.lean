/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.InteriorC2Alpha.SecondNormalization
public import MongeAmpere.InteriorC2Alpha.HessianOfPointwiseExpansion
import MongeAmpere.InteriorC2Alpha.FirstNormalization
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Theorem 2, Step 3: the expansion at `x₀`

Step 3 (`w2p:thm2:step3`) of the proof of Theorem 2 (`w2p:thm:2`), combined with Steps 1 and 2: at a
point `x₀` whose section `S = S_h(x₀)` (cut by a supporting plane) is compactly contained, small
(`diam S ≤ η`) and contains `B_r(x₀)`, Lemma I applied to the twice normalized pair `(Ω₀, u₀)` gives
a quadratic polynomial `P_{x₀}` with `|u(x) - P_{x₀}(x)| ≤ C₀ |x - x₀|^{2+α}` for `|x - x₀| < r₀`
and `‖D²P_{x₀}‖ ≤ B`, where `K = C₁^{1/2} (4n/r) / μ^{1/2}` bounds `‖L⁻¹‖`, `r₀ = 1/(C_Π K)`,
`C₀ = μ (h/m₁) C_I K^{2+α}` and `B = μ (h/m₁) K² C_I` do not depend on `x₀`.

The source bounds `c_a⁻¹ ≤ λ₂^{1/n} ‖A⁻¹‖²`; here `c_a⁻¹ ≤ h/m₁` comes from
`c_a h = -min ũ ≥ m₁` (`NearUnitSolution.le_neg_sectM₁_zero`, the bound `u(0) ≤ -m₁` of Section 3).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- **Theorem 2, Steps 1–3** (`w2p:thm2:step1`, `w2p:thm2:step2`, `w2p:thm2:step3`). `hI` is
the conclusion of Lemma I (`exists_quadratic_expansion_at_zero`) for the constants `δ_T`, `E_T`,
`C_Π`, `C_I`. Graph
dependencies: `w2p:lem:I`, `w2p:thm2:step2`, `w2p:thm2:step1`. -/
theorem exists_quadratic_expansion_at_point (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n)
    {α δT ET CPi CI : ℝ}
    (hα0 : 0 < α) (hCPi : 1 ≤ CPi)
    (hI : ∀ (Ω₀ : Set (E n)) (u₀ f₀ : (E n) → ℝ) (E₀ : ℝ), IsNearParaboloid δT (1 / 2) Ω₀ u₀ →
        MongeAmpere.DetHessianGEFun Ω₀ u₀ f₀ → MongeAmpere.DetHessianLEFun Ω₀ u₀ f₀ →
            ContinuousOn f₀ Ω₀ →
        (∀ y ∈ Ω₀, |f₀ y - 1| ≤ E₀ * ‖y‖ ^ α) → E₀ * (2 * CPi) ^ α ≤ ET →
        ∃ (a : ℝ) (b : E n) (H : (E n) →L[ℝ] (E n)), (∀ v w, ⟪H v, w⟫_ℝ = ⟪v, H w⟫_ℝ) ∧
          (∀ y : E n, ‖y‖ < 1 / CPi →
            |u₀ y - (a + ⟪b, y⟫_ℝ + ⟪H y, y⟫_ℝ / 2)| ≤ CI * ‖y‖ ^ (2 + α)) ∧
          |a| + ‖b‖ + ‖H‖ ≤ CI)
    {Ω : Set (E n)} {f u : (E n) → ℝ} {lam₁ F : ℝ} (hlam₁ : 0 < lam₁) (hF : 0 ≤ F)
    (hΩo : IsOpen Ω) (hcv : ConvexOn ℝ Ω u) (hf_cont : ContinuousOn f Ω)
    (hf_lb : ∀ x ∈ Ω, lam₁ ≤ f x) (hf_hol : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ F * dist x y ^ α)
    (hge : MongeAmpere.DetHessianGEFun Ω u f) (hle : MongeAmpere.DetHessianLEFun Ω u f)
    {ε μ σ η h r : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hμ : 0 < μ) (hμ₇ : μ ≤ lem7μ CP n)
    (hμc : μ ≤ 4 * sectC CP n) (hθ : lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ)) ≤ σ)
    (hσ : σ ≤ 1 / 64) (hδ : σ + 2 * ε ≤ δT) (hδ4 : δT ≤ 1 / 4) (hη : 0 ≤ η)
    (hFε : F / lam₁ * η ^ α ≤ ε) (hFE : F / lam₁ * η ^ α * (2 * CPi) ^ α ≤ ET)
    {x₀ p : E n} (hx₀ : x₀ ∈ Ω) (hp : IsSupportingAt Ω u x₀ p) (hh : 0 < h) (hr : 0 < r)
    (hSb : Bornology.IsBounded (sectionOf Ω u p (u x₀ - ⟪p, x₀⟫_ℝ + h)))
    (hScl : closure (sectionOf Ω u p (u x₀ - ⟪p, x₀⟫_ℝ + h)) ⊆ Ω)
    (hSd : Metric.diam (sectionOf Ω u p (u x₀ - ⟪p, x₀⟫_ℝ + h)) ≤ η)
    (hball : ball x₀ r ⊆ sectionOf Ω u p (u x₀ - ⟪p, x₀⟫_ℝ + h)) :
    ∃ (c' : ℝ) (p' : E n) (A' : (E n) →L[ℝ] (E n)), (∀ v w, ⟪A' v, w⟫_ℝ = ⟪v, A' w⟫_ℝ) ∧
      (∀ x, ‖x - x₀‖ < 1 / (CPi * (Real.sqrt (sectC₁ CP n) * (4 * n / r) / Real.sqrt μ)) →
        |u x - quadPoly c' p' A' x| ≤ μ * (h / sectM₁ n) * CI *
          (Real.sqrt (sectC₁ CP n) * (4 * n / r) / Real.sqrt μ) ^ (2 + α) *
            ‖x - x₀‖ ^ (2 + α)) ∧
      ‖A'‖ ≤
        μ * (h / sectM₁ n) * (Real.sqrt (sectC₁ CP n) * (4 * n / r) / Real.sqrt μ) ^ 2 * CI := by
  have : NeZero n := ⟨by omega⟩
  set S := sectionOf Ω u p (u x₀ - ⟪p, x₀⟫_ℝ + h) with hSdef
  have hSΩ : S ⊆ Ω := sep_subset _ _
  have hfx₀ : lam₁ ≤ f x₀ := hf_lb x₀ hx₀
  have hfx₀' : 0 < f x₀ := hlam₁.trans_le hfx₀
  -- the oscillation of `f` on `S`
  have hosc : ∀ x ∈ S, |f x - f x₀| ≤ F / lam₁ * η ^ α * f x₀ := fun x hx => by
    have hd : dist x x₀ ≤ η := (dist_le_diam_of_mem hSb hx
      (hball (mem_ball_self hr))).trans hSd
    have h1 := hf_hol x (hSΩ hx) x₀ hx₀
    have h2 : F * dist x x₀ ^ α ≤ F * η ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd hα0.le) hF
    have h3 : F * η ^ α ≤ F / lam₁ * η ^ α * f x₀ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlam₁]
      have : 0 ≤ F * η ^ α := mul_nonneg hF (Real.rpow_nonneg hη _)
      nlinarith
    linarith
  have hfS : ∀ x ∈ S, |f x / f x₀ - 1| ≤ ε := fun x hx => by
    rw [show f x / f x₀ - 1 = (f x - f x₀) / f x₀ by field_simp, abs_div, abs_of_pos hfx₀',
      div_le_iff₀ hfx₀']
    exact (hosc x hx).trans (mul_le_mul_of_nonneg_right hFε hfx₀'.le)
  -- Step 1
  obtain ⟨A, b, c, v, hc, hu, hH, hy₀, hvy₀, hmin, hge₁, hle₁, hAinv, hA⟩ :=
    first_normalization hn hΩo hcv (fun x hx => hlam₁.trans_le
        (hf_lb x hx)) hge hle hε hε2 hx₀ hp hh
      hSb hScl hfS
  set y₀ := A x₀ + b with hy₀def
  have hAr := hA r hr hball
  have hch : sectM₁ n ≤ c * h := by
    have h1 := hH.le_neg_sectM₁_zero
    have h2 := hmin 0 (subset_closure hH.zero_mem)
    linarith
  have hcinv : c⁻¹ ≤ h / sectM₁ n := by
    rw [inv_le_comm₀ hc (div_pos hh (sectM₁_pos n)), inv_div, div_le_iff₀ hh]
    linarith
  have hf₁ : ∀ X ∈ (fun x => A x + b) '' S, |f (A.symm (X - b)) / f x₀ - 1| ≤ ε := by
    rintro _ ⟨x, hx, rfl⟩
    simpa using hfS x hx
  -- Step 2
  obtain ⟨T, Ω₀, hTs, hTn, hTn', hΩ₀, hN, hge₀, hle₀⟩ :=
    second_normalization hn hCP hH hy₀ hmin hge₁ hle₁ hf₁ hμ hμ₇ hθ hσ hδ hδ4
  -- the map `L = μ^{1/2} A⁻¹ T` and the identity `u(x₀ + L y) = ℓ + (μ/c) u₀(y)`
  set L : (E n) →L[ℝ] (E n) := Real.sqrt μ • ((A.symm : (E n) →L[ℝ] (E n)).comp T) with hL
  have hLapp : ∀ y, A.symm (y₀ + Real.sqrt μ • T y - b) = x₀ + L y := fun y => by
    simp only [hL, hy₀def, smul_apply, coe_comp, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe]
    rw [show A x₀ + b + Real.sqrt μ • T y - b = A x₀ + Real.sqrt μ • T y by abel, map_add,
      map_smul, ContinuousLinearEquiv.symm_apply_apply]
  have hAL : ∀ y, A (x₀ + L y) + b = y₀ + Real.sqrt μ • T y := fun y => by
    rw [← hLapp, ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  set K := Real.sqrt (sectC₁ CP n) * (4 * n / r) / Real.sqrt μ with hKdef
  have hK0 : 0 < K := by
    have := hCP.one_le_C₁
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  have hLK : ∀ y, ‖y‖ ≤ K * ‖L y‖ := fun y => by
    have h1 := hTn' y
    have h2 : ‖T y‖ ≤ ‖(A : (E n) →L[ℝ] (E n))‖ * ‖A.symm (T y)‖ := by
      have := le_opNorm (A : (E n) →L[ℝ] (E n)) (A.symm (T y))
      simpa using this
    have h3 : ‖L y‖ = Real.sqrt μ * ‖A.symm (T y)‖ := by
      simp [hL, norm_smul, abs_of_pos hsμ]
    rw [h3, hKdef, div_mul_eq_mul_div, le_div_iff₀ hsμ]
    have hC := Real.sqrt_nonneg (sectC₁ CP n)
    calc ‖y‖ * Real.sqrt μ ≤ Real.sqrt (sectC₁ CP n) * ‖T y‖ * Real.sqrt μ := by gcongr
      _ ≤ Real.sqrt (sectC₁ CP n) * (‖(A : (E n) →L[ℝ] (E n))‖ * ‖A.symm (T y)‖) *
          Real.sqrt μ := by gcongr
      _ ≤ Real.sqrt (sectC₁ CP n) * (4 * n / r * ‖A.symm (T y)‖) * Real.sqrt μ := by gcongr
      _ = _ := by ring
  have hLη : ∀ y, ‖L y‖ ≤ η * ‖y‖ := fun y => by
    have h3 : ‖L y‖ = Real.sqrt μ * ‖A.symm (T y)‖ := by
      simp [hL, norm_smul, abs_of_pos hsμ]
    have h4 : ‖A.symm (T y)‖ ≤ η / 2 * ‖T y‖ := by
      have := le_opNorm (A.symm : (E n) →L[ℝ] (E n)) (T y)
      simp only [ContinuousLinearEquiv.coe_coe] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      linarith
    have hc0 := hCP.c_pos
    have h5 := hTn y
    have h6 : Real.sqrt μ ≤ 2 * Real.sqrt (sectC CP n) := by
      rw [show 2 * Real.sqrt (sectC CP n) = Real.sqrt (4 * sectC CP n) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.sqrt_le_sqrt hμc
    have hsc : 0 < Real.sqrt (sectC CP n) := Real.sqrt_pos.2 hc0
    rw [h3]
    calc Real.sqrt μ * ‖A.symm (T y)‖ ≤ Real.sqrt μ * (η / 2 * ‖T y‖) := by gcongr
      _ ≤ Real.sqrt μ * (η / 2 * (‖y‖ / (2 * Real.sqrt (sectC CP n)))) := by gcongr
      _ = η / 2 * ‖y‖ * (Real.sqrt μ / (2 * Real.sqrt (sectC CP n))) := by ring
      _ ≤ η / 2 * ‖y‖ * 1 := by
          gcongr
          rw [div_le_one (by positivity)]; exact h6
      _ ≤ η * ‖y‖ := by nlinarith [norm_nonneg y]
  set u₀ : (E n) → ℝ := fun y => μ⁻¹ * (v (y₀ + Real.sqrt μ • T y) - v y₀) with hu₀
  have hux : ∀ y, u (x₀ + L y) = u x₀ + ⟪p, L y⟫_ℝ + μ / c * u₀ y := fun y => by
    have h1 := hu (x₀ + L y)
    rw [hAL, add_sub_cancel_left] at h1
    simp only [hu₀, hvy₀]
    rw [h1]
    field_simp
    ring
  -- Lemma I
  set f₀ : (E n) → ℝ := fun y => f (A.symm (y₀ + Real.sqrt μ • T y - b)) / f x₀ with hf₀
  have hmemS : ∀ y ∈ Ω₀, x₀ + L y ∈ S := fun y hy => by
    obtain ⟨x, hx, hxe⟩ := hΩ₀ y hy
    rw [← hLapp, ← hxe]
    simpa using hx
  have hf₀c : ContinuousOn f₀ Ω₀ := by
    refine ContinuousOn.div_const ?_ _
    have : ContinuousOn (fun y => x₀ + L y) Ω₀ := by fun_prop
    have h := (hf_cont.mono hSΩ).comp this hmemS
    refine h.congr fun y _ => ?_
    simp only [Function.comp_apply, hLapp]
  set E₀ := F / lam₁ * η ^ α with hE₀
  have hf₀b : ∀ y ∈ Ω₀, |f₀ y - 1| ≤ E₀ * ‖y‖ ^ α := fun y hy => by
    have hx := hmemS y hy
    simp only [hf₀, hLapp]
    rw [show f (x₀ + L y) / f x₀ - 1 = (f (x₀ + L y) - f x₀) / f x₀ by field_simp, abs_div,
      abs_of_pos hfx₀', div_le_iff₀ hfx₀']
    have h1 := hf_hol _ (hSΩ hx) x₀ hx₀
    rw [dist_eq_norm, add_sub_cancel_left] at h1
    have h2 : ‖L y‖ ^ α ≤ η ^ α * ‖y‖ ^ α := by
      rw [← Real.mul_rpow hη (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hLη y) hα0.le
    have h3 : F * ‖L y‖ ^ α ≤ F * (η ^ α * ‖y‖ ^ α) := mul_le_mul_of_nonneg_left h2 hF
    have h4 : F * (η ^ α * ‖y‖ ^ α) ≤ E₀ * ‖y‖ ^ α * f x₀ := by
      rw [hE₀, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlam₁]
      have : 0 ≤ F * (η ^ α * ‖y‖ ^ α) :=
        mul_nonneg hF (mul_nonneg (Real.rpow_nonneg hη _) (Real.rpow_nonneg (norm_nonneg _) _))
      nlinarith
    linarith
  have hge₀' : MongeAmpere.DetHessianGEFun Ω₀ u₀ f₀ := hge₀
  have hle₀' : MongeAmpere.DetHessianLEFun Ω₀ u₀ f₀ := hle₀
  obtain ⟨a, b', H, hHs, hexp, hcoef⟩ := hI Ω₀ u₀ f₀ E₀ hN hge₀' hle₀' hf₀c hf₀b hFE
  -- the inverse `G = L⁻¹`
  have hinj : Function.Injective L := fun y z hyz => by
    have := hLK (y - z)
    rw [map_sub, hyz, sub_self, norm_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  obtain ⟨G, hLG⟩ : ∃ G : (E n) →L[ℝ] (E n), ∀ z, L (G z) = z := by
    set Le : (E n) ≃L[ℝ] (E n) :=
      ((L : (E n) →ₗ[ℝ] (E n)).linearEquivOfInjective hinj rfl).toContinuousLinearEquiv
    exact ⟨(Le.symm : (E n) →L[ℝ] (E n)), fun z => Le.apply_symm_apply z⟩
  have hGK : ‖G‖ ≤ K := opNorm_le_bound _ hK0.le fun z => by
    have := hLK (G z); rwa [hLG] at this
  -- the polynomial `P_{x₀}`
  obtain ⟨A', hA's, hA'q⟩ : ∃ A' : (E n) →L[ℝ] (E n), (∀ v w, ⟪A' v, w⟫_ℝ = ⟪v, A' w⟫_ℝ) ∧
      ∀ k, ⟪A' k, k⟫_ℝ = μ / c * ⟪H (G k), G k⟫_ℝ := by
    refine ⟨(μ / c) • ((adjoint G).comp (H.comp G)), fun v' w' => ?_, fun k => ?_⟩
    · simp only [smul_apply, coe_comp, Function.comp_apply, real_inner_smul_left,
        real_inner_smul_right, adjoint_inner_left, adjoint_inner_right, hHs]
    · simp only [smul_apply, coe_comp, Function.comp_apply, real_inner_smul_left,
        adjoint_inner_left]
  obtain ⟨gb, hgb⟩ : ∃ gb : E n, ∀ k, ⟪gb, k⟫_ℝ = ⟪b', G k⟫_ℝ :=
    ⟨adjoint G b', fun k => adjoint_inner_left G k b'⟩
  set β₀ : E n := p + (μ / c) • gb with hβ₀
  set α₀ : ℝ := u x₀ + μ / c * a with hα₀
  set p'' : E n := β₀ - A' x₀ with hp''
  set c'' : ℝ := α₀ - ⟪p'', x₀⟫_ℝ - ⟪A' x₀, x₀⟫_ℝ / 2 with hc''
  have hpoly : ∀ k, quadPoly c'' p'' A' (x₀ + k) =
      u x₀ + ⟪p, k⟫_ℝ + μ / c * (a + ⟪b', G k⟫_ℝ + ⟪H (G k), G k⟫_ℝ / 2) := fun k => by
    rw [quadPoly_add hA's, hA'q]
    simp only [quadPoly, hc'', hp'', hβ₀, hα₀, sub_add_cancel, inner_add_left,
      real_inner_smul_left, hgb]
    ring
  have hμc : 0 ≤ μ / c := by positivity
  have hμc' : μ / c ≤ μ * (h / sectM₁ n) := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hcinv hμ.le
  refine ⟨c'', p'', A', hA's, fun x hx => ?_, ?_⟩
  · set k := x - x₀ with hk
    have hxk : x = x₀ + L (G k) := by rw [hLG, hk, add_sub_cancel]
    have hyk : ‖G k‖ ≤ K * ‖k‖ :=
      (le_opNorm G k).trans (mul_le_mul_of_nonneg_right hGK (norm_nonneg _))
    have hy1 : ‖G k‖ < 1 / CPi := by
      have hCPi0 : 0 < CPi := by linarith
      calc ‖G k‖ ≤ K * ‖k‖ := hyk
        _ < K * (1 / (CPi * K)) := by gcongr
        _ = 1 / CPi := by field_simp
    have h1 := hexp (G k) hy1
    rw [hxk, hpoly, hux, hLG]
    rw [show u x₀ + ⟪p, k⟫_ℝ + μ / c * u₀ (G k) -
        (u x₀ + ⟪p, k⟫_ℝ + μ / c * (a + ⟪b', G k⟫_ℝ + ⟪H (G k), G k⟫_ℝ / 2)) =
        μ / c * (u₀ (G k) - (a + ⟪b', G k⟫_ℝ + ⟪H (G k), G k⟫_ℝ / 2)) by ring, abs_mul,
      abs_of_nonneg hμc]
    have h2 : ‖G k‖ ^ (2 + α) ≤ K ^ (2 + α) * ‖k‖ ^ (2 + α) := by
      rw [← Real.mul_rpow hK0.le (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hyk (by linarith)
    have hCI0 : 0 ≤ CI := le_trans (by positivity) hcoef
    calc μ / c * |u₀ (G k) - (a + ⟪b', G k⟫_ℝ + ⟪H (G k), G k⟫_ℝ / 2)|
        ≤ μ / c * (CI * (K ^ (2 + α) * ‖k‖ ^ (2 + α))) := by
          gcongr; exact h1.trans (mul_le_mul_of_nonneg_left h2 hCI0)
      _ ≤ μ * (h / sectM₁ n) * (CI * (K ^ (2 + α) * ‖k‖ ^ (2 + α))) := by
          gcongr
      _ = _ := by ring
  · have hH' : ‖H‖ ≤ CI := by
      linarith only [hcoef, abs_nonneg a, norm_nonneg b']
    have hCI0 : 0 ≤ CI := le_trans (norm_nonneg _) hH'
    have hB0 : 0 ≤ μ * (h / sectM₁ n) * K ^ 2 * CI :=
      mul_nonneg (mul_nonneg (mul_nonneg hμ.le (div_nonneg hh.le (sectM₁_pos n).le))
        (sq_nonneg K)) hCI0
    refine opNorm_le_of_abs_inner_self_le hA's hB0 fun w => ?_
    rw [hA'q, abs_mul, abs_of_nonneg hμc]
    have h1 : |⟪H (G w), G w⟫_ℝ| ≤ CI * (K * ‖w‖) ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have hGw : ‖G w‖ ≤ K * ‖w‖ :=
        (le_opNorm G w).trans (mul_le_mul_of_nonneg_right hGK (norm_nonneg _))
      calc ‖H (G w)‖ * ‖G w‖ ≤ ‖H‖ * ‖G w‖ * ‖G w‖ := by gcongr; exact le_opNorm _ _
        _ ≤ CI * (K * ‖w‖) * (K * ‖w‖) := by gcongr
        _ = CI * (K * ‖w‖) ^ 2 := by ring
    calc μ / c * |⟪H (G w), G w⟫_ℝ| ≤ μ * (h / sectM₁ n) * (CI * (K * ‖w‖) ^ 2) := by
          gcongr
          exact mul_nonneg hμ.le (div_nonneg hh.le (sectM₁_pos n).le)
      _ = _ := by ring

end MongeAmpere

end
