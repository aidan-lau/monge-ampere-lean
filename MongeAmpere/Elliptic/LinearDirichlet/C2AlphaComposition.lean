/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import MongeAmpere.Elliptic.LinearDirichlet.Interpolation
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# `C^{2,α}` bounds under `C²` changes of variables

Part of step L2 of the linear Schauder theory used in the continuity method for (F7). For
`Ψ : V → U` with `V` open, convex, of diameter `≤ D`, `‖DΨ‖, ‖D²Ψ‖ ≤ L` and `D²Ψ` `α`-Hölder with
constant `L` on `V`, the chain rule
`D²(u ∘ Ψ)(y)(v, w) = D²u(Ψ y)(DΨ v, DΨ w) + Du(Ψ y)(D²Ψ(y)(v, w))` gives
`‖u ∘ Ψ‖_{C^{2,α}(V)} ≤ (2 Λ³ + 3 Λ² D^{1-α}) ‖u‖_{C^{2,α}(U)}`, `Λ = max 1 L`.

## Main results

* `fderiv_fderiv_comp_apply`: the second-order chain rule.
* `hasC2AlphaBound_comp`: the transfer of `HasC2AlphaBound`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology

variable {n m : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- `|B a b| ≤ ‖B‖ ‖a‖ ‖b‖`. -/
theorem abs_apply_apply_le_opNorm_mul (B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) (a b : E n) :
    |B a b| ≤ ‖B‖ * ‖a‖ * ‖b‖ := by
  rw [← Real.norm_eq_abs]; exact B.le_opNorm₂ a b

/-- The first-order chain rule on an open set. -/
theorem fderiv_comp_eq {U : Set (E n)} {V : Set (E m)} (hUo : IsOpen U) (hVo : IsOpen V)
    {u : (E n) → ℝ} {Ψ : (E m) → E n} (hu : ContDiffOn ℝ 2 u U) (hΨ : ContDiffOn ℝ 2 Ψ V)
    (hΨV : MapsTo Ψ V U) {y : E m} (hy : y ∈ V) :
    fderiv ℝ (fun z => u (Ψ z)) y = (fderiv ℝ u (Ψ y)).comp (fderiv ℝ Ψ y) :=
  fderiv_comp (g := u) (f := Ψ) y
    ((hu.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds (hΨV hy)))
    ((hΨ.differentiableOn (by norm_num)).differentiableAt (hVo.mem_nhds hy))

/-- The second-order chain rule. -/
theorem fderiv_fderiv_comp_apply {U : Set (E n)} {V : Set (E m)} (hUo : IsOpen U)
    (hVo : IsOpen V) {u : (E n) → ℝ} {Ψ : (E m) → E n}
    (hu : ContDiffOn ℝ 2 u U) (hΨ : ContDiffOn ℝ 2 Ψ V) (hΨV : MapsTo Ψ V U) {y : E m}
    (hy : y ∈ V) (v w : E m) :
    fderiv ℝ (fderiv ℝ (fun z => u (Ψ z))) y v w =
      fderiv ℝ (fderiv ℝ u) (Ψ y) (fderiv ℝ Ψ y v) (fderiv ℝ Ψ y w) +
        fderiv ℝ u (Ψ y) (fderiv ℝ (fderiv ℝ Ψ) y v w) := by
  have hdu : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ u) x := fun x hx =>
    ((hu.fderiv_of_isOpen hUo (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hUo.mem_nhds hx)
  have hdΨ : DifferentiableAt ℝ (fderiv ℝ Ψ) y :=
    ((hΨ.fderiv_of_isOpen hVo (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hVo.mem_nhds hy)
  have hΨy : DifferentiableAt ℝ Ψ y :=
    (hΨ.differentiableOn (by norm_num)).differentiableAt (hVo.mem_nhds hy)
  have hc : HasFDerivAt (fun z => fderiv ℝ u (Ψ z))
      ((fderiv ℝ (fderiv ℝ u) (Ψ y)).comp (fderiv ℝ Ψ y)) y :=
    (hdu _ (hΨV hy)).hasFDerivAt.comp y hΨy.hasFDerivAt
  have h := hc.clm_comp hdΨ.hasFDerivAt
  have heq : fderiv ℝ (fun z => u (Ψ z)) =ᶠ[𝓝 y]
      fun z => (fderiv ℝ u (Ψ z)).comp (fderiv ℝ Ψ z) := by
    filter_upwards [hVo.mem_nhds hy] with z hz
    exact fderiv_comp_eq hUo hVo hu hΨ hΨV hz
  rw [(h.congr_of_eventuallyEq heq).fderiv]
  simp [add_comm]

/-- `‖P v‖ ≤ Λ ‖v‖` from `‖P‖ ≤ Λ`. -/
theorem norm_apply_le_of_le {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {P : F →L[ℝ] G} {Λ : ℝ} (hP : ‖P‖ ≤ Λ) (v : F) :
    ‖P v‖ ≤ Λ * ‖v‖ :=
  (P.le_opNorm v).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg v))

/-- `d ≤ D^{1-α} d^α` for `0 ≤ d ≤ D`, `0 < α ≤ 1`. -/
theorem le_rpow_mul_rpow {d D α : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D) (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    d ≤ D ^ (1 - α) * d ^ α := by
  rcases hd.eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hα₀.ne', mul_zero]
  have e : d = d ^ (1 - α) * d ^ α := by
    rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
  have h1 : d ^ (1 - α) ≤ D ^ (1 - α) := Real.rpow_le_rpow hd hdD (by linarith)
  calc d = d ^ (1 - α) * d ^ α := e
    _ ≤ D ^ (1 - α) * d ^ α := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hd _)

/-- **Transfer of `C^{2,α}` bounds** under a `C²` map with `C^{2,α}`-bounded derivatives from a
convex open set of diameter `≤ D`. -/
theorem hasC2AlphaBound_comp {U : Set (E n)} {V : Set (E m)} {u : (E n) → ℝ}
    {Ψ : (E m) → E n} {α C L D : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hVo : IsOpen V) (hVc : Convex ℝ V) (hVD : ∀ y ∈ V, ∀ z ∈ V, dist y z ≤ D)
    (hu : MongeAmpere.HasC2AlphaBound U u α C) (hΨ : ContDiffOn ℝ 2 Ψ V)
    (hΨV : MapsTo Ψ V U) (h1 : ∀ y ∈ V, ‖fderiv ℝ Ψ y‖ ≤ L)
    (h2 : ∀ y ∈ V, ‖fderiv ℝ (fderiv ℝ Ψ) y‖ ≤ L)
    (h3 : ∀ y ∈ V, ∀ z ∈ V,
      ‖fderiv ℝ (fderiv ℝ Ψ) y - fderiv ℝ (fderiv ℝ Ψ) z‖ ≤ L * dist y z ^ α) :
    MongeAmpere.HasC2AlphaBound V (fun y => u (Ψ y)) α
      ((2 * max 1 L ^ 3 + 3 * max 1 L ^ 2 * D ^ (1 - α)) * C) := by
  obtain ⟨hUo, huc, hub⟩ := hu
  set Λ := max 1 L with hΛ
  have hΛ1 : 1 ≤ Λ := le_max_left _ _
  have hLΛ : L ≤ Λ := le_max_right _ _
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ1
  have hdΨ : ∀ y ∈ V, DifferentiableAt ℝ Ψ y := fun y hy =>
    (hΨ.differentiableOn (by norm_num)).differentiableAt (hVo.mem_nhds hy)
  have hdDΨ : ∀ y ∈ V, DifferentiableAt ℝ (fderiv ℝ Ψ) y := fun y hy =>
    ((hΨ.fderiv_of_isOpen hVo (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hVo.mem_nhds hy)
  have hdDu : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ u) x := fun x hx =>
    ((huc.fderiv_of_isOpen hUo (m := 1) (by norm_num)).differentiableOn
      (by norm_num)).differentiableAt (hUo.mem_nhds hx)
  -- Lipschitz bounds along `V`
  have hΨlip : ∀ y ∈ V, ∀ z ∈ V, ‖Ψ y - Ψ z‖ ≤ L * ‖y - z‖ := fun y hy z hz =>
    hVc.norm_image_sub_le_of_norm_fderiv_le hdΨ h1 hz hy
  have hDΨlip : ∀ y ∈ V, ∀ z ∈ V, ‖fderiv ℝ Ψ y - fderiv ℝ Ψ z‖ ≤ L * ‖y - z‖ :=
    fun y hy z hz => hVc.norm_image_sub_le_of_norm_fderiv_le hdDΨ h2 hz hy
  have hgder : ∀ y ∈ V, HasFDerivAt (fun z => fderiv ℝ u (Ψ z))
      ((fderiv ℝ (fderiv ℝ u) (Ψ y)).comp (fderiv ℝ Ψ y)) y := fun y hy =>
    (hdDu _ (hΨV hy)).hasFDerivAt.comp y (hdΨ y hy).hasFDerivAt
  refine ⟨hVo, huc.comp hΨ hΨV, fun x hx y hy => ?_⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hub _ (hΨV hx) _ (hΨV hx)).1
  have hglip : ∀ y ∈ V, ∀ z ∈ V,
      ‖fderiv ℝ u (Ψ y) - fderiv ℝ u (Ψ z)‖ ≤ C * L * ‖y - z‖ := by
    intro y hy z hz
    refine hVc.norm_image_sub_le_of_norm_fderiv_le (fun w hw => (hgder w hw).differentiableAt)
      (fun w hw => ?_) hz hy
    rw [(hgder w hw).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hub _ (hΨV hw) _ (hΨV hw)).2.2.1 (h1 w hw) (norm_nonneg _) hC)
  set K := 2 * Λ ^ 3 + 3 * Λ ^ 2 * D ^ (1 - α) with hK
  have hD0 : 0 ≤ D := dist_nonneg.trans (hVD x hx x hx)
  have hDα : 0 ≤ D ^ (1 - α) := Real.rpow_nonneg hD0 _
  have hKΛ : 2 * Λ ^ 2 ≤ K := by
    have : Λ ^ 2 ≤ Λ ^ 3 := pow_le_pow_right₀ hΛ1 (by norm_num)
    have : 0 ≤ 3 * Λ ^ 2 * D ^ (1 - α) := by positivity
    linarith
  have hΛK : Λ ≤ Λ ^ 2 := by nlinarith
  have hux := hub _ (hΨV hx) _ (hΨV hy)
  have hux' := hub _ (hΨV hy) _ (hΨV hx)
  have hfx : fderiv ℝ (fun z => u (Ψ z)) x = (fderiv ℝ u (Ψ x)).comp (fderiv ℝ Ψ x) :=
    fderiv_comp_eq hUo hVo huc hΨ hΨV hx
  -- the Hessian bound at a point
  have hess : ∀ z ∈ V, ‖fderiv ℝ (fderiv ℝ (fun z => u (Ψ z))) z‖ ≤ 2 * Λ ^ 2 * C := by
    intro z hz
    have hz' := hub _ (hΨV hz) _ (hΨV hz)
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
    rw [fderiv_fderiv_comp_apply hUo hVo huc hΨ hΨV hz, Real.norm_eq_abs]
    have t1 : |fderiv ℝ (fderiv ℝ u) (Ψ z) (fderiv ℝ Ψ z v) (fderiv ℝ Ψ z w)| ≤
        C * (Λ * ‖v‖) * (Λ * ‖w‖) :=
      (abs_apply_apply_le_opNorm_mul _ _ _).trans (by
        gcongr
        · exact hz'.2.2.1
        · exact norm_apply_le_of_le ((h1 z hz).trans hLΛ) v
        · exact norm_apply_le_of_le ((h1 z hz).trans hLΛ) w)
    have t2 : |fderiv ℝ u (Ψ z) (fderiv ℝ (fderiv ℝ Ψ) z v w)| ≤ C * (Λ * ‖v‖ * ‖w‖) := by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ u (Ψ z)).le_opNorm _).trans ?_
      gcongr
      · exact hz'.2.1
      · exact ((fderiv ℝ (fderiv ℝ Ψ) z).le_opNorm₂ v w).trans (by
          gcongr; exact (h2 z hz).trans hLΛ)
    have := mul_le_mul_of_nonneg_right hΛK (by positivity : 0 ≤ C * ‖v‖ * ‖w‖)
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ C * (Λ * ‖v‖) * (Λ * ‖w‖) + C * (Λ * ‖v‖ * ‖w‖) := add_le_add t1 t2
      _ ≤ 2 * Λ ^ 2 * C * ‖v‖ * ‖w‖ := by nlinarith
  have hKC : 0 ≤ K * C := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hux.1.trans (le_mul_of_one_le_left hC ?_)
    nlinarith
  · rw [hfx]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := mul_le_mul hux.2.1 ((h1 x hx).trans hLΛ) (norm_nonneg _) hC
    have : C * Λ ≤ K * C := by nlinarith
    linarith
  · have := hess x hx
    have : 2 * Λ ^ 2 * C ≤ K * C := mul_le_mul_of_nonneg_right hKΛ hC
    linarith
  -- the Hölder bound
  set d := dist x y with hd
  set δ := d ^ α with hδ
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg dist_nonneg _
  have hdδ : d ≤ D ^ (1 - α) * δ := le_rpow_mul_rpow dist_nonneg (hVD x hx y hy) hα₀ hα₁
  have hdn : ‖x - y‖ = d := (dist_eq_norm x y).symm
  have hA : ‖fderiv ℝ (fderiv ℝ u) (Ψ x) - fderiv ℝ (fderiv ℝ u) (Ψ y)‖ ≤ C * Λ * δ := by
    refine hux.2.2.2.trans ?_
    have e1 : dist (Ψ x) (Ψ y) ≤ Λ * d := by
      rw [dist_eq_norm, ← hdn]
      exact (hΨlip x hx y hy).trans (mul_le_mul_of_nonneg_right hLΛ (norm_nonneg _))
    have e2 : dist (Ψ x) (Ψ y) ^ α ≤ (Λ * d) ^ α :=
      Real.rpow_le_rpow dist_nonneg e1 hα₀.le
    rw [Real.mul_rpow hΛ0 dist_nonneg] at e2
    have e3 : Λ ^ α ≤ Λ := by
      calc Λ ^ α ≤ Λ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hΛ1 hα₁
        _ = Λ := Real.rpow_one Λ
    have e4 : Λ ^ α * δ ≤ Λ * δ := mul_le_mul_of_nonneg_right e3 hδ0
    calc C * dist (Ψ x) (Ψ y) ^ α ≤ C * (Λ ^ α * δ) := mul_le_mul_of_nonneg_left e2 hC
      _ ≤ C * (Λ * δ) := mul_le_mul_of_nonneg_left e4 hC
      _ = C * Λ * δ := by ring
  have hP : ‖fderiv ℝ Ψ x - fderiv ℝ Ψ y‖ ≤ Λ * D ^ (1 - α) * δ := by
    refine (hDΨlip x hx y hy).trans ?_
    rw [hdn]
    calc L * d ≤ Λ * (D ^ (1 - α) * δ) := mul_le_mul hLΛ hdδ dist_nonneg hΛ0
      _ = _ := by ring
  have hg : ‖fderiv ℝ u (Ψ x) - fderiv ℝ u (Ψ y)‖ ≤ C * Λ * D ^ (1 - α) * δ := by
    refine (hglip x hx y hy).trans ?_
    rw [hdn]
    calc C * L * d ≤ C * Λ * (D ^ (1 - α) * δ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hLΛ hC) hdδ dist_nonneg (by positivity)
      _ = _ := by ring
  have hQ : ‖fderiv ℝ (fderiv ℝ Ψ) x - fderiv ℝ (fderiv ℝ Ψ) y‖ ≤ Λ * δ :=
    (h3 x hx y hy).trans (mul_le_mul_of_nonneg_right hLΛ hδ0)
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
  rw [sub_apply, sub_apply,
    fderiv_fderiv_comp_apply hUo hVo huc hΨ hΨV hx,
    fderiv_fderiv_comp_apply hUo hVo huc hΨ hΨV hy, Real.norm_eq_abs]
  set A := fderiv ℝ (fderiv ℝ u) (Ψ x)
  set A' := fderiv ℝ (fderiv ℝ u) (Ψ y)
  set P := fderiv ℝ Ψ x
  set P' := fderiv ℝ Ψ y
  set g := fderiv ℝ u (Ψ x)
  set g' := fderiv ℝ u (Ψ y)
  set Q := fderiv ℝ (fderiv ℝ Ψ) x
  set Q' := fderiv ℝ (fderiv ℝ Ψ) y
  have e : A (P v) (P w) + g (Q v w) - (A' (P' v) (P' w) + g' (Q' v w)) =
      (A - A') (P v) (P w) + A' ((P - P') v) (P w) + A' (P' v) ((P - P') w) +
        (g - g') (Q v w) + g' ((Q - Q') v w) := by
    simp only [sub_apply, map_sub]
    ring
  rw [e]
  have hPΛ : ‖P‖ ≤ Λ := (h1 x hx).trans hLΛ
  have hP'Λ : ‖P'‖ ≤ Λ := (h1 y hy).trans hLΛ
  have hQΛ : ‖Q‖ ≤ Λ := (h2 x hx).trans hLΛ
  have nv := norm_nonneg v
  have nw := norm_nonneg w
  set Dα := D ^ (1 - α)
  have t1 : |(A - A') (P v) (P w)| ≤ (C * Λ * δ) * (Λ * ‖v‖) * (Λ * ‖w‖) :=
    (abs_apply_apply_le_opNorm_mul _ _ _).trans (by
      gcongr
      · exact norm_apply_le_of_le hPΛ v
      · exact norm_apply_le_of_le hPΛ w)
  have t2 : |A' ((P - P') v) (P w)| ≤ C * (Λ * Dα * δ * ‖v‖) * (Λ * ‖w‖) :=
    (abs_apply_apply_le_opNorm_mul _ _ _).trans (by
      gcongr
      · exact hux'.2.2.1
      · exact norm_apply_le_of_le hP v
      · exact norm_apply_le_of_le hPΛ w)
  have t3 : |A' (P' v) ((P - P') w)| ≤ C * (Λ * ‖v‖) * (Λ * Dα * δ * ‖w‖) :=
    (abs_apply_apply_le_opNorm_mul _ _ _).trans (by
      gcongr
      · exact hux'.2.2.1
      · exact norm_apply_le_of_le hP'Λ v
      · exact norm_apply_le_of_le hP w)
  have t4 : |(g - g') (Q v w)| ≤ (C * Λ * Dα * δ) * (Λ * ‖v‖ * ‖w‖) := by
    rw [← Real.norm_eq_abs]
    refine ((g - g').le_opNorm _).trans ?_
    gcongr
    exact (Q.le_opNorm₂ v w).trans (by gcongr)
  have t5 : |g' ((Q - Q') v w)| ≤ C * (Λ * δ * ‖v‖ * ‖w‖) := by
    rw [← Real.norm_eq_abs]
    refine (g'.le_opNorm _).trans ?_
    gcongr
    · exact hux'.2.1
    · exact ((Q - Q').le_opNorm₂ v w).trans (by gcongr)
  have hsum := abs_add_le ((A - A') (P v) (P w) + A' ((P - P') v) (P w) +
    A' (P' v) ((P - P') w) + (g - g') (Q v w)) (g' ((Q - Q') v w))
  have hsum2 := abs_add_le ((A - A') (P v) (P w) + A' ((P - P') v) (P w) +
    A' (P' v) ((P - P') w)) ((g - g') (Q v w))
  have hsum3 := abs_add_le ((A - A') (P v) (P w) + A' ((P - P') v) (P w))
    (A' (P' v) ((P - P') w))
  have hsum4 := abs_add_le ((A - A') (P v) (P w)) (A' ((P - P') v) (P w))
  have hfin : (C * Λ * δ) * (Λ * ‖v‖) * (Λ * ‖w‖) + C * (Λ * Dα * δ * ‖v‖) * (Λ * ‖w‖) +
      C * (Λ * ‖v‖) * (Λ * Dα * δ * ‖w‖) + (C * Λ * Dα * δ) * (Λ * ‖v‖ * ‖w‖) +
      C * (Λ * δ * ‖v‖ * ‖w‖) ≤ K * C * δ * ‖v‖ * ‖w‖ := by
    have e : (C * Λ * δ) * (Λ * ‖v‖) * (Λ * ‖w‖) + C * (Λ * Dα * δ * ‖v‖) * (Λ * ‖w‖) +
        C * (Λ * ‖v‖) * (Λ * Dα * δ * ‖w‖) + (C * Λ * Dα * δ) * (Λ * ‖v‖ * ‖w‖) +
        C * (Λ * δ * ‖v‖ * ‖w‖) =
        (Λ ^ 3 + 3 * Λ ^ 2 * Dα + Λ) * (C * δ * ‖v‖ * ‖w‖) := by ring
    have e2 : K * C * δ * ‖v‖ * ‖w‖ = K * (C * δ * ‖v‖ * ‖w‖) := by ring
    rw [e, e2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : Λ ≤ Λ ^ 3 := by
      simpa using pow_le_pow_right₀ hΛ1 (show 1 ≤ 3 by norm_num)
    rw [hK]; linarith only [this]
  refine le_trans ?_ hfin
  calc _ ≤ |(A - A') (P v) (P w)| + |A' ((P - P') v) (P w)| + |A' (P' v) ((P - P') w)| +
        |(g - g') (Q v w)| + |g' ((Q - Q') v w)| := by
          linarith only [hsum, hsum2, hsum3, hsum4]
    _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5

end MongeAmpere

end
