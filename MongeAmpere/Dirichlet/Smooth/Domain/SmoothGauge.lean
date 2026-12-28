/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.Domain.Basic
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The gauge of a smooth uniformly convex domain

Part of step L9 of the linear Schauder theory used in the continuity method for (F7). For `U` open,
convex, bounded and `x₀ ∈ U`, `ugauge U x₀ y` is the Minkowski gauge of `U - x₀`;
`x₀ + y ∈ U ↔ ugauge U x₀ y < 1` (similarly `closure U` with `≤ 1` and `frontier U` with `= 1`).

## Main results

* `ugauge_lt_one_iff`, `ugauge_le_one_iff`, `ugauge_eq_one_iff`, `ugauge_smul`, `ugauge_pos`,
  `ugauge_le_of_ball_subset`, `continuous_ugauge`.
* `fderiv_sub_pos_of_frontier`: transversality `Dr(x₁)(x₁ - x₀) > 0` at `x₁ ∈ ∂U`.
* `contDiffAt_ugauge`: for a smooth uniformly convex `U`, the gauge is `C^∞` away from `0`
  (implicit function theorem `ContDiffAt.implicitFunction` for `(y, s) ↦ r (x₀ + s y)`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

/-- The gauge of `U` centred at `x₀`: `ugauge U x₀ y = inf {s > 0 | x₀ + y ∈ x₀ + s (U - x₀)}`. -/
@[expose] noncomputable def ugauge (U : Set (EuclideanSpace ℝ (Fin n)))
    (x₀ y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gauge ((fun z => x₀ + z) ⁻¹' U) y

variable {U : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}

theorem ugauge_def (y : EuclideanSpace ℝ (Fin n)) :
    ugauge U x₀ y = gauge ((fun z => x₀ + z) ⁻¹' U) y := rfl

section Basic

variable (hUo : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
include hUo hUc hx₀

omit hUo hx₀ in
theorem convex_preimage_add : Convex ℝ ((fun z => x₀ + z) ⁻¹' U) :=
  hUc.translate_preimage_right x₀

omit hUc in
theorem preimage_add_mem_nhds : (fun z => x₀ + z) ⁻¹' U ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
  ((continuous_const.add continuous_id).isOpen_preimage _ hUo).mem_nhds (by simpa using hx₀)

theorem continuous_ugauge : Continuous (ugauge U x₀) :=
  continuous_gauge (convex_preimage_add hUc) (preimage_add_mem_nhds hUo hx₀)

theorem ugauge_lt_one_iff (y : EuclideanSpace ℝ (Fin n)) : ugauge U x₀ y < 1 ↔ x₀ + y ∈ U := by
  have hS : IsOpen ((fun z => x₀ + z) ⁻¹' U) := hUo.preimage (by fun_prop)
  rw [ugauge_def, gauge_lt_one_iff_mem_interior (convex_preimage_add hUc)
    (preimage_add_mem_nhds hUo hx₀), hS.interior_eq]
  rfl

theorem ugauge_le_one_iff (y : EuclideanSpace ℝ (Fin n)) :
    ugauge U x₀ y ≤ 1 ↔ x₀ + y ∈ closure U := by
  rw [ugauge_def, gauge_le_one_iff_mem_closure (convex_preimage_add hUc)
    (preimage_add_mem_nhds hUo hx₀)]
  change y ∈ closure ((Homeomorph.addLeft x₀) ⁻¹' U) ↔ _
  rw [← Homeomorph.preimage_closure]
  rfl

theorem ugauge_eq_one_iff (y : EuclideanSpace ℝ (Fin n)) :
    ugauge U x₀ y = 1 ↔ x₀ + y ∈ frontier U := by
  rw [ugauge_def, gauge_eq_one_iff_mem_frontier (convex_preimage_add hUc)
    (preimage_add_mem_nhds hUo hx₀)]
  change y ∈ frontier ((Homeomorph.addLeft x₀) ⁻¹' U) ↔ _
  rw [← Homeomorph.preimage_frontier]
  rfl

end Basic

theorem ugauge_smul {t : ℝ} (ht : 0 ≤ t) (y : EuclideanSpace ℝ (Fin n)) :
    ugauge U x₀ (t • y) = t * ugauge U x₀ y := by
  rw [ugauge_def, gauge_smul_of_nonneg ht, smul_eq_mul]; rfl

theorem ugauge_nonneg (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ ugauge U x₀ y := gauge_nonneg _

theorem ugauge_pos (hUo : IsOpen U) (hx₀ : x₀ ∈ U)
    (hUb : Bornology.IsBounded U) {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    0 < ugauge U x₀ y := by
  obtain ⟨R, hR⟩ := hUb.subset_closedBall x₀
  have hb : Bornology.IsBounded ((fun z => x₀ + z) ⁻¹' U) := by
    refine (isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R)).subset ?_
    intro z hz
    have := hR hz
    simpa [mem_closedBall, dist_eq_norm] using this
  exact (gauge_pos (absorbent_nhds_zero (preimage_add_mem_nhds hUo hx₀))
    ((NormedSpace.isVonNBounded_iff ℝ).2 hb)).2 hy

theorem ugauge_le_of_ball_subset {δ : ℝ} (hδ : 0 < δ) (hball : ball x₀ δ ⊆ U)
    (y : EuclideanSpace ℝ (Fin n)) : ugauge U x₀ y ≤ ‖y‖ / δ := by
  have hsub : ball (0 : EuclideanSpace ℝ (Fin n)) δ ⊆ (fun z => x₀ + z) ⁻¹' U := by
    intro z hz
    apply hball
    simpa [mem_ball, dist_eq_norm] using hz
  rw [ugauge_def, ← gauge_ball hδ.le y]
  exact gauge_mono (absorbent_ball_zero hδ) hsub y

/-- An injective endomorphism of a finite-dimensional space is invertible. -/
theorem isInvertible_of_injective_diffeo {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V →L[ℝ] V) (hf : Function.Injective f) : f.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo f.toLinearMap hf).toContinuousLinearEquiv, by ext; rfl⟩

/-- **Transversality.** If `r ≤ 0` on the closure of a convex set `U`, `r = 0` at `x₁ ∈ ∂U`,
`∇r(x₁) ≠ 0` and `x₀ ∈ U` (open), then `Dr(x₁)(x₁ - x₀) > 0`. -/
theorem fderiv_sub_pos_of_frontier (hUo : IsOpen U) (hUc : Convex ℝ U) (hx₀ : x₀ ∈ U)
    {r : EuclideanSpace ℝ (Fin n) → ℝ} {x₁ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ frontier U)
    (hr : DifferentiableAt ℝ r x₁) (hle : ∀ x ∈ closure U, r x ≤ 0) (hz : r x₁ = 0)
    (hg : gradient r x₁ ≠ 0) : 0 < fderiv ℝ r x₁ (x₁ - x₀) := by
  have hmax : IsLocalMaxOn r (closure U) x₁ :=
    IsMaxOn.isLocalMaxOn (fun x hx => by simpa [hz] using hle x hx)
  have hx₁c : x₁ ∈ closure U := frontier_subset_closure hx₁
  have hcl : Convex ℝ (closure U) := hUc.closure
  have key : ∀ z ∈ closure U, fderiv ℝ r x₁ (z - x₁) ≤ 0 := fun z hz =>
    hmax.hasFDerivWithinAt_nonpos hr.hasFDerivAt.hasFDerivWithinAt
      (mem_posTangentConeAt_of_segment_subset (by
        rw [add_sub_cancel]; exact hcl.segment_subset hx₁c hz))
  have hgrad : ∀ v, fderiv ℝ r x₁ v = ⟪gradient r x₁, v⟫_ℝ := fun v => by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hUo x₀ hx₀
  set g := gradient r x₁
  have hgpos : 0 < ‖g‖ := norm_pos_iff.2 hg
  set ε := δ / (2 * ‖g‖)
  have hε : 0 < ε := by positivity
  have hzU : x₀ + ε • g ∈ U := by
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    have : ε * ‖g‖ = δ / 2 := by simp only [ε]; field_simp
    rw [this]; linarith
  have h1 := key _ (subset_closure hzU)
  rw [show x₀ + ε • g - x₁ = -(x₁ - x₀) + ε • g by abel, map_add, map_neg, map_smul,
    hgrad g, real_inner_self_eq_norm_sq, smul_eq_mul] at h1
  have : 0 < ε * ‖g‖ ^ 2 := by positivity
  linarith

/-- **Smoothness of the gauge** away from `0` (implicit function theorem for
`(y, s) ↦ r (x₀ + s y)`, transversality `fderiv_sub_pos_of_frontier`). -/
theorem contDiffAt_ugauge (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) (hx₀ : x₀ ∈ U)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ≠ 0) : ContDiffAt ℝ ∞ (ugauge U x₀) y₀ := by
  have hUo : IsOpen U := hU.1
  have hUc : Convex ℝ U := hU.2.2.2.1
  have hUb : Bornology.IsBounded U := hU.2.2.1
  obtain ⟨O, r, hO, hUO, hr, -, hle, hzero, c, hc, hgr⟩ :=
    IsSmoothUniformlyConvexDomain.exists_uniform_definingFunction hU
  set p := ugauge U x₀
  have hp0 : 0 < p y₀ := ugauge_pos hUo hx₀ hUb hy₀
  set s₀ := (p y₀)⁻¹
  have hs₀ : 0 < s₀ := inv_pos.2 hp0
  -- boundary points along rays
  have hfr : ∀ y, 0 < p y → x₀ + (p y)⁻¹ • y ∈ frontier U := fun y hy => by
    rw [← ugauge_eq_one_iff hUo hUc hx₀, ugauge_smul (inv_nonneg.2 hy.le), inv_mul_cancel₀ hy.ne']
  set x₁ := x₀ + s₀ • y₀
  have hx₁ : x₁ ∈ frontier U := hfr y₀ hp0
  have hx₁O : x₁ ∈ O := hUO (frontier_subset_closure hx₁)
  have hrx₁ : ContDiffAt ℝ ∞ r x₁ := hr.contDiffAt (hO.mem_nhds hx₁O)
  set F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun v => r (x₀ + v.2 • v.1)
  set u : EuclideanSpace ℝ (Fin n) × ℝ := (y₀, s₀)
  have hFc : ContDiffAt ℝ ∞ F u :=
    hrx₁.comp u (contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_fst))
  have hr' : HasFDerivAt r (fderiv ℝ r x₁) x₁ := (hrx₁.differentiableAt (by simp)).hasFDerivAt
  have hA : HasFDerivAt (fun s : ℝ => F (y₀, s))
      (fderiv ℝ F u ∘L (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n)).prod (ContinuousLinearMap.id ℝ ℝ))
      s₀ :=
    (hFc.differentiableAt (by simp)).hasFDerivAt.comp s₀
      ((hasFDerivAt_const y₀ s₀).prodMk (hasFDerivAt_id s₀))
  have hB : HasFDerivAt (fun s : ℝ => F (y₀, s))
      ((fderiv ℝ r x₁).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight y₀)) s₀ :=
    hr'.comp s₀ (((hasFDerivAt_id s₀).smul_const y₀).const_add x₀)
  have hFd := hA.unique hB
  have htr := fderiv_sub_pos_of_frontier hUo hUc hx₀ hx₁ (hrx₁.differentiableAt (by simp))
    (hle) (hzero x₁ hx₁) (norm_pos_iff.1 (hc.trans_le (hgr x₁ hx₁).1))
  have hD : fderiv ℝ r x₁ y₀ ≠ 0 := by
    have : x₁ - x₀ = s₀ • y₀ := by simp [x₁]
    rw [this, map_smul, smul_eq_mul] at htr
    exact (pos_of_mul_pos_right htr hs₀.le).ne'
  have hinv :
      (fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ).IsInvertible := by
    apply isInvertible_of_injective_diffeo
    intro a b hab
    have key : ∀ t : ℝ, (fderiv ℝ F u ∘L ContinuousLinearMap.inr ℝ _ ℝ) t =
        t * fderiv ℝ r x₁ y₀ := fun t => by
      have := congrArg (fun L : ℝ →L[ℝ] ℝ => L t) hFd
      simpa [map_smul] using this
    rw [key, key] at hab
    exact mul_right_cancel₀ hD hab
  have hpn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set φ := hFc.implicitFunction hpn hinv
  have hφ0 : φ y₀ = s₀ := hFc.implicitFunction_apply_self hpn hinv
  have hφc : ContDiffAt ℝ ∞ φ y₀ := hFc.contDiffAt_implicitFunction hpn hinv
  have hpc : Continuous p := continuous_ugauge hUo hUc hx₀
  have htend : Tendsto (fun y => (y, (p y)⁻¹)) (𝓝 y₀) (𝓝 u) :=
    tendsto_id.prodMk_nhds ((hpc.continuousAt.inv₀ hp0.ne').tendsto)
  have hev := htend.eventually (hFc.eventually_apply_eq_iff_implicitFunction hpn hinv)
  have hpos : ∀ᶠ y in 𝓝 y₀, 0 < p y := hpc.continuousAt.eventually (lt_mem_nhds hp0)
  have heq : (fun y => (φ y)⁻¹) =ᶠ[𝓝 y₀] p := by
    filter_upwards [hev, hpos] with y h1 h2
    have hF : F (y, (p y)⁻¹) = F u := by
      simp only [F, u]
      rw [hzero _ (hfr y h2), hzero _ hx₁]
    have : φ y = (p y)⁻¹ := h1.1 hF
    rw [this, inv_inv]
  exact (hφc.inv (by rw [hφ0]; exact hs₀.ne')).congr_of_eventuallyEq heq.symm

end MongeAmpere

end
