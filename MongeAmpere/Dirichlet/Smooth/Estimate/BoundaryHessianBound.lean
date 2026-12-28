/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Module.Determinant
import MongeAmpere.Dirichlet.Smooth.Estimate.MixedDerivativeBound
import MongeAmpere.Dirichlet.Smooth.Estimate.DoubleNormalDerivative
import MongeAmpere.Dirichlet.Smooth.Estimate.BoundaryLinearAlgebra
import MongeAmpere.Dirichlet.Smooth.Estimate.TangentialDerivative
import MongeAmpere.Dirichlet.Smooth.Domain.ConvexDefiningFunction
import MongeAmpere.Dirichlet.Smooth.Domain.Basic
import MongeAmpere.Viscosity.Stability
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Boundary `C²` estimate

**Statement** (`exists_boundary_C2_bound`). Let `U` be a smooth uniformly convex domain, `g`
smooth, `0 < Λ₁`, `Λ₂`, `F₁`, `C₁` real. There is `C` such that every convex `w`, `C³` on an
open `O' ⊇ closure U`, with `Λ₁ ≤ det D²w ≤ Λ₂` and `|∇ log det D²w| ≤ F₁` in `U`, `w = g` on
`∂U` and `|∇w| ≤ C₁` on `closure U`, satisfies `D²w(x)[e, e] ≤ C` for `x ∈ ∂U`, `|e| = 1`.

**Proof** ([CNS §2], [GT §17.7], Trudinger's double-normal argument), with the uniformly convex
defining function `ρ` of `Dirichlet/Smooth/Domain/ConvexDefiningFunction.lean`
(`exists_uniformlyConvex_definingFunction`) and the linearized operator `L = tr((D²w)⁻¹ D²·)`
(`L w = n`, `L ρ ≥ c tr (D²w)⁻¹`):
1. *Tangential–normal and tangential–tangential* (`exists_mixed_bound`): for the global
   tangential fields `τ_e = |∇ρ|² e - ⟪e, ∇ρ⟫ ∇ρ`, `φ = D(w - g)(τ_e)` vanishes on `∂U` and
   `|Lφ| ≤ C (1 + tr (D²w)⁻¹)`; the barrier `-Aρ + B(g - w)` bounds `|Dφ|` on `∂U`, hence
   `|D²w[v, t]| ≤ K_T |v| |t|` for tangential `t`.
2. *Minimum of the tangential second derivatives*: at a minimum point `(x₀, u₀)` of
   `D²w(x)[u, u]` over unit tangential `u`, the function
   `χ = |∇ρ|² (D²w[ξ, ξ] - m |ξ|²)` (`ξ = τ_{u₀}`, rewritten on `∂U` by the tangential identity
   `fderiv_fderiv_tangential_eq` into a first-order expression in `w`) is `≥ 0` on `∂U` and `0`
   at `x₀`; the one-sided barrier bounds `D²w(x₀)[ν, ν]` (`exists_normal_bound_at_min`).
   Hence `D²w(x₀) ≤ K`, and `Λ₁ ≤ det D²w(x₀) ≤ 2ⁿ K^{n-1} m` gives `m ≥ μ > 0`.
3. *Double normal everywhere*: tangential block `≥ μ`, mixed block `≤ K_T`, `det ≤ Λ₂` give
   `D²w[ν, ν] ≤ 2 K_T² / μ + (2/μ)^{n-1} Λ₂` (`inner_normal_le_of_det`).

Regularity used: `w ∈ C³` on an open set containing `closure U` (the continuity method must
provide this, e.g. through `C^{3,α}(closure U)` solutions extended to a neighbourhood, or the
`C⁴` hypotheses of `Dirichlet/Smooth/Estimate/HessianBoundOfBoundary.lean`).
-/

public section

namespace MongeAmpere

open Set Filter Topology Metric
open scoped InnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- An inequality between functions continuous on `V ⊇ closure U` passes from `U` to
`closure U`. -/
theorem le_on_closure_of_continuousOn {U V : Set E} (hUV : closure U ⊆ V) {f h : E → ℝ}
    (hf : ContinuousOn f V) (hh : ContinuousOn h V) (hle : ∀ x ∈ U, f x ≤ h x) :
    ∀ x ∈ closure U, f x ≤ h x := by
  have hcl : IsClosed (closure U ∩ (fun y => h y - f y) ⁻¹' Ici 0) :=
    ((hh.sub hf).mono hUV).preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
  have hsub : closure U ⊆ closure U ∩ (fun y => h y - f y) ⁻¹' Ici 0 :=
    closure_minimal (fun y hy => ⟨subset_closure hy, by
      simp only [mem_preimage, mem_Ici, sub_nonneg]; exact hle y hy⟩) hcl
  intro x hx
  have := (hsub hx).2
  simp only [mem_preimage, mem_Ici, sub_nonneg] at this
  exact this

/-- Scaling a tangential bound: if `|D²w(x)[v, u]| ≤ K |v|` for unit tangential `u`, then
`|D²w(x)[v, t]| ≤ K |v| |t|` for all tangential `t`. -/
theorem abs_le_of_unit {L : E →L[ℝ] ℝ} {K : ℝ} {P : E → Prop}
    (hP : ∀ t : E, ∀ r : ℝ, P t → P (r • t)) (h : ∀ u, P u → ‖u‖ = 1 → |L u| ≤ K)
    {t : E} (ht : P t) : |L t| ≤ K * ‖t‖ := by
  rcases eq_or_ne t 0 with h0 | h0
  · subst h0
    simp only [map_zero, abs_zero, norm_zero, mul_zero, le_refl]
  · have hn : 0 < ‖t‖ := norm_pos_iff.2 h0
    have hu := h (‖t‖⁻¹ • t) (hP t _ ht) (by rw [norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne'])
    rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hn] at hu
    rwa [inv_mul_le_iff₀ hn, mul_comm] at hu

/-- **Boundary `C²` estimate.** -/
theorem exists_boundary_C2_bound [NeZero n] {U : Set E}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    (Λ₁ Λ₂ F₁ C₁ : ℝ) (hΛ₁ : 0 < Λ₁) :
    ∃ C : ℝ, ∀ (O' : Set E) (w : E → ℝ), IsOpen O' → closure U ⊆ O' → ContDiffOn ℝ 3 w O' →
      ConvexOn ℝ (closure U) w → (∀ x ∈ U, Λ₁ ≤ (fderiv ℝ (gradient w) x).det) →
      (∀ x ∈ U, (fderiv ℝ (gradient w) x).det ≤ Λ₂) →
      (∀ x ∈ U, ‖fderiv ℝ (fun y => Real.log (fderiv ℝ (gradient w) y).det) x‖ ≤ F₁) →
      (∀ x ∈ frontier U, w x = g x) → (∀ x ∈ closure U, ‖gradient w x‖ ≤ C₁) →
      ∀ x ∈ frontier U, ∀ e : E, ‖e‖ = 1 → ⟪fderiv ℝ (gradient w) x e, e⟫_ℝ ≤ C := by
  have hle : ∀ k : ℕ, (k : WithTop ℕ∞) ≤ ∞ := fun k => WithTop.coe_le_coe.2 le_top
  have hUo : IsOpen U := hU.1
  have hUb : Bornology.IsBounded U := hU.2.2.1
  obtain ⟨O, ρ, c, hc, hO, hUO, hρ, hUeq, hρ0, hν, hρc⟩ :=
    exists_uniformlyConvex_definingFunction hU
  have hρcO : ∀ x ∈ O, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪hessian ρ x v, v⟫_ℝ := hρc
  have hgradc : ContinuousOn (gradient ρ) O :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hρ.continuousOn_fderiv_of_isOpen hO (WithTop.coe_le_coe.2 le_top))
  have hFc : IsCompact (frontier U) :=
    hUb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- lower bound for `|∇ρ|` on `∂U`
  obtain ⟨c₀, hc₀, hc₀ν⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ frontier U, c₀ ≤ ‖gradient ρ x‖ := by
    rcases (frontier U).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx => by rw [h] at hx; exact absurd hx (notMem_empty x)⟩
    · obtain ⟨x₁, hx₁, hmin⟩ := hFc.exists_isMinOn h
        ((hgradc.mono (frontier_subset_closure.trans hUO)).norm)
      exact ⟨‖gradient ρ x₁‖, norm_pos_iff.2 (hν x₁ hx₁), fun x hx => isMinOn_iff.1 hmin x hx⟩
  -- constants
  obtain ⟨KM, hKM⟩ := exists_mixed_bound hO hUo hUb hUeq hUO hρ hρ0 hν hc hρcO hg C₁ F₁
  set KM' := max KM 0
  set KT := KM' / c₀ ^ 2 with hKT
  have hKT0 : 0 ≤ KT := by positivity
  obtain ⟨KN, hKN⟩ := exists_normal_bound_at_min hO hUo hUb hUeq hUO hρ hρ0 hν hc hρcO hg hc₀
    hc₀ν C₁ F₁ KT
  set KN' := max KN 0
  set K'' := max (2 * max KT (KN' / c₀ ^ 2)) 1
  have hK''0 : 0 < K'' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set μ := Λ₁ / (2 ^ n * K'' ^ (n - 1)) with hμ
  have hμ0 : 0 < μ := by positivity
  set NN := 2 * KT ^ 2 / μ + (2 / μ) ^ (n - 1) * Λ₂
  refine ⟨2 * max KT NN, fun O' w hO' hUO' hw hwc hΛ1 hΛ2 hF₁ hwg hC₁ x hx e he => ?_⟩
  -- regularity bookkeeping
  set V := O ∩ O' with hVdef
  have hV : IsOpen V := hO.inter hO'
  have hUV : closure U ⊆ V := subset_inter hUO hUO'
  have hVO : V ⊆ O := inter_subset_left
  have hwV : ContDiffOn ℝ 3 w V := hw.mono inter_subset_right
  have hw2 : ∀ y ∈ V, ContDiffAt ℝ 2 w y := fun y hy =>
    (hwV.contDiffAt (hV.mem_nhds hy)).of_le (by norm_num)
  have hgrad2 : ContDiffOn ℝ 2 (gradient w) V :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
      (hwV.fderiv_of_isOpen hV (m := 2) (by norm_num))
  have hHc : ContinuousOn (hessian w) V :=
    (hgrad2.fderiv_of_isOpen hV (m := 1) (by norm_num)).continuousOn
  have hD2c : ContinuousOn (fderiv ℝ (fderiv ℝ w)) V :=
    ((hwV.fderiv_of_isOpen hV (m := 2) (by norm_num)).fderiv_of_isOpen hV (m := 1)
      (by norm_num)).continuousOn
  have hdetc : ContinuousOn (fun y => (hessian w y).det) V :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hHc
  have hpsdU : ∀ y ∈ U, ∀ v, 0 ≤ ⟪hessian w y v, v⟫_ℝ := fun y hy v =>
    hessian_inner_nonneg_of_convexOn (hw2 y (hUV (subset_closure hy)))
      ⟨closure U, mem_of_superset (hUo.mem_nhds hy) subset_closure, hwc⟩ v
  have hpsd : ∀ y ∈ closure U, ∀ v, 0 ≤ ⟪hessian w y v, v⟫_ℝ := fun y hy v =>
    le_on_closure_of_continuousOn hUV continuousOn_const
      ((hHc.clm_apply continuousOn_const).inner continuousOn_const)
      (fun z hz => hpsdU z hz v) y hy
  have hdetU : ∀ y ∈ U, 0 < (hessian w y).det := fun y hy => hΛ₁.trans_le (hΛ1 y hy)
  have hdet1 : ∀ y ∈ closure U, Λ₁ ≤ (hessian w y).det :=
    le_on_closure_of_continuousOn hUV continuousOn_const hdetc hΛ1
  have hdet2 : ∀ y ∈ closure U, (hessian w y).det ≤ Λ₂ :=
    le_on_closure_of_continuousOn hUV hdetc continuousOn_const hΛ2
  have hC₁' : ∀ y ∈ closure U, ‖fderiv ℝ w y‖ ≤ C₁ := fun y hy => by
    rw [← norm_gradient_eq_norm_fderiv]; exact hC₁ y hy
  have hsymm : ∀ y ∈ V, ∀ u v, ⟪hessian w y u, v⟫_ℝ = ⟪u, hessian w y v⟫_ℝ := fun y hy =>
    hessian_inner_symm (hw2 y hy)
  -- step 1: mixed and tangential bounds
  have hKMw := hKM V w hV hUV hVO hwV hpsdU hdetU hC₁' hF₁ hwg
  have hTN : ∀ y ∈ frontier U, ∀ t : E, ⟪t, gradient ρ y⟫_ℝ = 0 → ∀ v : E,
      |fderiv ℝ (fderiv ℝ w) y v t| ≤ KT * ‖v‖ * ‖t‖ := by
    intro y hy t ht v
    have hN : 0 < ‖gradient ρ y‖ := norm_pos_iff.2 (hν y hy)
    refine abs_le_of_unit (L := fderiv ℝ (fderiv ℝ w) y v)
      (P := fun t => ⟪t, gradient ρ y⟫_ℝ = 0)
      (fun t r h => by rw [real_inner_smul_left, h, mul_zero]) (fun u hu hu1 => ?_) ht
    have h1 := hKMw y hy u hu1.le v
    rw [tangentField_of_inner_eq_zero ρ hu, map_smul, smul_eq_mul, abs_mul,
      abs_of_nonneg (sq_nonneg _)] at h1
    have h2 : c₀ ^ 2 ≤ ‖gradient ρ y‖ ^ 2 := pow_le_pow_left₀ hc₀.le (hc₀ν y hy) 2
    have h3 : KM * ‖v‖ ≤ KM' * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    rw [hKT, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have h4 : |fderiv ℝ (fderiv ℝ w) y v u| * c₀ ^ 2 ≤
        |fderiv ℝ (fderiv ℝ w) y v u| * ‖gradient ρ y‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    nlinarith [abs_nonneg (fderiv ℝ (fderiv ℝ w) y v u)]
  have hTT : ∀ y ∈ frontier U, ∀ t : E, ⟪t, gradient ρ y⟫_ℝ = 0 →
      fderiv ℝ (fderiv ℝ w) y t t ≤ KT * ‖t‖ ^ 2 := fun y hy t ht => by
    have := (le_abs_self _).trans (hTN y hy t ht t)
    nlinarith
  -- step 2: lower bound for the tangential second derivatives
  have hlow : ∀ y ∈ frontier U, ∀ t : E, ⟪t, gradient ρ y⟫_ℝ = 0 →
      μ * ‖t‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ w) y t t := by
    set Ks : Set (E × E) :=
      {p | p.1 ∈ frontier U ∧ ‖p.2‖ = 1 ∧ ⟪p.2, gradient ρ p.1⟫_ℝ = 0} with hKs
    have hunit : ∀ y ∈ frontier U, ∀ t : E, ⟪t, gradient ρ y⟫_ℝ = 0 → t ≠ 0 →
        (y, ‖t‖⁻¹ • t) ∈ Ks := fun y hy t ht h0 =>
      ⟨hy, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)],
        by rw [real_inner_smul_left, ht, mul_zero]⟩
    have hscale : ∀ y t (r : ℝ), t ≠ 0 → (r * ‖t‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ w) y t t ↔
        r ≤ fderiv ℝ (fderiv ℝ w) y (‖t‖⁻¹ • t) (‖t‖⁻¹ • t)) := by
      intro y t r h0
      have hn : 0 < ‖t‖ := norm_pos_iff.2 h0
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← sq, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    rcases Ks.eq_empty_or_nonempty with hemp | hne
    · intro y hy t ht
      by_cases h0 : t = 0
      · subst h0; simp
      · have := hunit y hy t ht h0
        rw [hemp] at this
        exact absurd this (notMem_empty _)
    -- the minimum point
    have hKsc : IsCompact Ks := by
      have hcomp : IsCompact (frontier U ×ˢ sphere (0 : E) 1) := hFc.prod (isCompact_sphere _ _)
      have hcont : ContinuousOn (fun p : E × E => ⟪p.2, gradient ρ p.1⟫_ℝ)
          (frontier U ×ˢ sphere (0 : E) 1) :=
        continuous_snd.continuousOn.inner
          ((hgradc.mono (frontier_subset_closure.trans hUO)).comp continuous_fst.continuousOn
            fun p hp => hp.1)
      have hcl := hcont.preimage_isClosed_of_isClosed hcomp.isClosed
        (isClosed_singleton (x := (0 : ℝ)))
      have hKeq : Ks = frontier U ×ˢ sphere (0 : E) 1 ∩
          (fun p : E × E => ⟪p.2, gradient ρ p.1⟫_ℝ) ⁻¹' {0} := by
        ext ⟨y, u⟩
        simp only [hKs, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_sphere_zero_iff_norm,
          mem_preimage, mem_singleton_iff, and_assoc]
      rw [hKeq]
      exact hcomp.of_isClosed_subset hcl inter_subset_left
    have hfc : ContinuousOn (fun p : E × E => fderiv ℝ (fderiv ℝ w) p.1 p.2 p.2) Ks := by
      have h1 : ContinuousOn (fun p : E × E => fderiv ℝ (fderiv ℝ w) p.1) Ks :=
        hD2c.comp continuous_fst.continuousOn fun p hp => hUV (frontier_subset_closure hp.1)
      exact (h1.clm_apply continuous_snd.continuousOn).clm_apply continuous_snd.continuousOn
    obtain ⟨⟨x₀, u₀⟩, ⟨hx₀, hu₀, hu₀t⟩, hmin⟩ := hKsc.exists_isMinOn hne hfc
    set m := fderiv ℝ (fderiv ℝ w) x₀ u₀ u₀ with hm
    have hmmin : ∀ y ∈ frontier U, ∀ u : E, ⟪u, gradient ρ y⟫_ℝ = 0 →
        m * ‖u‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ w) y u u := by
      intro y hy u hu
      by_cases h0 : u = 0
      · subst h0; simp
      · rw [hscale y u m h0]
        exact isMinOn_iff.1 hmin _ (hunit y hy u hu h0)
    have hm0 : 0 ≤ m := by
      have := hpsd x₀ (frontier_subset_closure hx₀) u₀
      rwa [hessian_inner] at this
    have hmK : m ≤ KT := by
      have := hTT x₀ hx₀ u₀ hu₀t
      rwa [hu₀, one_pow, mul_one] at this
    have hNN0 := hKN V w hV hUV hVO hwV hpsdU hdetU hC₁' hF₁ hwg x₀ hx₀ u₀ hu₀ hu₀t m
      ⟨hm0, hmK⟩ rfl hmmin
    -- `D²w(x₀) ≤ K''`
    set ν := ‖gradient ρ x₀‖⁻¹ • gradient ρ x₀ with hνdef
    have hNx : 0 < ‖gradient ρ x₀‖ := norm_pos_iff.2 (hν x₀ hx₀)
    have hν1 : ‖ν‖ = 1 := by
      rw [hνdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hNx.ne']
    have hνt : ∀ t : E, ⟪ν, t⟫_ℝ = 0 → ⟪t, gradient ρ x₀⟫_ℝ = 0 := fun t h => by
      rw [hνdef, real_inner_smul_left] at h
      rw [real_inner_comm]
      exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hNx.ne')
    have hx₀V : x₀ ∈ V := hUV (frontier_subset_closure hx₀)
    have hνν : ⟪hessian w x₀ ν, ν⟫_ℝ ≤ KN' / c₀ ^ 2 := by
      rw [hessian_inner, hνdef]
      simp only [map_smul, smul_apply, smul_eq_mul]
      have h1 : fderiv ℝ (fderiv ℝ w) x₀ (gradient ρ x₀) (gradient ρ x₀) ≤ KN' :=
        hNN0.trans (le_max_left _ _)
      have h2 : c₀ ^ 2 ≤ ‖gradient ρ x₀‖ ^ 2 := pow_le_pow_left₀ hc₀.le (hc₀ν x₀ hx₀) 2
      have h3 : 0 ≤ KN' := le_max_right _ _
      rw [← mul_assoc, ← sq, inv_pow, inv_mul_eq_div]
      calc fderiv ℝ (fderiv ℝ w) x₀ (gradient ρ x₀) (gradient ρ x₀) / ‖gradient ρ x₀‖ ^ 2
          ≤ KN' / ‖gradient ρ x₀‖ ^ 2 := div_le_div_of_nonneg_right h1 (by positivity)
        _ ≤ KN' / c₀ ^ 2 := div_le_div_of_nonneg_left h3 (by positivity) h2
    have hbound : ∀ v, ⟪hessian w x₀ v, v⟫_ℝ ≤ K'' * ‖v‖ ^ 2 := by
      intro v
      have := inner_le_of_tangential_normal (hsymm x₀ hx₀V) (hpsd x₀ (frontier_subset_closure hx₀))
        hν1 (KT := KT) (fun t ht => by rw [hessian_inner]; exact hTT x₀ hx₀ t (hνt t ht)) hνν v
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have hdetle := det_le_of_inner_le (hsymm x₀ hx₀V) (hpsd x₀ (frontier_subset_closure hx₀))
      hK''0 hbound hu₀
    rw [hessian_inner] at hdetle
    have hmμ : μ ≤ m := by
      rw [hμ, div_le_iff₀ (by positivity)]
      have := hdet1 x₀ (frontier_subset_closure hx₀)
      linarith
    intro y hy t ht
    exact (mul_le_mul_of_nonneg_right hmμ (sq_nonneg _)).trans (hmmin y hy t ht)
  -- step 3: the double normal derivative at `x`
  have hxV : x ∈ V := hUV (frontier_subset_closure hx)
  set ν := ‖gradient ρ x‖⁻¹ • gradient ρ x with hνdef
  have hNx : 0 < ‖gradient ρ x‖ := norm_pos_iff.2 (hν x hx)
  have hν1 : ‖ν‖ = 1 := by rw [hνdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hNx.ne']
  have hνt : ∀ t : E, ⟪ν, t⟫_ℝ = 0 → ⟪t, gradient ρ x⟫_ℝ = 0 := fun t h => by
    rw [hνdef, real_inner_smul_left] at h
    rw [real_inner_comm]
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hNx.ne')
  have hpsdx := hpsd x (frontier_subset_closure hx)
  have hN := inner_normal_le_of_det (hsymm x hxV) hpsdx hν1 hμ0
    (fun t ht => by rw [hessian_inner]; exact hlow x hx t (hνt t ht))
    (fun t ht => by
      rw [hessian_inner]
      have := hTN x hx t (hνt t ht) ν
      rwa [hν1, mul_one] at this)
  have hNN : ⟪hessian w x ν, ν⟫_ℝ ≤ NN := by
    refine hN.trans ?_
    have := hdet2 x (frontier_subset_closure hx)
    have : 0 ≤ (2 / μ) ^ (n - 1) := by positivity
    simp only [NN]
    nlinarith
  have hfin := inner_le_of_tangential_normal (hsymm x hxV) hpsdx hν1 (KT := KT)
    (fun t ht => by rw [hessian_inner]; exact hTT x hx t (hνt t ht)) hNN e
  rw [he, one_pow, mul_one] at hfin
  exact hfin

end MongeAmpere

end
