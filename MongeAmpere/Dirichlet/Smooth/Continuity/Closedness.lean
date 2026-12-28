/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Module.Determinant
import MongeAmpere.Dirichlet.Smooth.Continuity.C2AlphaCompactness
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.PathC2AlphaBound
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryAuxiliary
import MongeAmpere.Dirichlet.Smooth.Continuity.Path
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Closedness of the continuity set

`exists_continuityPath_limit`: along the continuity path `f_t = (1 - t) d + t Λ`, a sequence of
convex solutions `w_k` (`C⁴` on open sets containing `closure U`) at times `τ_k → t` has a
limit `v` which is a convex solution at time `t`, continuous on `closure U` and with a uniform
`C^{2,α}(U)` bound (constants `α`, `K` independent of the sequence).

Proof: the uniform bounds of G1 (`exists_continuityPath_C2Alpha_bound`) are a common
`HasC2AlphaBound U (w k) α K`; `exists_limit_of_hasC2AlphaBound` extracts a subsequence; the
equation passes to the limit pointwise (`D²w_k x → D²v x` and continuity of `det`), and so do
convexity and the boundary values (uniform convergence on `closure U`).

Also `solution_of_eqOn` (transfer to an extension) and `one_mem_of_continuity`, the
topological part of the continuity method (used in
`Dirichlet/Smooth/ExistsUniqueOfRegularity.lean`).
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `‖∇w x‖ = ‖Dw x‖`. -/
theorem norm_gradient_eq_norm_fderiv_close (w : E → ℝ) (x : E) :
    ‖gradient w x‖ = ‖fderiv ℝ w x‖ := by
  rw [gradient]
  exact LinearIsometryEquiv.norm_map _ _

/-- The `C^{2,α}` bounds of G1 in the form `HasC2AlphaBound U w α K`. -/
theorem hasC2AlphaBound_of_bounds {U : Set E} (hUo : IsOpen U) {O : Set E}
    (hUO : closure U ⊆ O) {w : E → ℝ} (hw : ContDiffOn ℝ 4 w O) {α K : ℝ}
    (hb : ∀ x ∈ closure U, ∀ y ∈ closure U, |w x| + ‖gradient w x‖ ≤ K ∧
      ‖fderiv ℝ (gradient w) x‖ ≤ K ∧
      ‖fderiv ℝ (gradient w) x - fderiv ℝ (gradient w) y‖ ≤ K * dist x y ^ α) :
    MongeAmpere.HasC2AlphaBound U w α K := by
  refine ⟨hUo, (hw.of_le (by norm_num)).mono (subset_closure.trans hUO), fun x hx y hy => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hb x (subset_closure hx) y (subset_closure hy)
  rw [norm_gradient_eq_norm_fderiv_close] at h1
  have h2' : ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ K := by
    rw [← norm_hessian_eq]; exact h2
  have h3' : ‖fderiv ℝ (fderiv ℝ w) x - fderiv ℝ (fderiv ℝ w) y‖ ≤ K * dist x y ^ α := by
    rw [← norm_hessian_sub]; exact h3
  refine ⟨?_, ?_, h2', h3'⟩
  · have := norm_nonneg (fderiv ℝ w x); linarith
  · have := abs_nonneg (w x); linarith

/-- If `D²u_k x → D²v x` then `det D²u_k x → det D²v x` (`D²` the Hessian
`fderiv ℝ (gradient ·)`). -/
theorem tendsto_det_hessian {u : ℕ → E → ℝ} {v : E → ℝ} {x : E}
    (h : Tendsto (fun k => fderiv ℝ (fderiv ℝ (u k)) x) atTop (𝓝 (fderiv ℝ (fderiv ℝ v) x))) :
    Tendsto (fun k => (fderiv ℝ (gradient (u k)) x).det) atTop
      (𝓝 (fderiv ℝ (gradient v) x).det) := by
  set J : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap with hJ
  have hH : ∀ φ : E → ℝ, fderiv ℝ (gradient φ) x = J.comp (fderiv ℝ (fderiv ℝ φ) x) :=
    fun φ => hessian_eq_comp_bdry φ x
  simp_rw [hH]
  have hc : Continuous fun A : E →L[ℝ] StrongDual ℝ E => (J.comp A).det :=
    (contDiff_det_euclidean (m := 0)).continuous.comp
      (ContinuousLinearMap.compL ℝ E (StrongDual ℝ E) E J).continuous
  exact (hc.tendsto _).comp h

/-- **Closedness along the continuity path.** -/
theorem exists_continuityPath_limit [NeZero n] {U : Set E}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {g : E → ℝ} (hg : ContDiff ℝ ∞ g)
    {S : Set E} (hS : IsOpen S) (hUS : closure U ⊆ S) {d : E → ℝ} (hd : ContDiffOn ℝ ∞ d S)
    {Λ Λ₁ Λ₂ : ℝ} (hΛ₁ : 0 < Λ₁)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure U,
      Λ₁ ≤ (1 - t) * d x + t * Λ ∧ (1 - t) * d x + t * Λ ≤ Λ₂) :
    ∃ α K : ℝ, 0 < α ∧ α < 1 ∧ ∀ (τ : ℕ → ℝ) (t : ℝ) (O : ℕ → Set E) (w : ℕ → E → ℝ),
      (∀ k, τ k ∈ Icc (0 : ℝ) 1) → Tendsto τ atTop (𝓝 t) →
      (∀ k, IsOpen (O k)) → (∀ k, closure U ⊆ O k) → (∀ k, ContDiffOn ℝ 4 (w k) (O k)) →
      (∀ k, ConvexOn ℝ (closure U) (w k)) →
      (∀ k, ∀ x ∈ U, (fderiv ℝ (gradient (w k)) x).det = (1 - τ k) * d x + τ k * Λ) →
      (∀ k, ∀ x ∈ frontier U, w k x = g x) →
      ∃ v : E → ℝ, ContinuousOn v (closure U) ∧ MongeAmpere.HasC2AlphaBound U v α K ∧
        ConvexOn ℝ (closure U) v ∧
        (∀ x ∈ U, (fderiv ℝ (gradient v) x).det = (1 - t) * d x + t * Λ) ∧
        ∀ x ∈ frontier U, v x = g x := by
  obtain ⟨α, K, hα0, hα1, hG1⟩ := exists_continuityPath_C2Alpha_bound hU hg hS hUS hd hΛ₁ hf
  refine ⟨α, K, hα0, hα1, fun τ t O w hτ hτt hO hUO hw hconv hdet hbd => ?_⟩
  have hUo : IsOpen U := hU.1
  have hUb : Bornology.IsBounded U := hU.2.2.1
  have hUc : Convex ℝ U := hU.2.2.2.1
  have hwc : ∀ k, ContinuousOn (w k) (closure U) := fun k =>
    (hw k).continuousOn.mono (hUO k)
  have hwb : ∀ k, MongeAmpere.HasC2AlphaBound U (w k) α K := fun k =>
    hasC2AlphaBound_of_bounds hUo (hUO k) (hw k)
      (hG1 (τ k) (hτ k) (O k) (w k) (hO k) (hUO k) (hw k) (hconv k) (hdet k) (hbd k))
  obtain ⟨φ, hφ, v, hvc, hvb, hunif, hpt⟩ := exists_limit_of_hasC2AlphaBound hUb hUc hα0 hwc hwb
  have hpt0 : ∀ x ∈ closure U, Tendsto (fun k => w (φ k) x) atTop (𝓝 (v x)) := fun x hx =>
    hunif.tendsto_at hx
  have hτφ : Tendsto (fun k => τ (φ k)) atTop (𝓝 t) := hτt.comp hφ.tendsto_atTop
  refine ⟨v, hvc, hvb, ⟨hUc.closure, fun x hx y hy a b ha hb hab => ?_⟩, fun x hx => ?_,
    fun x hx => ?_⟩
  · have hxy : a • x + b • y ∈ closure U := hUc.closure hx hy ha hb hab
    refine le_of_tendsto_of_tendsto' (hpt0 _ hxy)
      (((hpt0 x hx).const_mul a).add ((hpt0 y hy).const_mul b)) fun k => ?_
    exact (hconv (φ k)).2 hx hy ha hb hab
  · have h1 := tendsto_det_hessian (u := fun k => w (φ k)) (hpt x hx).2
    have h2 : Tendsto (fun k => (1 - τ (φ k)) * d x + τ (φ k) * Λ) atTop
        (𝓝 ((1 - t) * d x + t * Λ)) :=
      ((tendsto_const_nhds.sub hτφ).mul tendsto_const_nhds).add (hτφ.mul tendsto_const_nhds)
    refine tendsto_nhds_unique h1 ?_
    refine h2.congr fun k => ?_
    exact (hdet (φ k) x hx).symm
  · have hxc : x ∈ closure U := frontier_subset_closure hx
    refine tendsto_nhds_unique (hpt0 x hxc) ?_
    refine tendsto_const_nhds.congr fun k => ?_
    exact (hbd (φ k) x hx).symm

/-- Transfer of a solution of the Dirichlet problem to a function agreeing with it on
`closure U` (used to pass from a `C^{2,α}(closure U)` solution to its `C^m` extension). -/
theorem solution_of_eqOn {U : Set E} (hUo : IsOpen U) {v W F g : E → ℝ}
    (hEq : EqOn W v (closure U)) (hconv : ConvexOn ℝ (closure U) v)
    (hdet : ∀ x ∈ U, (fderiv ℝ (gradient v) x).det = F x)
    (hbd : ∀ x ∈ frontier U, v x = g x) :
    ConvexOn ℝ (closure U) W ∧ (∀ x ∈ U, (fderiv ℝ (gradient W) x).det = F x) ∧
      ∀ x ∈ frontier U, W x = g x := by
  refine ⟨hconv.congr fun x hx => (hEq hx).symm, fun x hx => ?_, fun x hx => ?_⟩
  · have hev : W =ᶠ[𝓝 x] v := by
      filter_upwards [hUo.mem_nhds hx] with y hy
      exact hEq (subset_closure hy)
    have h := MongeAmpere.hessian_congr hev
    rw [MongeAmpere.hessian_def, MongeAmpere.hessian_def] at h
    rw [h]
    exact hdet x hx
  · rw [hEq (frontier_subset_closure hx)]
    exact hbd x hx

/-- **The continuity argument** (topological part): a set `T` containing `0`, relatively
open in `[0, 1]` (every `t ∈ T` has a neighbourhood in `[0, 1]` inside `T`) and sequentially
closed, contains `1`. -/
theorem one_mem_of_continuity {T : Set ℝ} (h0 : (0 : ℝ) ∈ T)
    (hopen : ∀ t ∈ T, ∃ ε > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < ε → s ∈ T)
    (hclosed : ∀ (τ : ℕ → ℝ) (t : ℝ), (∀ k, τ k ∈ T) → Tendsto τ atTop (𝓝 t) → t ∈ T) :
    (1 : ℝ) ∈ T := by
  have hTc : IsClosed T := IsSeqClosed.isClosed fun τ t hτ hlim => hclosed τ t hτ hlim
  have hsub : Icc (0 : ℝ) 1 ⊆ T := by
    refine (hTc.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin h0 fun x hx => ?_
    obtain ⟨ε, hε, hε'⟩ := hopen x hx.1
    have hx1 : x < 1 := hx.2.2
    rw [mem_nhdsGT_iff_exists_Ioo_subset]
    refine ⟨min (x + ε) 1, lt_min (by linarith) hx1, fun s hs => ?_⟩
    have hs1 : s < x + ε := hs.2.trans_le (min_le_left _ _)
    have hs2 : s < 1 := hs.2.trans_le (min_le_right _ _)
    refine hε' s ⟨(hx.2.1.trans hs.1.le), hs2.le⟩ ?_
    rw [abs_lt]; constructor <;> linarith [hs.1]
  exact hsub ⟨zero_le_one, le_rfl⟩

end MongeAmpere

end
