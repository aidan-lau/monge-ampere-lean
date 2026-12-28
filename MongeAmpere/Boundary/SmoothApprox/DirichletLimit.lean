/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Compactness.CompactnessOfSolutions
public import MongeAmpere.Boundary.Viscosity.DiscontinuousComparison
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Passing to the limit in approximating Dirichlet problems

Let `D_m ⊆ B_R` be open convex sets containing balls `B_ϱ(z_m)`, `u_m` convex viscosity solutions of
`det D²u_m = a` in `D_m` with `u_m = g_m` on `∂D_m` (Def. 2.5, `|g_m| ≤ M` on `∂D_m`). If
`D̄_m → Ω̄` (Hausdorff) for an open convex `Ω`, and `g_m|_{∂D_m} → G|_{∂Ω}` (Def. 2.3 b)), then the
whole sequence converges (Def. 2.3) to the unique convex viscosity solution `w` of `det D²w = a` in
`Ω` with `w = G` on `∂Ω` (Def. 2.5) (`exists_limit_solution`).

Route: Savin's Theorem 2.7 (`BoundaryViscosity.exists_subseq_tendsto_of_detHessian_bounds`) gives a
subsequence converging to a solution on some limit domain `Ω'` with some limit data `φ'`; the domain
is identified through `BoundaryViscosity.tendsto_hausdorffEDist_closure_of_graphTendsto`
(`Ω̄' = Ω̄`, hence `Ω' = Ω`), and the data through the closures of the data graphs (Def. 2.5 only
sees the closed convex hull). Uniqueness (`eqOn_of_hasBdryData`, from the comparison principle
`BoundaryViscosity.le_of_hasBdryData`) removes the subsequence.
-/

public section

open Set Metric Filter Topology EMetric
open scoped ENNReal

namespace MongeAmpere.SmoothApproximation

open MongeAmpere MongeAmpere.BoundaryViscosity

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Uniqueness** for Def. 2.5 data ([S] p. 4, 6): two convex viscosity solutions of
`det D²u = a` (`a > 0`) on a bounded open convex set with the same Def. 2.5 data coincide. -/
theorem eqOn_of_hasBdryData [NeZero n] {Ω : Set E} {u v : E → ℝ} {φ : E → EReal} {a : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω) (hu : ConvexOn ℝ Ω u)
    (hv : ConvexOn ℝ Ω v) (ha : 0 < a) (huGE : DetHessianGE Ω u a) (huLE : DetHessianLE Ω u a)
    (hvGE : DetHessianGE Ω v a) (hvLE : DetHessianLE Ω v a) (huφ : HasBdryData Ω u φ)
    (hvφ : HasBdryData Ω v φ) : EqOn u v Ω := fun x hx =>
  le_antisymm
    (le_of_hasBdryData hΩo hΩc hΩb hu hv ha le_rfl huGE hvLE huφ hvφ (fun _ _ => le_rfl) x hx)
    (le_of_hasBdryData hΩo hΩc hΩb hv hu ha le_rfl hvGE huLE hvφ huφ (fun _ _ => le_rfl) x hx)

/-- Two sets whose distances to the terms of a common sequence tend to `0` have the same
closure. -/
private theorem closure_eq_of_tendsto {α : Type*} [PseudoEMetricSpace α] {A : ℕ → Set α}
    {B C : Set α}
    (hB : Tendsto (fun k => hausdorffEDist (A k) B) atTop (𝓝 0))
    (hC : Tendsto (fun k => hausdorffEDist (A k) C) atTop (𝓝 0)) : closure B = closure C := by
  rw [← hausdorffEDist_zero_iff_closure_eq_closure]
  have hsum : Tendsto (fun k => hausdorffEDist (A k) B + hausdorffEDist (A k) C) atTop
      (𝓝 0) := by simpa using hB.add hC
  refine le_antisymm (ge_of_tendsto' hsum fun k => ?_) bot_le
  calc hausdorffEDist B C ≤ hausdorffEDist B (A k) + hausdorffEDist (A k) C :=
        hausdorffEDist_triangle
    _ = hausdorffEDist (A k) B + hausdorffEDist (A k) C := by rw [hausdorffEDist_comm]

/-- **A convergent subsequence with identified limit.** Under the hypotheses of
`exists_limit_solution`, a subsequence converges (Def. 2.3) to a convex viscosity solution `w`
of `det D²w = a` in `Ω` with `w = G` on `∂Ω` (Def. 2.5). -/
theorem exists_limit_subseq [NeZero n] {D : ℕ → Set E} {u g : ℕ → E → ℝ} {Ω : Set E}
    {G : E → ℝ} {R M ϱ a : ℝ} {z : ℕ → E} (hDo : ∀ m, IsOpen (D m))
    (hDc : ∀ m, Convex ℝ (D m)) (hDR : ∀ m, D m ⊆ ball 0 R) (hϱ : 0 < ϱ)
    (hz : ∀ m, ball (z m) ϱ ⊆ D m) (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (ha : 0 < a) (hu : ∀ m, ConvexOn ℝ (D m) (u m)) (hGE : ∀ m, DetHessianGE (D m) (u m) a)
    (hLE : ∀ m, DetHessianLE (D m) (u m) a)
    (hbd : ∀ m, HasBdryData (D m) (u m) fun x => (g m x : EReal))
    (hgM : ∀ m, ∀ x ∈ frontier (D m), |g m x| ≤ M)
    (hcl : Tendsto (fun m => hausdorffEDist (closure (D m)) (closure Ω)) atTop (𝓝 0))
    (hdata : DataTendsto D (fun m x => (g m x : EReal)) Ω fun x => (G x : EReal)) :
    ∃ (ψ : ℕ → ℕ) (w : E → ℝ), StrictMono ψ ∧ ConvexOn ℝ Ω w ∧ DetHessianGE Ω w a ∧
      DetHessianLE Ω w a ∧ HasBdryData Ω w (fun x => (G x : EReal)) ∧
      GraphTendsto (fun k => D (ψ k)) (fun k => u (ψ k)) Ω w := by
  have hφM : ∀ k, ∀ x ∈ frontier (D k),
      ((-M : ℝ) : EReal) ≤ ((g k x : ℝ) : EReal) ∧ ((g k x : ℝ) : EReal) ≤ (M : EReal) :=
    fun k x hx => ⟨EReal.coe_le_coe_iff.2 (neg_le_of_abs_le (hgM k x hx)),
      EReal.coe_le_coe_iff.2 (le_of_abs_le (hgM k x hx))⟩
  obtain ⟨ψ, Ω', u', φ', z₀, hψ, hΩ'o, hΩ'c, hball, -, hu', hG, hD, h1, h2, h3, -⟩ :=
    exists_subseq_tendsto_of_detHessian_bounds hDo hDc hDR hϱ hz hu ha le_rfl hGE hLE hbd hφM
  -- the limit domain is `Ω`
  have hcl' := tendsto_hausdorffEDist_closure_of_graphTendsto hG
  have hclψ : Tendsto (fun k => hausdorffEDist (closure (D (ψ k))) (closure Ω)) atTop (𝓝 0) :=
    hcl.comp hψ.tendsto_atTop
  have hcleq : closure (closure Ω) = closure (closure Ω') := closure_eq_of_tendsto hclψ hcl'
  rw [closure_closure, closure_closure] at hcleq
  have hΩ' : Ω' = Ω := by
    rw [← interior_closure_eq_of_isOpen_convex hΩ'o hΩ'c ⟨z₀, hball (mem_ball_self hϱ)⟩,
      ← interior_closure_eq_of_isOpen_convex hΩo hΩc hΩne, hcleq]
  subst hΩ'
  -- the limit data are `G`
  have hdψ : DataTendsto (fun k => D (ψ k)) (fun k x => (g (ψ k) x : EReal)) Ω'
      fun x => (G x : EReal) := hdata.comp hψ.tendsto_atTop
  have hdeq : closure (dataGraph Ω' φ') = closure (dataGraph Ω' fun x => (G x : EReal)) :=
    closure_eq_of_tendsto hD hdψ
  refine ⟨ψ, u', hψ, hu', h1, h2, ?_, hG⟩
  unfold HasBdryData envelopeGraph at h3 ⊢
  rw [← closedConvexHull_closure_eq_closedConvexHull, ← hdeq,
    closedConvexHull_closure_eq_closedConvexHull]
  exact h3

/-- **Passing to the limit** (§3.3 `infra:boundary_dirichlet`, [S] Prop. 2.6, Thm 2.7). Let
`D_m ⊆ B_R` be open convex sets containing balls `B_ϱ(z_m)`, `u_m` convex with
`a ≤ det D²u_m ≤ a` (viscosity) in `D_m` and `u_m = g_m` on `∂D_m` (Def. 2.5), `|g_m| ≤ M` on
`∂D_m`. Let `Ω` be a bounded open convex set with `D̄_m → Ω̄` (Hausdorff) and
`g_m|_{∂D_m} → G|_{∂Ω}` (Def. 2.3 b)). Then there is a convex `w` with `a ≤ det D²w ≤ a` in `Ω`,
`w = G` on `∂Ω` (Def. 2.5), and `u_m → w` (Def. 2.3, the whole sequence). -/
theorem exists_limit_solution [NeZero n] {D : ℕ → Set E} {u g : ℕ → E → ℝ} {Ω : Set E}
    {G : E → ℝ} {R M ϱ a : ℝ} {z : ℕ → E} (hDo : ∀ m, IsOpen (D m))
    (hDc : ∀ m, Convex ℝ (D m)) (hDR : ∀ m, D m ⊆ ball 0 R) (hϱ : 0 < ϱ)
    (hz : ∀ m, ball (z m) ϱ ⊆ D m) (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩb : Bornology.IsBounded Ω)
    (ha : 0 < a) (hu : ∀ m, ConvexOn ℝ (D m) (u m)) (hGE : ∀ m, DetHessianGE (D m) (u m) a)
    (hLE : ∀ m, DetHessianLE (D m) (u m) a)
    (hbd : ∀ m, HasBdryData (D m) (u m) fun x => (g m x : EReal))
    (hgM : ∀ m, ∀ x ∈ frontier (D m), |g m x| ≤ M)
    (hcl : Tendsto (fun m => hausdorffEDist (closure (D m)) (closure Ω)) atTop (𝓝 0))
    (hdata : DataTendsto D (fun m x => (g m x : EReal)) Ω fun x => (G x : EReal)) :
    ∃ w : E → ℝ, ConvexOn ℝ Ω w ∧ DetHessianGE Ω w a ∧ DetHessianLE Ω w a ∧
      HasBdryData Ω w (fun x => (G x : EReal)) ∧ GraphTendsto D u Ω w := by
  obtain ⟨-, w, -, hw, hwGE, hwLE, hwbd, -⟩ := exists_limit_subseq hDo hDc hDR hϱ hz hΩo hΩc
    hΩne ha hu hGE hLE hbd hgM hcl hdata
  refine ⟨w, hw, hwGE, hwLE, hwbd, ?_⟩
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, w', -, hw', hw'GE, hw'LE, hw'bd, hG'⟩ := exists_limit_subseq
    (D := fun k => D (ns k)) (u := fun k => u (ns k)) (g := fun k => g (ns k))
    (z := fun k => z (ns k)) (fun m => hDo _) (fun m => hDc _) (fun m => hDR _) hϱ
    (fun m => hz _) hΩo hΩc hΩne ha (fun m => hu _) (fun m => hGE _) (fun m => hLE _)
    (fun m => hbd _) (fun m => hgM _) (hcl.comp hns) (hdata.comp hns)
  refine ⟨ψ, ?_⟩
  have heq : EqOn w' w Ω :=
    eqOn_of_hasBdryData hΩo hΩc hΩb hw' hw ha hw'GE hw'LE hwGE hwLE hw'bd hwbd
  have hgr : upperGraph Ω w' = upperGraph Ω w := by
    ext p
    simp only [upperGraph, mem_ofPred_eq]
    constructor
    · rintro ⟨hp, hle⟩; exact ⟨hp, by rw [← heq hp]; exact hle⟩
    · rintro ⟨hp, hle⟩; exact ⟨hp, by rw [heq hp]; exact hle⟩
  unfold GraphTendsto at hG'
  rw [hgr] at hG'
  exact hG'

end MongeAmpere.SmoothApproximation

end
