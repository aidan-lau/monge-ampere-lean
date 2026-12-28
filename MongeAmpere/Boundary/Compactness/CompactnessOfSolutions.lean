/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Compactness.LimitDiscontinuousData
public import MongeAmpere.Boundary.Compactness.SubsequenceExtraction

/-!
# Savin, Proposition 2.6 and Theorem 2.7

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §2.

* `detHessian_and_hasBdryData_of_hasBdryData`: limits (Def. 2.3) of solutions of `λ ≤ det D²u_k ≤ Λ`
  with boundary data `φ_k` (Def. 2.5, `-M ≤ φ_k ≤ M`) solve `λ ≤ det D²u ≤ Λ` with `u = φ` on `∂Ω`
  (Def. 2.5).
* `exists_subseq_tendsto_of_detHessian_bounds`: compactness of this class: with `Ω_k ⊆ B_R`
  containing balls `B_ϱ(z_k)`, a subsequence converges (Def. 2.3) to a solution in the same class.

## Deviations

* Constant right-hand sides `λ ≤ det D²u ≤ Λ` (viscosity sense), the form used downstream
  (Savin's Prop. 2.6 allows `f_k → f` uniformly).
* Uniform interior balls `B_ϱ(z_k) ⊆ Ω_k` are assumed in
  `exists_subseq_tendsto_of_detHessian_bounds` (they hold in Savin's classes `D_ϱ`, where the
  theorem is used). They guarantee a nonempty limit domain, which also contains a ball of radius
  `ϱ`.
* The uniform bound `|u_k| ≤ M + C(n, R, Λ)(2R)^{β_n}` is derived (`abs_le_of_hasBdryData`)
  rather than assumed.
* Prop. 2.6's convergence of the whole sequence via uniqueness is not stated;
  `exists_subseq_tendsto_of_detHessian_bounds` is in subsequence form, which is how Savin uses it.
-/

public section

open Set Filter Topology Metric

namespace MongeAmpere.BoundaryViscosity

variable {n : ℕ}

/-- **Savin, Proposition 2.6** (constant right-hand sides). Let `Ω_k ⊆ B_R` be nonempty open
convex sets and `u_k` convex with `λ ≤ det D²u_k ≤ Λ` in `Ω_k` (viscosity sense) and `u_k = φ_k`
on `∂Ω_k` (Def. 2.5) with `-M ≤ φ_k ≤ M`. If `u_k → u` and `φ_k → φ` (Def. 2.3), with `u` convex on
the nonempty bounded open convex set `Ω`, then `λ ≤ det D²u ≤ Λ` in `Ω` and `u = φ` on `∂Ω`. -/
theorem detHessian_and_hasBdryData_of_hasBdryData [NeZero n]
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {φ : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {Ω' : Set (EuclideanSpace ℝ (Fin n))} {u' : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ' : EuclideanSpace ℝ (Fin n) → EReal} {R M lam Lam : ℝ} (hΩo : ∀ k, IsOpen (Ω k))
    (hΩc : ∀ k, Convex ℝ (Ω k)) (hΩne : ∀ k, (Ω k).Nonempty) (hΩR : ∀ k, Ω k ⊆ ball 0 R)
    (hΩ'o : IsOpen Ω') (hΩ'c : Convex ℝ Ω') (hΩ'ne : Ω'.Nonempty)
    (hΩ'b : Bornology.IsBounded Ω') (hu : ∀ k, ConvexOn ℝ (Ω k) (u k))
    (hu' : ConvexOn ℝ Ω' u') (hlam : 0 < lam) (hle : lam ≤ Lam)
    (hGE : ∀ k, MongeAmpere.DetHessianGE (Ω k) (u k) lam)
    (hLE : ∀ k, MongeAmpere.DetHessianLE (Ω k) (u k) Lam)
    (hφk : ∀ k, HasBdryData (Ω k) (u k) (φ k))
    (hφM : ∀ k, ∀ z ∈ frontier (Ω k), ((-M : ℝ) : EReal) ≤ φ k z ∧ φ k z ≤ M)
    (h : GraphTendsto Ω u Ω' u') (hφ : DataTendsto Ω φ Ω' φ') :
    MongeAmpere.DetHessianGE Ω' u' lam ∧ MongeAmpere.DetHessianLE Ω' u' Lam ∧
      HasBdryData Ω' u' φ' := by
  have hΩb : ∀ k, Bornology.IsBounded (Ω k) := fun k => isBounded_ball.subset (hΩR k)
  have hR : 0 < R := by
    obtain ⟨x, hx⟩ := hΩne 0
    exact (norm_nonneg x).trans_lt (by simpa using hΩR 0 hx)
  have hLam : 0 < Lam := hlam.trans_le hle
  have hM : ∀ k, ∀ x ∈ Ω k, |u k x| ≤ M + bdryConst n R Lam * (2 * R) ^ MongeAmpere.betaN n :=
    fun k => abs_le_of_hasBdryData hR hLam (hΩo k) (hΩc k) (hΩne k) (hΩR k) (hu k) (hLE k)
      (hφk k) (hφM k)
  obtain ⟨h1, h2⟩ := detHessian_of_graphTendsto hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b hu hu' hM h
    hlam hle hGE hLE
  exact ⟨h1, h2, hasBdryData_of_graphTendsto_of_hasBdryData hΩo hΩc hΩne hΩR hΩ'o hΩ'c hΩ'ne
    hΩ'b hu hu' hLam hLE hφk (fun k z hz => (hφM k z hz).2) h hφ⟩

/-- **Savin, Theorem 2.7** (compactness), with uniform interior balls. Let `Ω_k ⊆ B_R` be open
convex sets containing balls `B_ϱ(z_k)`, `u_k` convex with `λ ≤ det D²u_k ≤ Λ` in `Ω_k`
(viscosity sense) and `u_k = φ_k` on `∂Ω_k` (Def. 2.5) with `-M ≤ φ_k ≤ M`. Then a subsequence
`u_{ψ k} → u`, `φ_{ψ k} → φ` (Def. 2.3), where `Ω ⊆ B̄_R` is open convex and contains a ball
`B_ϱ(z₀)`, `u` is convex with `λ ≤ det D²u ≤ Λ` in `Ω` and `u = φ` on `∂Ω` (Def. 2.5), and
`|u| ≤ M + C(n, R, Λ)(2R)^{β_n}`. -/
theorem exists_subseq_tendsto_of_detHessian_bounds [NeZero n]
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {φ : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {R M ϱ lam Lam : ℝ} {z : ℕ → EuclideanSpace ℝ (Fin n)} (hΩo : ∀ k, IsOpen (Ω k))
    (hΩc : ∀ k, Convex ℝ (Ω k)) (hΩR : ∀ k, Ω k ⊆ ball 0 R) (hϱ : 0 < ϱ)
    (hz : ∀ k, ball (z k) ϱ ⊆ Ω k) (hu : ∀ k, ConvexOn ℝ (Ω k) (u k)) (hlam : 0 < lam)
    (hle : lam ≤ Lam) (hGE : ∀ k, MongeAmpere.DetHessianGE (Ω k) (u k) lam)
    (hLE : ∀ k, MongeAmpere.DetHessianLE (Ω k) (u k) Lam)
    (hφk : ∀ k, HasBdryData (Ω k) (u k) (φ k))
    (hφM : ∀ k, ∀ x ∈ frontier (Ω k), ((-M : ℝ) : EReal) ≤ φ k x ∧ φ k x ≤ M) :
    ∃ (ψ : ℕ → ℕ) (Ω' : Set (EuclideanSpace ℝ (Fin n))) (u' : EuclideanSpace ℝ (Fin n) → ℝ)
      (φ' : EuclideanSpace ℝ (Fin n) → EReal) (z₀ : EuclideanSpace ℝ (Fin n)),
      StrictMono ψ ∧ IsOpen Ω' ∧ Convex ℝ Ω' ∧ ball z₀ ϱ ⊆ Ω' ∧ Ω' ⊆ closedBall 0 R ∧
      ConvexOn ℝ Ω' u' ∧ GraphTendsto (fun k => Ω (ψ k)) (fun k => u (ψ k)) Ω' u' ∧
      DataTendsto (fun k => Ω (ψ k)) (fun k => φ (ψ k)) Ω' φ' ∧
      MongeAmpere.DetHessianGE Ω' u' lam ∧ MongeAmpere.DetHessianLE Ω' u' Lam ∧
      HasBdryData Ω' u' φ' ∧
      ∀ x ∈ Ω', |u' x| ≤ M + bdryConst n R Lam * (2 * R) ^ MongeAmpere.betaN n := by
  have hΩne : ∀ k, (Ω k).Nonempty := fun k => ⟨z k, hz k (mem_ball_self hϱ)⟩
  have hΩb : ∀ k, Bornology.IsBounded (Ω k) := fun k => isBounded_ball.subset (hΩR k)
  have hR : 0 < R := by
    obtain ⟨x, hx⟩ := hΩne 0
    exact (norm_nonneg x).trans_lt (by simpa using hΩR 0 hx)
  have hLam : 0 < Lam := hlam.trans_le hle
  have hM : ∀ k, ∀ x ∈ Ω k, |u k x| ≤ M + bdryConst n R Lam * (2 * R) ^ MongeAmpere.betaN n :=
    fun k => abs_le_of_hasBdryData hR hLam (hΩo k) (hΩc k) (hΩne k) (hΩR k) (hu k) (hLE k)
      (hφk k) (hφM k)
  set M₁ := M + bdryConst n R Lam * (2 * R) ^ MongeAmpere.betaN n with hM₁
  have hMM₁ : M ≤ M₁ := le_add_of_nonneg_right
    (mul_nonneg (bdryConst_nonneg n hR.le Lam) (Real.rpow_nonneg (by positivity) _))
  have hφM₁ : ∀ k, ∀ x ∈ frontier (Ω k), ((-M₁ : ℝ) : EReal) ≤ φ k x ∧ φ k x ≤ M₁ :=
    fun k x hx => ⟨(EReal.coe_le_coe_iff.2 (neg_le_neg hMM₁)).trans (hφM k x hx).1,
      (hφM k x hx).2.trans (EReal.coe_le_coe_iff.2 hMM₁)⟩
  obtain ⟨ψ, Ω', u', φ', z₀, hψ, hΩ'o, hΩ'c, hball, hΩ'R, hu', hG, hD⟩ :=
    exists_subseq_graphTendsto_dataTendsto hΩo hΩc hΩR hϱ hz hu hM hφM₁
  have hΩ'ne : Ω'.Nonempty := ⟨z₀, hball (mem_ball_self hϱ)⟩
  have hΩ'b : Bornology.IsBounded Ω' := isBounded_closedBall.subset hΩ'R
  obtain ⟨h1, h2, h3⟩ := detHessian_and_hasBdryData_of_hasBdryData (fun k => hΩo (ψ k))
      (fun k => hΩc (ψ k))
    (fun k => hΩne (ψ k)) (fun k => hΩR (ψ k)) hΩ'o hΩ'c hΩ'ne hΩ'b (fun k => hu (ψ k)) hu'
    hlam hle (fun k => hGE (ψ k)) (fun k => hLE (ψ k)) (fun k => hφk (ψ k))
    (fun k => hφM (ψ k)) hG hD
  refine ⟨ψ, Ω', u', φ', z₀, hψ, hΩ'o, hΩ'c, hball, hΩ'R, hu', hG, hD, h1, h2, h3, ?_⟩
  exact fun x hx => abs_le_of_graphTendsto (fun k => hΩo (ψ k)) (fun k => hΩc (ψ k))
    (fun k => hΩne (ψ k)) (fun k => hΩb (ψ k)) hΩ'o hΩ'c hΩ'ne hΩ'b (fun k => hu (ψ k)) hu'
    (fun k => hM (ψ k)) hG hx

end MongeAmpere.BoundaryViscosity

end
