/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.StrictConvexity.GaussCurvature.Faces
public import MongeAmpere.StrictConvexity.GaussCurvature.HausdorffLimit

/-!
# Corollary 3 (b): uniformity over the class `𝒦(n, lam₁, lam₂)`

Step 5 of Corollary 3 (`cor3:step5`): the strict-convexity modulus `σ` and the `C¹` modulus `τ` of
`∂Γ` tend to `0` uniformly over `Γ ∈ 𝒦(n, lam₁, lam₂)`. Both follow by contradiction from the
compactness of `𝒦` (Step 4, `StrictConvexity/GaussCurvature/HausdorffLimit.lean`) and Corollary 3
(a) for the limit body (`StrictConvexity/GaussCurvature/Faces.lean`).

## Main results

* `exists_forall_diam_cap_le`: `σ(0⁺) = 0`.
* `exists_forall_norm_sub_le`: `τ(0⁺) = 0`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ} {lam₁ lam₂ : ℝ}

/-- Each coordinate of a sequence in a product converges along with the sequence. -/
private theorem tendsto_fst' {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : ℕ → α × β} {a : α × β} (h : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun k => (f k).1) atTop (𝓝 a.1) :=
  (continuous_fst.tendsto a).comp h

private theorem tendsto_snd' {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : ℕ → α × β} {a : α × β} (h : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun k => (f k).2) atTop (𝓝 a.2) :=
  (continuous_snd.tendsto a).comp h

/-- A point of `B̄ₙ` lies in `B̄_{n+1}`. -/
private theorem mem_closedBall_succ {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ n) :
    x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ((n : ℝ) + 1) := by
  rw [mem_closedBall_zero_iff]
  linarith

/-- A unit vector lies in `B̄_{n+1}`. -/
private theorem mem_closedBall_succ_of_norm_eq_one {x : EuclideanSpace ℝ (Fin n)}
    (hx : ‖x‖ = 1) : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ((n : ℝ) + 1) := by
  rw [mem_closedBall_zero_iff, hx]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

/-- **Step 5** (`cor3:step5`), first half: `σ(ρ) → 0` as `ρ ↓ 0`, uniformly over `𝒦`. -/
theorem exists_forall_diam_cap_le (hn : 2 ≤ n) (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂)
    {η : ℝ} (hη : 0 < η) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ Γ : Set (EuclideanSpace ℝ (Fin n)), IsCompact Γ → Convex ℝ Γ →
      closedBall 0 1 ⊆ Γ → Γ ⊆ closedBall 0 n →
      HasGaussCurvatureBetween Γ lam₁ lam₂ →
      ∀ p ∈ frontier Γ, ∀ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 →
        (∀ x ∈ Γ, ⟪ν, x - p⟫ ≤ 0) →
        ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → diam {x ∈ Γ | -ρ ≤ ⟪ν, x - p⟫} ≤ η := by
  by_contra hcon
  have hseq : ∀ k : ℕ, ∃ Γ : Set (EuclideanSpace ℝ (Fin n)),
      (IsCompact Γ ∧ Convex ℝ Γ ∧ closedBall 0 1 ⊆ Γ ∧ Γ ⊆ closedBall 0 n ∧
        HasGaussCurvatureBetween Γ lam₁ lam₂) ∧
      ∃ p, p ∈ Γ ∧ ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧ (∀ x ∈ Γ, ⟪ν, x - p⟫ ≤ 0) ∧
        ∃ x, x ∈ Γ ∧ -(1 / ((k : ℝ) + 1)) ≤ ⟪ν, x - p⟫ ∧ η / 2 < dist x p := by
    intro k
    by_contra hk
    refine hcon ⟨1 / ((k : ℝ) + 1), by positivity,
      fun Γ hc hcv hin hout hG p hp ν hν hsupp ρ hρ hρk => ?_⟩
    have hpΓ : p ∈ Γ := hc.isClosed.frontier_subset hp
    have hnear : ∀ z ∈ {x ∈ Γ | -ρ ≤ ⟪ν, x - p⟫}, dist z p ≤ η / 2 := by
      intro z hz
      by_contra hlt
      exact hk ⟨Γ, ⟨hc, hcv, hin, hout, hG⟩, p, hpΓ, ν, hν, hsupp, z, hz.1,
        by linarith [hz.2], not_le.1 hlt⟩
    refine diam_le_of_forall_dist_le hη.le fun x hx y hy => ?_
    calc dist x y ≤ dist x p + dist p y := dist_triangle _ _ _
      _ ≤ η / 2 + η / 2 := add_le_add (hnear x hx) (by rw [dist_comm]; exact hnear y hy)
      _ = η := by ring
  choose Γs hcls ps hps νs hνs hsupps xs hxs hcap hfar using hseq
  set B := closedBall (0 : EuclideanSpace ℝ (Fin n)) ((n : ℝ) + 1)
  have hS : IsCompact (B ×ˢ B ×ˢ B) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hz : ∀ k, (ps k, νs k, xs k) ∈ B ×ˢ B ×ˢ B := fun k =>
    ⟨mem_closedBall_succ (mem_closedBall_zero_iff.1 ((hcls k).2.2.2.1 (hps k))),
      mem_closedBall_succ_of_norm_eq_one (hνs k),
      mem_closedBall_succ (mem_closedBall_zero_iff.1 ((hcls k).2.2.2.1 (hxs k)))⟩
  obtain ⟨L, θ, zl, hθ, hLne, hLc, hLconv, hLin, hLout, hLG, hlim, hzl⟩ :=
    exists_limit hlam₁ hlam (fun k => (hcls k).1) (fun k => (hcls k).2.1)
      (fun k => (hcls k).2.2.1) (fun k => (hcls k).2.2.2.1) (fun k => (hcls k).2.2.2.2) hS hz
  have hp := tendsto_fst' hzl
  have hν := tendsto_fst' (tendsto_snd' hzl)
  have hx := tendsto_snd' (tendsto_snd' hzl)
  simp only at hp hν hx
  have hKne : ∀ k, (Γs (θ k)).Nonempty := fun k => ⟨_, hps (θ k)⟩
  have hp0 : zl.1 ∈ L := mem_of_tendsto_hausdorffDist hKne (fun k => (hcls _).1)
    (fun k => (hcls _).2.1) hLne hLc hLconv hlim (fun k => hps (θ k)) hp
  have hx0 : zl.2.2 ∈ L := mem_of_tendsto_hausdorffDist hKne (fun k => (hcls _).1)
    (fun k => (hcls _).2.1) hLne hLc hLconv hlim (fun k => hxs (θ k)) hx
  have hν0 : ‖zl.2.1‖ = 1 :=
    tendsto_nhds_unique hν.norm (by simp only [hνs]; exact tendsto_const_nhds)
  have hsupp0 := inner_sub_nonpos_of_tendsto hKne (fun k => (hcls _).1) hLne hLc hlim hp hν
    fun k => hsupps (θ k)
  have hge : 0 ≤ ⟪zl.2.1, zl.2.2 - zl.1⟫ := by
    have h1 : Tendsto (fun k => -(1 / ((θ k : ℝ) + 1))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k => 1 / ((θ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hθ.tendsto_atTop
      simpa using h0.neg
    exact le_of_tendsto_of_tendsto h1 (Filter.Tendsto.inner (𝕜 := ℝ) hν (hx.sub hp))
      (Eventually.of_forall fun k => hcap (θ k))
  have hdist : η / 2 ≤ dist zl.2.2 zl.1 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hx.dist hp) fun k => (hfar (θ k)).le
  have hface := face_eq_singleton hn hLc hLconv hLin hLout hlam₁ hlam hLG zl.1 hp0 zl.2.1 hν0
    hsupp0
  have hmem : zl.2.2 ∈ {x ∈ L | ⟪zl.2.1, x - zl.1⟫ = 0} :=
    ⟨hx0, le_antisymm (hsupp0 _ hx0) hge⟩
  rw [hface, mem_singleton_iff] at hmem
  rw [hmem, dist_self] at hdist
  linarith

/-- **Step 5** (`cor3:step5`), second half: `τ(r) → 0` as `r ↓ 0`, uniformly over `𝒦`. -/
theorem exists_forall_norm_sub_le (hn : 2 ≤ n) (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂)
    {η : ℝ} (hη : 0 < η) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ Γ : Set (EuclideanSpace ℝ (Fin n)), IsCompact Γ → Convex ℝ Γ →
      closedBall 0 1 ⊆ Γ → Γ ⊆ closedBall 0 n →
      HasGaussCurvatureBetween Γ lam₁ lam₂ →
      ∀ p ∈ frontier Γ, ∀ q ∈ frontier Γ, dist p q < r₀ →
      ∀ ν μ : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → (∀ x ∈ Γ, ⟪ν, x - p⟫ ≤ 0) →
        ‖μ‖ = 1 → (∀ x ∈ Γ, ⟪μ, x - q⟫ ≤ 0) → ‖ν - μ‖ ≤ η := by
  by_contra hcon
  have hseq : ∀ k : ℕ, ∃ Γ : Set (EuclideanSpace ℝ (Fin n)),
      (IsCompact Γ ∧ Convex ℝ Γ ∧ closedBall 0 1 ⊆ Γ ∧ Γ ⊆ closedBall 0 n ∧
        HasGaussCurvatureBetween Γ lam₁ lam₂) ∧
      ∃ p, p ∈ Γ ∧ ∃ q, q ∈ Γ ∧ dist p q < 1 / ((k : ℝ) + 1) ∧
        ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧ (∀ x ∈ Γ, ⟪ν, x - p⟫ ≤ 0) ∧
        ∃ μ : EuclideanSpace ℝ (Fin n), ‖μ‖ = 1 ∧ (∀ x ∈ Γ, ⟪μ, x - q⟫ ≤ 0) ∧
          η < ‖ν - μ‖ := by
    intro k
    by_contra hk
    refine hcon ⟨1 / ((k : ℝ) + 1), by positivity,
      fun Γ hc hcv hin hout hG p hp q hq hpq ν μ hν hsν hμ hsμ => ?_⟩
    by_contra hlt
    exact hk ⟨Γ, ⟨hc, hcv, hin, hout, hG⟩, p, hc.isClosed.frontier_subset hp, q,
      hc.isClosed.frontier_subset hq, hpq, ν, hν, hsν, μ, hμ, hsμ, not_le.1 hlt⟩
  choose Γs hcls ps hps qs hqs hpq νs hνs hsν μs hμs hsμ hgap using hseq
  set B := closedBall (0 : EuclideanSpace ℝ (Fin n)) ((n : ℝ) + 1)
  have hBc : IsCompact B := isCompact_closedBall _ _
  have hS : IsCompact (B ×ˢ B ×ˢ B ×ˢ B) := hBc.prod (hBc.prod (hBc.prod hBc))
  have hz : ∀ k, (ps k, qs k, νs k, μs k) ∈ B ×ˢ B ×ˢ B ×ˢ B := fun k =>
    ⟨mem_closedBall_succ (mem_closedBall_zero_iff.1 ((hcls k).2.2.2.1 (hps k))),
      mem_closedBall_succ (mem_closedBall_zero_iff.1 ((hcls k).2.2.2.1 (hqs k))),
      mem_closedBall_succ_of_norm_eq_one (hνs k), mem_closedBall_succ_of_norm_eq_one (hμs k)⟩
  obtain ⟨L, θ, zl, hθ, hLne, hLc, hLconv, hLin, hLout, hLG, hlim, hzl⟩ :=
    exists_limit hlam₁ hlam (fun k => (hcls k).1) (fun k => (hcls k).2.1)
      (fun k => (hcls k).2.2.1) (fun k => (hcls k).2.2.2.1) (fun k => (hcls k).2.2.2.2) hS hz
  have hp := tendsto_fst' hzl
  have hq := tendsto_fst' (tendsto_snd' hzl)
  have hν := tendsto_fst' (tendsto_snd' (tendsto_snd' hzl))
  have hμ := tendsto_snd' (tendsto_snd' (tendsto_snd' hzl))
  simp only at hp hq hν hμ
  have hKne : ∀ k, (Γs (θ k)).Nonempty := fun k => ⟨_, hps (θ k)⟩
  have hp0 : zl.1 ∈ L := mem_of_tendsto_hausdorffDist hKne (fun k => (hcls _).1)
    (fun k => (hcls _).2.1) hLne hLc hLconv hlim (fun k => hps (θ k)) hp
  have hpq0 : zl.2.1 = zl.1 := by
    have h1 : Tendsto (fun k => 1 / ((θ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hθ.tendsto_atTop
    have h2 : dist zl.1 zl.2.1 ≤ 0 :=
      le_of_tendsto_of_tendsto (hp.dist hq) h1 (Eventually.of_forall fun k => (hpq (θ k)).le)
    exact (dist_le_zero.1 h2).symm
  have hν0 : ‖zl.2.2.1‖ = 1 :=
    tendsto_nhds_unique hν.norm (by simp only [hνs]; exact tendsto_const_nhds)
  have hμ0 : ‖zl.2.2.2‖ = 1 :=
    tendsto_nhds_unique hμ.norm (by simp only [hμs]; exact tendsto_const_nhds)
  have hsν0 := inner_sub_nonpos_of_tendsto hKne (fun k => (hcls _).1) hLne hLc hlim hp hν
    fun k => hsν (θ k)
  have hsμ0 := inner_sub_nonpos_of_tendsto hKne (fun k => (hcls _).1) hLne hLc hlim hq hμ
    fun k => hsμ (θ k)
  rw [hpq0] at hsμ0
  have hfr : zl.1 ∈ frontier L := by
    rw [hLc.isClosed.frontier_eq]
    refine ⟨hp0, fun hint => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hint
    have hy : zl.1 + (ε / 2) • zl.2.2.1 ∈ L := by
      refine interior_subset (hball ?_)
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hν0, mul_one,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have h := hsν0 _ hy
    rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hν0] at h
    linarith
  have heq : zl.2.2.1 = zl.2.2.2 :=
    (existsUnique_normal hn hLc hLconv hLin hLout hlam₁ hlam hLG zl.1 hfr).unique
      ⟨hν0, hsν0⟩ ⟨hμ0, hsμ0⟩
  have hgap0 : η ≤ ‖zl.2.2.1 - zl.2.2.2‖ :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hν.sub hμ).norm fun k => (hgap (θ k)).le
  rw [heq, sub_self, norm_zero] at hgap0
  linarith

end MongeAmpere

end
