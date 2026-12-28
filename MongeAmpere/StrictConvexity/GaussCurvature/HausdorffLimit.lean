/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.StrictConvexity.GaussCurvature.LocalGraph
public import MongeAmpere.Viscosity.Stability
public import MongeAmpere.Convex.Blaschke
public import MongeAmpere.StrictConvexity.LocallyUniformSubsequence

/-!
# Corollary 3, Step 4: the class `𝒦(n, lam₁, lam₂)` is closed under Hausdorff limits

Step 4 of Corollary 3 (`cor3:step4`), and the compactness extraction used in Step 5 (`cor3:step5`).

## Main results

* `tendsto_height`: the heights `ψ_{e,k}` of `Γ k → L` converge pointwise on the open unit
  ball to the height `ψ_{e,∞}` of `L`.
* `hasGaussCurvatureBetween_of_tendsto`: Step 4, a Hausdorff limit of members of `𝒦` is in
  `𝒦` (via Lemma C, `lem:C`, with `g(ξ) = (1 + |ξ|²)^((n+1)/2)`).
* `exists_limit`: Blaschke selection (`F:blaschke`) in `𝒦`, jointly with a compactly
  supported auxiliary sequence.
* `inner_sub_nonpos_of_tendsto`: limits of supporting half-spaces support the limit body.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped RealInnerProductSpace

variable {n : ℕ}

section Limits

variable {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} {L : Set (EuclideanSpace ℝ (Fin n))}
  {m : ℕ} {e : EuclideanSpace ℝ (Fin n)}
  {J : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}

/-- Pointwise convergence of the heights (`cor3:step4`): if `Γ k → L` in the Hausdorff
metric, then `ψ_{e,k}(y) → ψ_{e,∞}(y)` for `|y| < 1`. -/
theorem tendsto_height (hKc : ∀ k, IsCompact (K k)) (hKconv : ∀ k, Convex ℝ (K k))
    (hKin : ∀ k, closedBall 0 1 ⊆ K k) (hKout : ∀ k, K k ⊆ closedBall 0 n)
    (hLc : IsCompact L) (hLconv : Convex ℝ L) (hLin : closedBall 0 1 ⊆ L)
    (hLout : L ⊆ closedBall 0 n)
    (hlim : Tendsto (fun k => hausdorffDist (K k) L) atTop (𝓝 0)) (he : ‖e‖ = 1)
    (hJ : ∀ y, ⟪J y, e⟫ = 0) {y : EuclideanSpace ℝ (Fin m)} (hy : ‖y‖ < 1) :
    Tendsto (fun k => height (K k) e J y) atTop (𝓝 (height L e J y)) := by
  have hKne : ∀ k, (K k).Nonempty := fun k => ⟨0, hKin k (mem_closedBall_self zero_le_one)⟩
  have hLne : L.Nonempty := ⟨0, hLin (mem_closedBall_self zero_le_one)⟩
  set h := height L e J y with hh
  have hLmem : J y + h • e ∈ L := height_mem hLc.isClosed hLin he hJ hLout hy.le
  have hJy : J y ∈ interior L := by
    refine interior_maximal (ball_subset_closedBall.trans hLin) isOpen_ball ?_
    rw [mem_ball_zero_iff, LinearIsometry.norm_map]
    exact hy
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · exact Eventually.of_forall fun k =>
        ha0.trans_le (height_nonneg (hKin k) he hJ (hKout k) hy.le)
    have hpos : 0 < h := ha0.trans_lt ha
    set t := (a + h) / 2 with ht
    have hat : a < t := by rw [ht]; linarith
    have hth : t < h := by rw [ht]; linarith
    have ht0 : 0 ≤ t := by linarith
    have hz : J y + t • e ∈ interior L := by
      have key := hLconv.combo_interior_self_mem_interior hJy hLmem
        (a := 1 - t / h) (b := t / h) (by rw [sub_pos, div_lt_one hpos]; exact hth)
        (div_nonneg ht0 hpos.le) (by ring)
      have e1 : (1 - t / h) • J y + (t / h) • (J y + h • e) = J y + t • e := by
        rw [smul_add, smul_smul, div_mul_cancel₀ _ hpos.ne', ← add_assoc, ← add_smul]
        simp
      rwa [e1] at key
    have hev := eventually_subset_interior_of_tendsto_hausdorffDist hKne hKc hKconv hLne hLc
      hLconv hlim isCompact_singleton (singleton_subset_iff.2 hz)
    filter_upwards [hev] with k hk
    have hzk : J y + t • e ∈ K k := interior_subset (hk rfl)
    exact hat.trans_le (le_height he hJ (hKout k) hzk)
  · by_contra hcon
    rw [not_eventually] at hcon
    have hb0 : 0 ≤ b := (height_nonneg hLin he hJ hLout hy.le).trans hb.le
    have hfreq : ∃ᶠ k in atTop, J y + b • e ∈ K k := hcon.mono fun k hk =>
      mem_of_le_height (hKc k).isClosed (hKconv k) (hKin k) he hJ (hKout k) hy.le hb0
        (not_lt.1 hk)
    have hmemL := mem_of_frequently_mem_of_tendsto_hausdorffDist
      (fun k => (hKc k).isBounded) hLne hLc.isBounded hLc.isClosed hlim
      (tendsto_const_nhds (x := J y + b • e)) hfreq
    exact absurd (le_height he hJ hLout hmemL) (not_le.2 hb)

/-- The Gauss-curvature weight `g(ξ) = (1 + |ξ|²)^((n+1)/2)` of Definition 1.1 is continuous. -/
theorem continuous_gaussWeight (k : ℕ) {E : Type*} [NormedAddCommGroup E] :
    Continuous fun ξ : E => (1 + ‖ξ‖ ^ 2) ^ (((k : ℝ) + 1) / 2) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ => Or.inr (by positivity)

/-- **Step 4** (`cor3:step4`): if `Γ k ∈ 𝒦(n, lam₁, lam₂)` converge in the Hausdorff metric to
the compact convex set `L ⊆ B̄ₙ`, then `L ∈ 𝒦(n, lam₁, lam₂)`. -/
theorem hasGaussCurvatureBetween_of_tendsto {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁)
    (hlam : lam₁ ≤ lam₂) {K : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {L : Set (EuclideanSpace ℝ (Fin n))} (hKc : ∀ k, IsCompact (K k))
    (hKconv : ∀ k, Convex ℝ (K k)) (hKin : ∀ k, closedBall 0 1 ⊆ K k)
    (hKout : ∀ k, K k ⊆ closedBall 0 n) (hKG : ∀ k, HasGaussCurvatureBetween (K k) lam₁ lam₂)
    (hLne : L.Nonempty) (hLc : IsCompact L) (hLconv : Convex ℝ L) (hLout : L ⊆ closedBall 0 n)
    (hlim : Tendsto (fun k => hausdorffDist (K k) L) atTop (𝓝 0)) :
    closedBall 0 1 ⊆ L ∧ HasGaussCurvatureBetween L lam₁ lam₂ := by
  have hKne : ∀ k, (K k).Nonempty := fun k => ⟨0, hKin k (mem_closedBall_self zero_le_one)⟩
  have hLin : closedBall 0 1 ⊆ L := fun x hx =>
    mem_of_tendsto_hausdorffDist hKne hKc hKconv hLne hLc hLconv hlim
      (x := fun _ => x) (fun k => hKin k hx) tendsto_const_nhds
  refine ⟨hLin, fun e he J hJ => ?_⟩
  set w : ℕ → EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun k y => -height (K k) e J y with hw
  set D : Set (EuclideanSpace ℝ (Fin (n - 1))) := ball 0 1 with hD
  -- equi-Lipschitz bounds on compact subsets of `D` (`F:lip`)
  have hbound : ∀ F ⊆ D, IsCompact F → ∃ Λ : NNReal, ∀ᶠ k in atTop,
      LipschitzOnWith Λ (w k) F ∧ ∀ x ∈ F, |w k x| ≤ n := by
    intro F hFD hFc
    obtain ⟨δ, hδ, hsub⟩ := hFc.exists_cthickening_subset_open isOpen_ball hFD
    refine ⟨((n : ℝ) / δ).toNNReal, Eventually.of_forall fun k => ⟨?_, fun x hx => ?_⟩⟩
    · exact lipschitzOnWith_neg_height (hKc k).isClosed (hKconv k) (hKin k) he hJ (hKout k) hδ
        fun x hx => ball_subset_closedBall.trans
          ((closedBall_subset_cthickening hx δ).trans hsub)
    · have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.1 (hFD hx)).le
      have h1 := height_nonneg (hKin k) he hJ (hKout k) hx1
      have h2 := height_le (hKc k).isClosed (hKin k) he hJ (hKout k) hx1
      rw [hw, abs_neg, abs_of_nonneg h1]
      exact h2
  obtain ⟨φ, hφ, wlim, hwlim⟩ := exists_subseq_tendstoUniformlyOn isOpen_ball hbound
  have hpt : ∀ y ∈ D, Tendsto (fun k => w k y) atTop (𝓝 (-height L e J y)) := fun y hy =>
    (tendsto_height hKc hKconv hKin hKout hLc hLconv hLin hLout hlim he hJ
      (mem_ball_zero_iff.1 hy)).neg
  have hEq : EqOn wlim (fun y => -height L e J y) D := fun y hy =>
    tendsto_nhds_unique
      ((hwlim {y} (singleton_subset_iff.2 hy) isCompact_singleton).tendsto_at rfl)
      ((hpt y hy).comp hφ.tendsto_atTop)
  have huc : ∀ F ⊆ D, IsCompact F →
      TendstoUniformlyOn (fun k => w (φ k)) (fun y => -height L e J y) atTop F :=
    fun F hF hFc => (hwlim F hF hFc).congr_right (hEq.mono hF)
  have key := detHessianWith_of_tendstoUniformlyOn (D := D) isOpen_ball
    (continuous_gaussWeight n) (fun ξ => Real.rpow_pos_of_pos (by positivity) _) hlam₁ hlam
    (v := fun k => w (φ k)) (vlim := fun y => -height L e J y)
    (fun k => convexOn_neg_height (hKc _).isClosed (hKconv _) (hKin _) he hJ (hKout _))
    (convexOn_neg_height hLc.isClosed hLconv hLin he hJ hLout) huc
    (fun k x₀ hx₀ ψ hψ hmax => (hKG (φ k) e he J hJ x₀ hx₀ ψ hψ).1 hmax)
    (fun k x₀ hx₀ ψ hψ hc hmin => (hKG (φ k) e he J hJ x₀ hx₀ ψ hψ).2 hc hmin)
  intro x₀ hx₀ ψ hψ
  exact ⟨fun hmax => key.1 x₀ hx₀ ψ hψ hmax, fun hc hmin => key.2 x₀ hx₀ ψ hψ hc hmin⟩

/-- **Compactness of `𝒦`** (`F:blaschke` and `cor3:step4`): from a sequence in
`𝒦(n, lam₁, lam₂)`, together with an auxiliary sequence in a compact set `S`, extract a
subsequence along which the bodies converge in the Hausdorff metric to some `L ∈ 𝒦` and the
auxiliary sequence converges. -/
theorem exists_limit {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hKc : ∀ k, IsCompact (K k))
    (hKconv : ∀ k, Convex ℝ (K k)) (hKin : ∀ k, closedBall 0 1 ⊆ K k)
    (hKout : ∀ k, K k ⊆ closedBall 0 n) (hKG : ∀ k, HasGaussCurvatureBetween (K k) lam₁ lam₂)
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] {S : Set X} (hS : IsCompact S)
    {z : ℕ → X} (hz : ∀ k, z k ∈ S) :
    ∃ (L : Set (EuclideanSpace ℝ (Fin n))) (θ : ℕ → ℕ) (zlim : X), StrictMono θ ∧
      L.Nonempty ∧ IsCompact L ∧ Convex ℝ L ∧ closedBall 0 1 ⊆ L ∧ L ⊆ closedBall 0 n ∧
      HasGaussCurvatureBetween L lam₁ lam₂ ∧
      Tendsto (fun k => hausdorffDist (K (θ k)) L) atTop (𝓝 0) ∧
      Tendsto (fun k => z (θ k)) atTop (𝓝 zlim) := by
  have hKne : ∀ k, (K k).Nonempty := fun k => ⟨0, hKin k (mem_closedBall_self zero_le_one)⟩
  obtain ⟨L, φ, hφ, hLne, hLc, hLconv, hLout, hlim⟩ := blaschke_selection K hKne hKc hKconv hKout
  obtain ⟨zlim, -, ψ, hψ, hzlim⟩ := hS.tendsto_subseq (x := fun k => z (φ k)) fun k => hz _
  have hlim' : Tendsto (fun k => hausdorffDist (K (φ (ψ k))) L) atTop (𝓝 0) :=
    hlim.comp hψ.tendsto_atTop
  obtain ⟨hLin, hLG⟩ := hasGaussCurvatureBetween_of_tendsto hlam₁ hlam (K := fun k => K (φ (ψ k)))
    (fun k => hKc _) (fun k => hKconv _) (fun k => hKin _) (fun k => hKout _) (fun k => hKG _)
    hLne hLc hLconv hLout hlim'
  exact ⟨L, φ ∘ ψ, zlim, hφ.comp hψ, hLne, hLc, hLconv, hLin, hLout, hLG, hlim', hzlim⟩

/-- Limits of supporting half-spaces (`cor3:step5`): if `Γ k → L` in the Hausdorff metric,
`p k → p`, `ν k → ν`, and `⟪ν k, x - p k⟫ ≤ 0` on `Γ k`, then `⟪ν, y - p⟫ ≤ 0` on `L`. -/
theorem inner_sub_nonpos_of_tendsto {K : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {L : Set (EuclideanSpace ℝ (Fin n))} (hKne : ∀ k, (K k).Nonempty)
    (hKc : ∀ k, IsCompact (K k)) (hLne : L.Nonempty) (hLc : IsCompact L)
    (hlim : Tendsto (fun k => hausdorffDist (K k) L) atTop (𝓝 0))
    {p ν : ℕ → EuclideanSpace ℝ (Fin n)} {p₀ ν₀ : EuclideanSpace ℝ (Fin n)}
    (hp : Tendsto p atTop (𝓝 p₀)) (hν : Tendsto ν atTop (𝓝 ν₀))
    (hsupp : ∀ k, ∀ x ∈ K k, ⟪ν k, x - p k⟫ ≤ 0) : ∀ y ∈ L, ⟪ν₀, y - p₀⟫ ≤ 0 := by
  intro y hy
  have hex : ∀ k, ∃ x ∈ K k, dist x y < hausdorffDist (K k) L + 1 / ((k : ℝ) + 1) :=
    fun k => exists_dist_lt_of_hausdorffDist_lt' hy
      (lt_add_of_pos_right _ (by positivity))
      (hausdorffEDist_ne_top_of_nonempty_of_bounded (hKne k) hLne (hKc k).isBounded
        hLc.isBounded)
  choose x hxK hxd using hex
  have hx : Tendsto x atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun k : ℕ => hausdorffDist (K k) L + 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using hlim.add tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hxd k).le) h0
  have hlim' := Filter.Tendsto.inner (𝕜 := ℝ) hν (hx.sub hp)
  exact le_of_tendsto' hlim' fun k => hsupp k _ (hxK k)

end Limits

end MongeAmpere

end
