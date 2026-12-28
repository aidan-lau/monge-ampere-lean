/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Compactness.DiscontinuousDataBounds

/-!
# Boundary values of limits with discontinuous boundary data

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §2, the boundary-value part of Proposition 2.6 /
Theorem 2.7: if `u_k = φ_k` on `∂Ω_k` in the sense of Definition 2.5 (`HasBdryData`), `φ_k ≤ M`,
`u_k → u` and `φ_k → φ` (Def. 2.3), then `u = φ` on `∂Ω` (Def. 2.5).

## Route (deviation from Savin's proof of Prop. 2.6)

Savin restricts `u_k` to `{dist(·, ∂Ω_k) > ε_k}`, where it is continuous up to the boundary, and
applies Proposition 2.4. We instead rerun the proof of Proposition 2.4
(`hasBdryData_of_graphTendsto`, file `Boundary/Compactness/LimitBoundaryValues.lean`) directly for
discontinuous data. The two places where continuity of `u_k` on `Ω̄_k` was used are replaced as
follows.

* Non-vertical hyperplanes: `Φ_k ⊆ {s ≥ l - Cδ_k}` (Hausdorff closeness to `Φ`), hence by
  Definition 2.5 the boundary part of `Ū_k` lies in that closed half-space
  (`closedConvexHull_subset_affine`), and the barrier `affine_sub_le_of_bdry` (file `Bounds`,
  which needs no continuity up to the boundary) gives `u_k ≥ l - Cδ_k - C d^{β_n}` in `Ω_k`.
* Vertical hyperplanes: the minimum point `y ∈ ∂Ω_k` of `⟪q, ·⟫` carries the data point
  `(y, M) ∈ Φ_k` (here `φ_k ≤ M` is used).
-/

public section

open Set Filter Topology Metric InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace MongeAmpere.BoundaryViscosity

variable {n : ℕ}

/-- The limit data graph is nonempty when the `Φ_k` are (for instance `φ_k ≤ M` on the nonempty
frontier of a nonempty bounded `Ω_k`). -/
theorem dataGraph_nonempty_of_dataTendsto [NeZero n] {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EReal} {Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {φ' : EuclideanSpace ℝ (Fin n) → EReal} {M : ℝ} (hΩne : ∀ k, (Ω k).Nonempty)
    (hΩb : ∀ k, Bornology.IsBounded (Ω k)) (hφM : ∀ k, ∀ z ∈ frontier (Ω k), φ k z ≤ M)
    (hφ : DataTendsto Ω φ Ω' φ') : (dataGraph Ω' φ').Nonempty := by
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hφ).2 1 one_pos).exists
  obtain ⟨x, hx⟩ := hΩne k
  obtain ⟨z, hz⟩ := MongeAmpere.frontier_nonempty_of_ne_univ
    (MongeAmpere.ne_univ_of_isBounded (hΩb k)) hx
  exact nonempty_of_hausdorffEDist_ne_top (s := dataGraph (Ω k) (φ k))
    ⟨(z, M), hz, hφM k z hz⟩ (hk.trans ENNReal.one_lt_top).ne

/-- `closedConvexHull Φ ⊆ Ū` when `Φ_k ⊆ Ū_k`. -/
theorem closedConvexHull_subset_of_graphTendsto_of_subset
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EReal} {Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ} {φ' : EuclideanSpace ℝ (Fin n) → EReal}
    (hsub : ∀ k, dataGraph (Ω k) (φ k) ⊆ closure (upperGraph (Ω k) (u k)))
    (hu' : ConvexOn ℝ Ω' u') (h : GraphTendsto Ω u Ω' u') (hφ : DataTendsto Ω φ Ω' φ') :
    closedConvexHull ℝ (dataGraph Ω' φ') ⊆ closure (upperGraph Ω' u') := by
  refine closedConvexHull_min (fun p hp => ?_) (convex_upperGraph hu').closure isClosed_closure
  obtain ⟨q, hqmem, hq⟩ := exists_tendsto_of_tendsto_hausdorffEDist hφ hp
  exact mem_of_frequently_of_tendsto_hausdorffEDist isClosed_closure h hq
    (hqmem.mono fun k hk => hsub k hk).frequently

/-- **Theorem 2.7, non-vertical hyperplanes** (Def. 2.5 data). If the affine function
`l x = ⟪q, x⟫ + a` lies below the limit data graph `Φ`, then it lies below `Ū` over `∂Ω`. Only
convexity of `u_k` and `det D²u_k ≤ Λ` are used. -/
theorem le_of_graphTendsto_of_affine_le_of_hasBdryData [NeZero n]
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EReal} {Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ} {φ' : EuclideanSpace ℝ (Fin n) → EReal} {R Lam : ℝ}
    (hΩo : ∀ k, IsOpen (Ω k)) (hΩc : ∀ k, Convex ℝ (Ω k)) (hΩne : ∀ k, (Ω k).Nonempty)
    (hΩR : ∀ k, Ω k ⊆ ball 0 R) (hΩ'o : IsOpen Ω') (hΩ'c : Convex ℝ Ω') (hΩ'ne : Ω'.Nonempty)
    (hΩ'b : Bornology.IsBounded Ω') (hu : ∀ k, ConvexOn ℝ (Ω k) (u k))
    (hLam : 0 < Lam) (hLE : ∀ k, MongeAmpere.DetHessianLE (Ω k) (u k) Lam)
    (hφk : ∀ k, HasBdryData (Ω k) (u k) (φ k))
    (h : GraphTendsto Ω u Ω' u') (hφ : DataTendsto Ω φ Ω' φ')
    {q : EuclideanSpace ℝ (Fin n)} {a : ℝ} (hΦ : ∀ p ∈ dataGraph Ω' φ', ⟪q, p.1⟫ + a ≤ p.2)
    {z : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hzt : (z, t) ∈ closure (upperGraph Ω' u'))
    (hz : z ∈ frontier Ω') : ⟪q, z⟫ + a ≤ t := by
  have hΩb : ∀ k, Bornology.IsBounded (Ω k) := fun k => isBounded_ball.subset (hΩR k)
  have hR : 0 < R := by
    obtain ⟨x, hx⟩ := hΩne 0
    exact (norm_nonneg x).trans_lt (by simpa using hΩR 0 hx)
  set δ : ℕ → ℝ := fun k => (hausdorffEDist (dataGraph (Ω k) (φ k)) (dataGraph Ω' φ')).toReal
    with hδ
  set C := ‖q‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  -- the data graphs `Φ_k` lie above `l - C δ_k`
  have hfin : ∀ᶠ k in atTop, hausdorffEDist (dataGraph (Ω k) (φ k)) (dataGraph Ω' φ') ≠ ⊤ :=
    ((tendsto_order.1 hφ).2 1 one_pos).mono fun k hk => (hk.trans ENNReal.one_lt_top).ne
  have hdata : ∀ᶠ k in atTop, ∀ p ∈ closure (upperGraph (Ω k) (u k)), p.1 ∈ frontier (Ω k) →
      ⟪q, p.1⟫ + (a - C * δ k) ≤ p.2 := by
    filter_upwards [hfin] with k hk
    have hΦk : ∀ p₀ ∈ dataGraph (Ω k) (φ k), ⟪q, p₀.1⟫ + (a - C * δ k) ≤ p₀.2 := by
      intro p₀ hp₀
      have key : ∀ η, δ k < η → ⟪q, p₀.1⟫ + a - C * η ≤ p₀.2 := by
        intro η hη
        have hlt : hausdorffEDist (dataGraph (Ω k) (φ k)) (dataGraph Ω' φ') <
            ENNReal.ofReal η := (ENNReal.lt_ofReal_iff_toReal_lt hk).2 hη
        obtain ⟨p, hp, hpd⟩ := exists_edist_lt_of_hausdorffEDist_lt hp₀ hlt
        rw [edist_lt_ofReal, Prod.dist_eq] at hpd
        have h1 := hΦ p hp
        have h2 : dist p₀.1 p.1 < η := (le_max_left _ _).trans_lt hpd
        have h3 : dist p₀.2 p.2 < η := (le_max_right _ _).trans_lt hpd
        have h4 : ⟪q, p₀.1 - p.1⟫ ≤ ‖q‖ * ‖p₀.1 - p.1‖ := real_inner_le_norm _ _
        rw [inner_sub_right, ← dist_eq_norm] at h4
        have h5 : ‖q‖ * dist p₀.1 p.1 ≤ ‖q‖ * η :=
          mul_le_mul_of_nonneg_left h2.le (norm_nonneg q)
        rw [Real.dist_eq] at h3
        have h6 := (abs_lt.1 h3).2
        have h7 := (abs_lt.1 h3).1
        simp only [hC]
        nlinarith
      by_contra hlt
      push Not at hlt
      set gap := ⟪q, p₀.1⟫ + (a - C * δ k) - p₀.2 with hgap
      have hgap0 : 0 < gap := by rw [hgap]; linarith
      have h1 := key (δ k + gap / (2 * C)) (by
        have : 0 < gap / (2 * C) := by positivity
        linarith)
      have h2 : C * (δ k + gap / (2 * C)) = C * δ k + gap / 2 := by
        field_simp
      rw [h2] at h1
      linarith
    intro p hp hpz
    exact closedConvexHull_subset_affine hΦk p
      (mem_closedConvexHull_of_hasBdryData (hφk k) hp hpz)
  -- approximating points of `Ū_k`
  obtain ⟨p, hpmem, hp⟩ := exists_tendsto_of_tendsto_hausdorffEDist h hzt
  have hy : Tendsto (fun k => (p k).1) atTop (𝓝 z) := (continuous_fst.tendsto _).comp hp
  have hs : Tendsto (fun k => (p k).2) atTop (𝓝 t) := (continuous_snd.tendsto _).comp hp
  set β := MongeAmpere.betaN n with hβdef
  have hβ : 0 < β := MongeAmpere.betaN_pos n
  set Cst := bdryConst n R Lam with hCst
  have hCst0 : 0 ≤ Cst := bdryConst_nonneg n hR.le Lam
  set η : ℕ → ℝ := fun k => hausdorffDist (closure (Ω k)) (closure Ω') with hη
  have hbound : ∀ᶠ k in atTop, ⟪q, (p k).1⟫ + a - C * δ k -
      Cst * (dist (p k).1 z + η k) ^ β ≤ (p k).2 := by
    filter_upwards [hdata, hpmem] with k hdk hpk
    have hyc := fst_mem_closure_of_mem_closure_upperGraph hpk
    have hd := infDist_frontier_le_dist_add_hausdorffDist (hΩo k) (hΩc k) (hΩne k) (hΩb k)
      hΩ'o hΩ'c hΩ'ne hΩ'b hz hyc
    have hdpow : infDist (p k).1 (frontier (Ω k)) ^ β ≤ (dist (p k).1 z + η k) ^ β :=
      Real.rpow_le_rpow infDist_nonneg hd hβ.le
    have h1 : Cst * infDist (p k).1 (frontier (Ω k)) ^ β ≤ Cst * (dist (p k).1 z + η k) ^ β :=
      mul_le_mul_of_nonneg_left hdpow hCst0
    have h0 : 0 ≤ Cst * infDist (p k).1 (frontier (Ω k)) ^ β :=
      mul_nonneg hCst0 (Real.rpow_nonneg infDist_nonneg _)
    by_cases hyΩ : (p k).1 ∈ Ω k
    · have hus := le_of_mem_closure_upperGraph hpk hyΩ (((hu k).continuousOn (hΩo k)) _ hyΩ)
      have hbar := affine_sub_le_of_bdry hR hLam (hΩo k) (hΩc k) (hΩne k) (hΩR k) (hu k) (hLE k)
        hdk _ hyΩ
      linarith
    · have hfr : (p k).1 ∈ frontier (Ω k) := by
        rw [(hΩo k).frontier_eq]
        exact ⟨hyc, hyΩ⟩
      have := hdk (p k) hpk hfr
      linarith
  -- pass to the limit
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hφ
    simpa [hδ, Function.comp_def] using this
  have hd0 : Tendsto (fun k => dist (p k).1 z + η k) atTop (𝓝 0) := by
    have h1 := tendsto_iff_dist_tendsto_zero.1 hy
    have h2 := tendsto_hausdorffDist_closure_of_graphTendsto h
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3
  have hpow : Tendsto (fun k => (dist (p k).1 z + η k) ^ β) atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto).comp hd0
    rwa [Real.zero_rpow hβ.ne'] at this
  have hinner : Tendsto (fun k => ⟪q, (p k).1⟫) atTop (𝓝 ⟪q, z⟫) :=
    tendsto_const_nhds.inner hy
  have hL : Tendsto (fun k => ⟪q, (p k).1⟫ + a - C * δ k - Cst * (dist (p k).1 z + η k) ^ β)
      atTop (𝓝 (⟪q, z⟫ + a - C * 0 - Cst * 0)) :=
    ((hinner.add tendsto_const_nhds).sub (hδ0.const_mul C)).sub (hpow.const_mul Cst)
  rw [mul_zero, mul_zero, sub_zero, sub_zero] at hL
  exact le_of_tendsto_of_tendsto hL hs hbound

/-! ### Vertical supporting hyperplanes -/

/-- **Theorem 2.7, vertical hyperplanes** (data bounded above by `M`). If the open half-space
`{⟪q, x⟫ > c}` contains the
projection of the limit data graph `Φ`, then `c ≤ ⟪q, z⟫` for every `z ∈ Ω̄`: the minimum of
`⟪q, ·⟫` over `Ω̄_k` is attained on `∂Ω_k`, where the data graph `Φ_k`
lives, and `Φ_k` is close to `Φ` for large `k`. -/
theorem le_inner_of_dataTendsto_of_le [NeZero n] {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {φ : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {Ω' : Set (EuclideanSpace ℝ (Fin n))} {u' : EuclideanSpace ℝ (Fin n) → ℝ}
    {φ' : EuclideanSpace ℝ (Fin n) → EReal} {M : ℝ}
    (hΩo : ∀ k, IsOpen (Ω k)) (hΩne : ∀ k, (Ω k).Nonempty)
    (hΩb : ∀ k, Bornology.IsBounded (Ω k)) (hφM : ∀ k, ∀ z ∈ frontier (Ω k), φ k z ≤ M)
    (h : GraphTendsto Ω u Ω' u') (hφ : DataTendsto Ω φ Ω' φ') {q : EuclideanSpace ℝ (Fin n)}
    {c : ℝ} (hΦ : ∀ p ∈ dataGraph Ω' φ', c < ⟪q, p.1⟫) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ closure Ω') : c ≤ ⟪q, z⟫ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨p₀, hp₀⟩ := dataGraph_nonempty_of_dataTendsto hΩne hΩb hφM hφ
  have hq0 : q ≠ 0 := by
    rintro rfl
    have := hΦ p₀ hp₀
    rw [inner_zero_left] at this hlt
    linarith
  have hqq : 0 < ⟪q, q⟫ := by
    rw [real_inner_self_eq_norm_sq]
    have := norm_pos_iff.2 hq0
    positivity
  set gap := c - ⟪q, z⟫ with hgap
  have hgap0 : 0 < gap := by rw [hgap]; linarith
  set ρ := gap / (2 * (‖q‖ + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hqρ : ‖q‖ * ρ < gap / 2 := by
    rw [hρ, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg q]
  obtain ⟨x, hxmem, hx⟩ := exists_tendsto_of_tendsto_hausdorffEDist
    (tendsto_hausdorffEDist_closure_of_graphTendsto h) hz
  have hxin : Tendsto (fun k => ⟪q, x k⟫) atTop (𝓝 ⟪q, z⟫) := tendsto_const_nhds.inner hx
  have hev := (hxmem.and ((tendsto_order.1 hxin).2 (⟪q, z⟫ + gap / 2) (by linarith))).and
    ((tendsto_order.1 hφ).2 (ENNReal.ofReal ρ) (ENNReal.ofReal_pos.2 hρ0))
  obtain ⟨k, ⟨hxk, hxq⟩, hdk⟩ := hev.exists
  -- the minimum of `⟪q, ·⟫` over `Ω̄_k`
  obtain ⟨y, hyc, hymin⟩ := (hΩb k).isCompact_closure.exists_isMinOn (hΩne k).closure
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) => ⟪q, x⟫).continuousOn
  have hyfr : y ∈ frontier (Ω k) := by
    rw [(hΩo k).frontier_eq]
    refine ⟨hyc, fun hyΩ => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hΩo k) y hyΩ
    set τ := ε / (2 * (‖q‖ + 1)) with hτ
    have hτ0 : 0 < τ := by positivity
    have hmem : y - τ • q ∈ ball y ε := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hτ0.le, hτ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg q]
    have h1 := hymin (subset_closure (hball hmem))
    change ⟪q, y⟫ ≤ ⟪q, y - τ • q⟫ at h1
    rw [inner_sub_right, real_inner_smul_right] at h1
    nlinarith
  obtain ⟨p, hp, hpd⟩ := exists_edist_lt_of_hausdorffEDist_lt
    (show (y, M) ∈ dataGraph (Ω k) (φ k) from ⟨hyfr, hφM k y hyfr⟩) hdk
  rw [edist_lt_ofReal, Prod.dist_eq] at hpd
  have h1 : dist y p.1 < ρ := (le_max_left _ _).trans_lt hpd
  have h2 : ⟪q, p.1 - y⟫ ≤ ‖q‖ * ‖p.1 - y‖ := real_inner_le_norm _ _
  rw [inner_sub_right, ← dist_eq_norm, dist_comm] at h2
  have h3 : ‖q‖ * dist y p.1 ≤ ‖q‖ * ρ := mul_le_mul_of_nonneg_left h1.le (norm_nonneg q)
  have h4 : ⟪q, y⟫ ≤ ⟪q, x k⟫ := hymin hxk
  have h5 := hΦ p hp
  linarith

/-! ### Proposition 2.4 -/

/-- **Savin, Proposition 2.6 / Theorem 2.7, boundary values.** Let `Ω_k ⊆ B_R` be nonempty open
convex sets, `u_k` convex on `Ω_k` with `det D²u_k ≤ Λ` (viscosity) and `u_k = φ_k` on `∂Ω_k` in
the sense of Definition 2.5, with `φ_k ≤ M`. If `u_k → u` (Def. 2.3 a, `u` convex on the nonempty
bounded open convex set `Ω`) and `φ_k → φ` (Def. 2.3 b), then `u = φ` on `∂Ω` (Def. 2.5). -/
theorem hasBdryData_of_graphTendsto_of_hasBdryData [NeZero n]
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EReal} {Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ} {φ' : EuclideanSpace ℝ (Fin n) → EReal} {R Lam M : ℝ}
    (hΩo : ∀ k, IsOpen (Ω k)) (hΩc : ∀ k, Convex ℝ (Ω k)) (hΩne : ∀ k, (Ω k).Nonempty)
    (hΩR : ∀ k, Ω k ⊆ ball 0 R) (hΩ'o : IsOpen Ω') (hΩ'c : Convex ℝ Ω') (hΩ'ne : Ω'.Nonempty)
    (hΩ'b : Bornology.IsBounded Ω') (hu : ∀ k, ConvexOn ℝ (Ω k) (u k))
    (hu' : ConvexOn ℝ Ω' u') (hLam : 0 < Lam)
    (hLE : ∀ k, MongeAmpere.DetHessianLE (Ω k) (u k) Lam)
    (hφk : ∀ k, HasBdryData (Ω k) (u k) (φ k)) (hφM : ∀ k, ∀ z ∈ frontier (Ω k), φ k z ≤ M)
    (h : GraphTendsto Ω u Ω' u') (hφ : DataTendsto Ω φ Ω' φ') : HasBdryData Ω' u' φ' := by
  have hΩb : ∀ k, Bornology.IsBounded (Ω k) := fun k => isBounded_ball.subset (hΩR k)
  have hKU := closedConvexHull_subset_of_graphTendsto_of_subset
    (fun k => dataGraph_subset_of_hasBdryData (hφk k)) hu' h hφ
  ext ⟨z, t⟩
  constructor
  swap
  · rintro ⟨hK, hz⟩
    exact ⟨hKU hK, hz⟩
  rintro ⟨hU, hz⟩
  refine ⟨?_, hz⟩
  have hzfr : z ∈ frontier Ω' := hz.1
  by_contra hnot
  obtain ⟨f, c, hfz, hfK⟩ :=
    geometric_hahn_banach_point_closed convex_closedConvexHull isClosed_closedConvexHull hnot
  set g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
    f.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ) with hgdef
  set b := f (0, 1) with hb
  set q := (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm g with hqdef
  have hq : ∀ x, ⟪q, x⟫ = g x := fun x => toDual_symm_apply
  have hfa : ∀ x s, f (x, s) = ⟪q, x⟫ + s * b := by
    intro x s
    have e : ((x, s) : EuclideanSpace ℝ (Fin n) × ℝ) =
        (x, 0) + s • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, hq, smul_eq_mul, mul_comm]
    rfl
  have hΦK : ∀ p ∈ dataGraph Ω' φ', c < ⟪q, p.1⟫ + p.2 * b := by
    rintro ⟨x, s⟩ hp
    have := hfK (x, s) (subset_closedConvexHull hp)
    rwa [hfa x s] at this
  have hfz' : ⟪q, z⟫ + t * b < c := by rw [← hfa]; exact hfz
  -- `b ≥ 0`: `Φ` contains vertical rays
  obtain ⟨⟨x₀, s₀⟩, hx₀, hs₀⟩ := dataGraph_nonempty_of_dataTendsto hΩne hΩb hφM hφ
  have hb0 : 0 ≤ b := by
    by_contra hneg
    push Not at hneg
    set A := ⟪q, x₀⟫ + s₀ * b - c with hA
    set s := s₀ + (|A| + 1) / (-b) with hs
    have hmem : ((x₀, s) : EuclideanSpace ℝ (Fin n) × ℝ) ∈ dataGraph Ω' φ' := by
      refine ⟨hx₀, hs₀.trans ?_⟩
      have : s₀ ≤ s := by
        have : 0 ≤ (|A| + 1) / (-b) := div_nonneg (by positivity) (by linarith)
        linarith
      exact_mod_cast this
    have h1 := hΦK _ hmem
    have h2 : s * b = s₀ * b - (|A| + 1) := by
      rw [hs, add_mul, div_mul_eq_mul_div, div_neg, mul_div_assoc, div_self hneg.ne, mul_one]
      ring
    simp only at h1
    rw [h2] at h1
    linarith [le_abs_self A]
  rcases hb0.eq_or_lt with hb0 | hbpos
  · -- vertical hyperplane
    have hΦ : ∀ p ∈ dataGraph Ω' φ', c < ⟪q, p.1⟫ := fun p hp => by
      have := hΦK p hp
      rwa [← hb0, mul_zero, add_zero] at this
    have := le_inner_of_dataTendsto_of_le hΩo hΩne hΩb hφM h hφ hΦ (frontier_subset_closure hzfr)
    rw [← hb0, mul_zero, add_zero] at hfz'
    linarith
  · -- non-vertical hyperplane `x_{n+1} = (c - ⟪q, x⟫) / b`
    have hΦ : ∀ p ∈ dataGraph Ω' φ', ⟪-b⁻¹ • q, p.1⟫ + c / b ≤ p.2 := fun p hp => by
      have := hΦK p hp
      rw [real_inner_smul_left]
      have e : -b⁻¹ * ⟪q, p.1⟫ + c / b = (c - ⟪q, p.1⟫) / b := by field_simp; ring
      rw [e, div_le_iff₀ hbpos]
      linarith
    have := le_of_graphTendsto_of_affine_le_of_hasBdryData hΩo hΩc hΩne hΩR hΩ'o hΩ'c hΩ'ne hΩ'b
      hu hLam hLE hφk h hφ hΦ hU hzfr
    rw [real_inner_smul_left] at this
    have e : -b⁻¹ * ⟪q, z⟫ + c / b = (c - ⟪q, z⟫) / b := by field_simp; ring
    rw [e, div_le_iff₀ hbpos] at this
    linarith

end MongeAmpere.BoundaryViscosity

end
