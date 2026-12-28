/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Convex.Blaschke
public import MongeAmpere.Convex.LipschitzMinkowski
public import MongeAmpere.StrictConvexity.LocallyUniformSubsequence
public import MongeAmpere.StrictConvexity.LocalizationTheorem
public import MongeAmpere.Viscosity.Stability

/-!
# Corollary 2(b): the compactness argument

Steps 2-4 (`cor2b:step2`-`cor2b:step4`) of the proof of Corollary 2(b) (`cor2:b`), as a
contradiction from a sequence of normalized configurations.

`MongeAmpere.LargeSectionConfig` records the output of the normalization `cor2b:step1` for one
configuration: a convex domain `Ω ⊆ B_R`, the function `w = u - L ≥ 0` with `w ≤ M`, a point `X`
with `w X = 0` and `B_{d₀}(X) ⊆ Ω`, a point `Y ∈ Ω` at distance at least `η` from `X` with
`w Y ≤ ε`, and the convex function `G = Γ(f) - L` with `0 ≤ G ≤ M`, `G X ≥ δ` and
`G ≤ w + c` at points closer than `t` to `∂Ω` (the instance of Lemma H used in `cor2b:step4`).
The convex envelope itself does not occur in this file.

## Main result

* `MongeAmpere.LargeSectionConfig.false_of_tendsto_zero`: there is no sequence of such
configurations
  with `ε k → 0`, provided `c + M / d₀ * t < δ`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped NNReal

variable {n : ℕ}

/-- The normalized data of `cor2b:step1` for one configuration (see the module docstring):
`w` plays the role of `w_k = u_k - L_k`, `G` of `Γ(g_k) = Γ(f_k) - L_k`, `X` of `X_k`, `Y` of a
point of the section `S_k` far from `X_k`, `ε` of the height `ρ_k`. -/
structure LargeSectionConfig (R M d₀ δ η t c lam₁ lam₂ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (w G : EuclideanSpace ℝ (Fin n) → ℝ) (X Y : EuclideanSpace ℝ (Fin n)) (ε : ℝ) : Prop where
  /-- `Ω` is open. -/
  isOpen : IsOpen Ω
  /-- `Ω` is convex. -/
  convex : Convex ℝ Ω
  /-- `Ω ⊆ B_R`. -/
  subset_ball : Ω ⊆ ball 0 R
  /-- `w` is convex. -/
  convexOn : ConvexOn ℝ Ω w
  /-- `w ≥ 0`. -/
  nonneg : ∀ x ∈ Ω, 0 ≤ w x
  /-- `w ≤ M`. -/
  le : ∀ x ∈ Ω, w x ≤ M
  /-- `det D²w ≥ lam₁`. -/
  detGE : DetHessianGE Ω w lam₁
  /-- `det D²w ≤ lam₂`. -/
  detLE : DetHessianLE Ω w lam₂
  /-- `dist (X, ∂Ω) ≥ d₀`. -/
  ball_subset : ball X d₀ ⊆ Ω
  /-- `w X = 0`. -/
  apply_X : w X = 0
  /-- `Y ∈ Ω`. -/
  mem_Y : Y ∈ Ω
  /-- `Y` lies in the section of height `ε`. -/
  apply_Y_le : w Y ≤ ε
  /-- `Y` is far from `X`. -/
  le_dist : η ≤ dist X Y
  /-- `G` is convex. -/
  convexOn_G : ConvexOn ℝ Ω G
  /-- `G ≥ 0`. -/
  G_nonneg : ∀ x ∈ Ω, 0 ≤ G x
  /-- `G ≤ M`. -/
  G_le : ∀ x ∈ Ω, G x ≤ M
  /-- `G X ≥ δ`. -/
  le_G : δ ≤ G X
  /-- Lemma H: `G ≤ w + c` near `∂Ω`. -/
  G_le_add : ∀ z ∈ Ω, infDist z (frontier Ω) < t → G z ≤ w z + c

namespace LargeSectionConfig

variable {R M d₀ δ η t c lam₁ lam₂ : ℝ}

section Single

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {w G : EuclideanSpace ℝ (Fin n) → ℝ}
  {X Y : EuclideanSpace ℝ (Fin n)} {ε : ℝ}

/-- The base point lies in the domain. -/
theorem mem_X (h : LargeSectionConfig R M d₀ δ η t c lam₁ lam₂ Ω w G X Y ε) (hd₀ : 0 < d₀) :
    X ∈ Ω :=
  h.ball_subset (mem_ball_self hd₀)

/-- The closure of the domain is compact. -/
theorem isCompact_closure (h : LargeSectionConfig R M d₀ δ η t c lam₁ lam₂ Ω w G X Y ε) :
    IsCompact (closure Ω) :=
  (isBounded_ball.subset h.subset_ball).isCompact_closure

/-- The domain is the interior of its closure (`F:body`). -/
theorem interior_closure (h : LargeSectionConfig R M d₀ δ η t c lam₁ lam₂ Ω w G X Y ε)
    (hd₀ : 0 < d₀) : interior (closure Ω) = Ω := by
  have hne : (interior Ω).Nonempty := ⟨X, by rw [h.isOpen.interior_eq]; exact h.mem_X hd₀⟩
  rw [h.convex.interior_closure_eq_interior_of_nonempty_interior hne, h.isOpen.interior_eq]

/-- The closure of the domain has the same frontier as the domain (`F:body`). -/
theorem frontier_closure (h : LargeSectionConfig R M d₀ δ η t c lam₁ lam₂ Ω w G X Y ε)
    (hd₀ : 0 < d₀) : frontier (closure Ω) = frontier Ω := by
  rw [frontier, frontier, closure_closure, h.interior_closure hd₀, h.isOpen.interior_eq]

end Single

variable {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))} {w G : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
  {X Y : ℕ → EuclideanSpace ℝ (Fin n)} {ε : ℕ → ℝ} {K : Set (EuclideanSpace ℝ (Fin n))}

/-- Lemma D(b) for the domains: a compact subset of the interior of the Hausdorff limit of the
`closure (Ω k)` lies in `Ω k` for large `k`. -/
theorem eventually_subset (hd₀ : 0 < d₀)
    (hcfg : ∀ k, LargeSectionConfig R M d₀ δ η t c lam₁ lam₂ (Ω k) (w k) (G k) (X k) (Y k) (ε k))
    (hKne : K.Nonempty) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hH : Tendsto (fun k => hausdorffDist (closure (Ω k)) K) atTop (𝓝 0))
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsCompact F) (hFK : F ⊆ interior K) :
    ∀ᶠ k in atTop, F ⊆ Ω k := by
  have h := eventually_subset_interior_of_tendsto_hausdorffDist
    (fun k => ⟨X k, subset_closure ((hcfg k).mem_X hd₀)⟩) (fun k => (hcfg k).isCompact_closure)
    (fun k => (hcfg k).convex.closure) hKne hK hKc hH hF hFK
  filter_upwards [h] with k hk
  rwa [(hcfg k).interior_closure hd₀] at hk

/-- `cor2b:step2` (limit function), `cor2b:step3` and `cor2b:step4`: the contradiction, once the
closures of the domains converge in the Hausdorff metric, the points `X k`, `Y k` converge and
the functions `w k` converge uniformly on compact subsets of the interior of the limit. -/
theorem false_of_tendstoUniformlyOn [NeZero n] (hd₀ : 0 < d₀) (hη : 0 < η) (ht : 0 < t)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) (hsmall : c + M / d₀ * t < δ)
    (hcfg : ∀ k, LargeSectionConfig R M d₀ δ η t c lam₁ lam₂ (Ω k) (w k) (G k) (X k) (Y k) (ε k))
    (hε : Tendsto ε atTop (𝓝 0)) (hKne : K.Nonempty) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hH : Tendsto (fun k => hausdorffDist (closure (Ω k)) K) atTop (𝓝 0))
    {Xb Yb : EuclideanSpace ℝ (Fin n)} (hX : Tendsto X atTop (𝓝 Xb))
    (hY : Tendsto Y atTop (𝓝 Yb)) {wlim : EuclideanSpace ℝ (Fin n) → ℝ}
    (hunif : ∀ F ⊆ interior K, IsCompact F → TendstoUniformlyOn w wlim atTop F) : False := by
  have hXΩ : ∀ k, X k ∈ Ω k := fun k => (hcfg k).mem_X hd₀
  have hne : ∀ k, (closure (Ω k)).Nonempty := fun k => ⟨X k, subset_closure (hXΩ k)⟩
  have hcpt : ∀ k, IsCompact (closure (Ω k)) := fun k => (hcfg k).isCompact_closure
  have hcvx : ∀ k, Convex ℝ (closure (Ω k)) := fun k => (hcfg k).convex.closure
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hlam
  have hM : 0 ≤ M := ((hcfg 0).G_nonneg _ (hXΩ 0)).trans ((hcfg 0).G_le _ (hXΩ 0))
  obtain ⟨D, hD⟩ : ∃ D, D = interior K := ⟨_, rfl⟩
  rw [← hD] at hunif
  have hDo : IsOpen D := hD ▸ isOpen_interior
  have hDc : Convex ℝ D := hD ▸ hKc.interior
  have hDK : D ⊆ K := hD ▸ interior_subset
  -- `cor2b:step2`: the limit points
  have hballK : ball Xb d₀ ⊆ K :=
    ball_subset_of_tendsto_hausdorffDist hne hcpt hcvx hKne hK hKc hH
      (fun k => (hcfg k).ball_subset.trans subset_closure) hX
  have hXbD : Xb ∈ D := hD ▸ interior_maximal hballK isOpen_ball (mem_ball_self hd₀)
  have hYbK : Yb ∈ K :=
    mem_of_tendsto_hausdorffDist hne hcpt hcvx hKne hK hKc hH
      (fun k => subset_closure (hcfg k).mem_Y) hY
  have hsub : ∀ F ⊆ D, IsCompact F → ∀ᶠ k in atTop, F ⊆ Ω k := fun F hFD hF =>
    eventually_subset hd₀ hcfg hKne hK hKc hH hF (hD ▸ hFD)
  have hpt : ∀ x ∈ D, Tendsto (fun k => w k x) atTop (𝓝 (wlim x)) := fun x hx =>
    (hunif {x} (singleton_subset_iff.2 hx) isCompact_singleton).tendsto_at (mem_singleton x)
  have hmemev : ∀ x ∈ D, ∀ᶠ k in atTop, x ∈ Ω k := fun x hx =>
    (hsub {x} (singleton_subset_iff.2 hx) isCompact_singleton).mono fun k hk => hk rfl
  -- `cor2b:step2`: the limit function
  have hwc : ConvexOn ℝ D wlim := by
    refine ⟨hDc, fun x hx y hy a b ha hb hab => ?_⟩
    have hxy : a • x + b • y ∈ D := hDc hx hy ha hb hab
    refine le_of_tendsto_of_tendsto (hpt _ hxy)
      (((hpt x hx).const_smul a).add ((hpt y hy).const_smul b)) ?_
    filter_upwards [hmemev x hx, hmemev y hy] with k hkx hky
    exact (hcfg k).convexOn.2 hkx hky ha hb hab
  have hw0 : ∀ x ∈ D, 0 ≤ wlim x := fun x hx =>
    ge_of_tendsto (hpt x hx) ((hmemev x hx).mono fun k hk => (hcfg k).nonneg x hk)
  obtain ⟨hGE, hLE⟩ := detHessian_of_tendstoUniformlyOn_of_eventually_subset hDo hlam₁ hlam
    (fun k => (hcfg k).isOpen) hsub (fun k => (hcfg k).convexOn) hwc hunif
    (fun k => (hcfg k).detGE) (fun k => (hcfg k).detLE)
  have hwcont : ContinuousOn wlim D := hwc.continuousOn hDo
  have hmove : ∀ {x : ℕ → EuclideanSpace ℝ (Fin n)} {xb : EuclideanSpace ℝ (Fin n)}, xb ∈ D →
      Tendsto x atTop (𝓝 xb) → Tendsto (fun k => w k (x k)) atTop (𝓝 (wlim xb)) := by
    intro x xb hxb hx
    obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hDo xb hxb
    have hcb : closedBall xb (r / 2) ⊆ D := (closedBall_subset_ball (by linarith)).trans hrD
    refine (hunif _ hcb (isCompact_closedBall _ _)).tendsto_comp ((hwcont xb hxb).mono hcb) ?_
    exact tendsto_nhdsWithin_iff.2 ⟨hx, hx.eventually (closedBall_mem_nhds xb (by linarith))⟩
  have hwX : wlim Xb = 0 := by
    have h := hmove hXbD hX
    have e : (fun k => w k (X k)) = fun _ => (0 : ℝ) := funext fun k => (hcfg k).apply_X
    rw [e] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  -- `cor2b:step3`: the zero set of the limit contains the midpoint of `Xb` and `Yb`
  obtain ⟨P, hPdef⟩ : ∃ P, P = (1 / 2 : ℝ) • Xb + (1 / 2 : ℝ) • Yb := ⟨_, rfl⟩
  have hP : P ∈ D := by
    rw [hPdef, hD]
    exact hKc.combo_interior_closure_mem_interior (hD ▸ hXbD) (subset_closure hYbK)
      (by norm_num) (by norm_num) (by norm_num)
  have hPk : Tendsto (fun k => (1 / 2 : ℝ) • X k + (1 / 2 : ℝ) • Y k) atTop (𝓝 P) :=
    hPdef ▸ (hX.const_smul _).add (hY.const_smul _)
  have hwP : wlim P = 0 := by
    refine le_antisymm ?_ (hw0 P hP)
    have hε2 : Tendsto (fun k => ε k / 2) atTop (𝓝 0) := by simpa using hε.div_const 2
    refine le_of_tendsto_of_tendsto' (hmove hP hPk) hε2 fun k => ?_
    have h1 : w k ((1 / 2 : ℝ) • X k + (1 / 2 : ℝ) • Y k) ≤
        (1 / 2 : ℝ) • w k (X k) + (1 / 2 : ℝ) • w k (Y k) :=
      (hcfg k).convexOn.2 (hXΩ k) (hcfg k).mem_Y (by norm_num) (by norm_num) (by norm_num)
    rw [(hcfg k).apply_X, smul_eq_mul, smul_eq_mul] at h1
    linarith [(hcfg k).apply_Y_le]
  have hηd : η ≤ dist Xb Yb := ge_of_tendsto' (hX.dist hY) fun k => (hcfg k).le_dist
  have hPX : P ≠ Xb := by
    intro h
    rw [hPdef] at h
    have hYX : Yb = Xb := by linear_combination (norm := module) (2 : ℝ) • h
    rw [hYX, dist_self] at hηd
    linarith
  obtain ⟨Z, hZdef⟩ : ∃ Z : Set (EuclideanSpace ℝ (Fin n)), Z = {x ∈ D | wlim x = 0} :=
    ⟨_, rfl⟩
  have hZmem : ∀ x, x ∈ Z ↔ x ∈ D ∧ wlim x = 0 := fun x => by rw [hZdef]; rfl
  have hXZ : Xb ∈ Z := (hZmem _).2 ⟨hXbD, hwX⟩
  have hPZ : P ∈ Z := (hZmem _).2 ⟨hP, hwP⟩
  have hZne : ∀ x, Z ≠ {x} := by
    intro x hx
    rw [hx] at hXZ hPZ
    exact hPX ((mem_singleton_iff.1 hPZ).trans (mem_singleton_iff.1 hXZ).symm)
  -- Theorem 1
  have hext : Z.extremePoints ℝ = ∅ := by
    rw [hZdef] at hZne ⊢
    exact Proofs.extremePoints_zeroSet_eq_empty hDo ⟨Xb, hXbD⟩ hDc hwc hw0 hlam₁ hlam₂ hGE hLE
      hZne
  -- `cor2b:step4`
  have hZc : Convex ℝ Z := by
    intro x hx y hy a b ha hb hab
    rw [hZmem] at hx hy ⊢
    refine ⟨hDc hx.1 hy.1 ha hb hab, le_antisymm ?_ (hw0 _ (hDc hx.1 hy.1 ha hb hab))⟩
    have := hwc.2 hx.1 hy.1 ha hb hab
    rw [hx.2, hy.2] at this
    simpa using this
  have hZK : closure Z ⊆ K :=
    closure_minimal (fun x hx => hDK ((hZmem x).1 hx).1) hK.isClosed
  have hZcpt : IsCompact (closure Z) := hK.of_isClosed_subset isClosed_closure hZK
  obtain ⟨m, θ, p, -, hθ, hsum, hp, hcomb⟩ :=
    exists_pos_convex_combination_extremePoints hZcpt hZc.closure (subset_closure hXZ)
  have hpcl : ∀ i, p i ∈ closure Z := fun i => extremePoints_subset (hp i)
  have hpD : ∀ i, p i ∉ D := by
    intro i hpi
    have himg : wlim '' Z ⊆ {0} := by
      rintro _ ⟨x, hx, rfl⟩
      exact ((hZmem x).1 hx).2
    have h0 : wlim (p i) ∈ closure (wlim '' Z) :=
      (hwcont.continuousAt (hDo.mem_nhds hpi)).continuousWithinAt.mem_closure_image (hpcl i)
    have h1 : wlim (p i) = 0 := by
      have := closure_mono himg h0
      rwa [closure_singleton, mem_singleton_iff] at this
    have h2 : p i ∈ Z.extremePoints ℝ :=
      inter_extremePoints_subset_extremePoints_of_subset subset_closure
        ⟨(hZmem _).2 ⟨hpi, h1⟩, hp i⟩
    rw [hext] at h2
    exact h2
  have hpfr : ∀ i, p i ∈ frontier K := fun i =>
    ⟨subset_closure (hZK (hpcl i)), hD ▸ hpD i⟩
  have hz : ∀ i, ∃ z ∈ Z, dist (p i) z < t := fun i => Metric.mem_closure_iff.1 (hpcl i) t ht
  choose z hzZ hzd using hz
  have hzD : ∀ i, z i ∈ D := fun i => ((hZmem _).1 (hzZ i)).1
  -- the small parameter
  have hMd : 0 ≤ M / d₀ := div_nonneg hM hd₀.le
  obtain ⟨e, hedef⟩ : ∃ e, e = (δ - c - M / d₀ * t) / (2 * (1 + M / d₀)) := ⟨_, rfl⟩
  have he : 0 < e := hedef ▸ div_pos (by linarith) (by linarith)
  have hekey : e + c + M / d₀ * (e + t) < δ := by
    have h1 : e * (2 * (1 + M / d₀)) = δ - c - M / d₀ * t := by
      rw [hedef]
      field_simp
    nlinarith
  have hev1 : ∀ᶠ k in atTop, ∀ i,
      z i ∈ Ω k ∧ infDist (z i) (frontier (Ω k)) < t ∧ w k (z i) < e := by
    rw [Filter.eventually_all]
    intro i
    have hzk := hmemev (z i) (hzD i)
    have hzk' : ∀ᶠ k in atTop, z i ∈ interior (closure (Ω k)) :=
      hzk.mono fun k hk => by rwa [(hcfg k).interior_closure hd₀]
    have hinf := eventually_infDist_frontier_lt_of_tendsto_hausdorffDist hne hcpt hcvx hKne hK
      hKc hH (hD ▸ hzD i) hzk' (sub_pos.2 (hzd i))
    have hwz : ∀ᶠ k in atTop, w k (z i) < e :=
      (hpt (z i) (hzD i)).eventually (gt_mem_nhds (by rw [((hZmem _).1 (hzZ i)).2]; exact he))
    filter_upwards [hzk, hinf, hwz] with k h1 h2 h3
    refine ⟨h1, ?_, h3⟩
    rw [(hcfg k).frontier_closure hd₀] at h2
    have h4 : infDist (z i) (frontier K) ≤ dist (z i) (p i) := infDist_le_dist_of_mem (hpfr i)
    rw [dist_comm] at h4
    linarith
  have hev2 : ∀ᶠ k in atTop, dist (X k) Xb < e := Metric.tendsto_nhds.1 hX e he
  obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
  have hZbΩ : ∑ i, θ i • z i ∈ Ω k :=
    (hcfg k).convex.sum_mem (fun i _ => (hθ i).le) hsum (fun i _ => (hk1 i).1)
  have hG1 : G k (∑ i, θ i • z i) ≤ ∑ i, θ i • G k (z i) :=
    (hcfg k).convexOn_G.map_sum_le (fun i _ => (hθ i).le) hsum (fun i _ => (hk1 i).1)
  have hG2 : ∑ i, θ i • G k (z i) ≤ e + c := by
    have h1 : ∑ i, θ i • G k (z i) ≤ ∑ i, θ i * (e + c) :=
      Finset.sum_le_sum fun i _ => by
        rw [smul_eq_mul]
        refine mul_le_mul_of_nonneg_left ?_ (hθ i).le
        linarith [(hcfg k).G_le_add (z i) (hk1 i).1 (hk1 i).2.1, (hk1 i).2.2]
    rwa [← Finset.sum_mul, hsum, one_mul] at h1
  have hdist : dist Xb (∑ i, θ i • z i) ≤ t := by
    rw [dist_eq_norm, ← hcomb, ← Finset.sum_sub_distrib]
    calc ‖∑ i, (θ i • p i - θ i • z i)‖ ≤ ∑ i, ‖θ i • p i - θ i • z i‖ := norm_sum_le _ _
      _ ≤ ∑ i, θ i * t := Finset.sum_le_sum fun i _ => by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hθ i).le, ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (hzd i).le (hθ i).le
      _ = t := by rw [← Finset.sum_mul, hsum, one_mul]
  have hLip : G k (X k) - G k (∑ i, θ i • z i) ≤ M / d₀ * dist (X k) (∑ i, θ i • z i) :=
    sub_le_div_mul_dist_of_convexOn (hcfg k).convexOn_G hd₀
      (fun y hy z hz => by linarith [(hcfg k).G_le y hy, (hcfg k).G_nonneg z hz])
      (hcfg k).ball_subset hZbΩ
  have hd2 : dist (X k) (∑ i, θ i • z i) ≤ e + t :=
    (dist_triangle _ Xb _).trans (by linarith)
  have hfin := mul_le_mul_of_nonneg_left hd2 hMd
  linarith [(hcfg k).le_G]

/-- `cor2b:step2` (Arzelà–Ascoli): the contradiction, once the closures of the domains converge
in the Hausdorff metric and the points `X k`, `Y k` converge. -/
theorem false_of_tendsto_hausdorffDist [NeZero n] (hd₀ : 0 < d₀) (hη : 0 < η) (ht : 0 < t)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) (hsmall : c + M / d₀ * t < δ)
    (hcfg : ∀ k, LargeSectionConfig R M d₀ δ η t c lam₁ lam₂ (Ω k) (w k) (G k) (X k) (Y k) (ε k))
    (hε : Tendsto ε atTop (𝓝 0)) (hKne : K.Nonempty) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hH : Tendsto (fun k => hausdorffDist (closure (Ω k)) K) atTop (𝓝 0))
    {Xb Yb : EuclideanSpace ℝ (Fin n)} (hX : Tendsto X atTop (𝓝 Xb))
    (hY : Tendsto Y atTop (𝓝 Yb)) : False := by
  have hAA : ∀ F ⊆ interior K, IsCompact F → ∃ Λ : ℝ≥0, ∀ᶠ k in atTop,
      LipschitzOnWith Λ (w k) F ∧ ∀ x ∈ F, |w k x| ≤ M := by
    intro F hFD hF
    obtain ⟨s, hs, hsD⟩ := hF.exists_cthickening_subset_open isOpen_interior hFD
    refine ⟨(M / s).toNNReal, ?_⟩
    filter_upwards [eventually_subset hd₀ hcfg hKne hK hKc hH hF.cthickening hsD] with k hk
    have hFk : F ⊆ Ω k := (self_subset_cthickening F).trans hk
    refine ⟨lipschitzOnWith_of_ball_subset (hcfg k).convexOn hs
      (fun y hy z hz => by linarith [(hcfg k).le y hy, (hcfg k).nonneg z hz])
      (fun x hx => ?_), fun x hx => ?_⟩
    · exact (ball_subset_closedBall.trans (closedBall_subset_cthickening hx s)).trans hk
    · rw [abs_of_nonneg ((hcfg k).nonneg x (hFk hx))]
      exact (hcfg k).le x (hFk hx)
  obtain ⟨φ, hφ, wlim, hunif⟩ := exists_subseq_tendstoUniformlyOn isOpen_interior hAA
  exact false_of_tendstoUniformlyOn hd₀ hη ht hlam₁ hlam hsmall (fun k => hcfg (φ k))
    (hε.comp hφ.tendsto_atTop) hKne hK hKc (hH.comp hφ.tendsto_atTop)
    (hX.comp hφ.tendsto_atTop) (hY.comp hφ.tendsto_atTop) hunif

/-- **Corollary 2(b), compactness argument** (`cor2b:step2`-`cor2b:step4`). There is no sequence
of normalized configurations whose section heights `ε k` tend to zero, as soon as the constants
satisfy `c + M / d₀ * t < δ`. -/
theorem false_of_tendsto_zero [NeZero n] (hd₀ : 0 < d₀) (hη : 0 < η) (ht : 0 < t)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) (hsmall : c + M / d₀ * t < δ)
    (hcfg : ∀ k, LargeSectionConfig R M d₀ δ η t c lam₁ lam₂ (Ω k) (w k) (G k) (X k) (Y k) (ε k))
    (hε : Tendsto ε atTop (𝓝 0)) : False := by
  have hXΩ : ∀ k, X k ∈ Ω k := fun k => (hcfg k).mem_X hd₀
  -- `F:blaschke`
  obtain ⟨K, φ₁, hφ₁, hKne, hK, hKc, -, hH⟩ := blaschke_selection (R := R)
    (fun k => closure (Ω k)) (fun k => ⟨X k, subset_closure (hXΩ k)⟩)
    (fun k => (hcfg k).isCompact_closure) (fun k => (hcfg k).convex.closure)
    (fun k => closure_minimal ((hcfg k).subset_ball.trans ball_subset_closedBall)
      isClosed_closedBall)
  obtain ⟨Xb, -, φ₂, hφ₂, hX⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq
      (x := fun k => X (φ₁ k))
      (fun k => ball_subset_closedBall ((hcfg _).subset_ball (hXΩ _)))
  obtain ⟨Yb, -, φ₃, hφ₃, hY⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).tendsto_subseq
      (x := fun k => Y (φ₁ (φ₂ k)))
      (fun k => ball_subset_closedBall ((hcfg _).subset_ball (hcfg _).mem_Y))
  have hφ : StrictMono fun k => φ₁ (φ₂ (φ₃ k)) := hφ₁.comp (hφ₂.comp hφ₃)
  exact false_of_tendsto_hausdorffDist hd₀ hη ht hlam₁ hlam hsmall
    (fun k => hcfg (φ₁ (φ₂ (φ₃ k)))) (hε.comp hφ.tendsto_atTop) hKne hK hKc
    (hH.comp (hφ₂.comp hφ₃).tendsto_atTop) (hX.comp hφ₃.tendsto_atTop) hY

end LargeSectionConfig

end MongeAmpere

end
