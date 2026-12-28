/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.ClassDLimitData
public import MongeAmpere.Boundary.Localization.SectionVolumeLimit

/-!
# Compactness of Savin's classes `D^σ_μ` and `D⁰_μ`

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §5, p. 17: "The compactness theorem (Theorem 2.7)
implies that if `u_m ∈ D^{σ_m}_μ(a^m_1, …, a^m_{n-1})` is a sequence with `σ_m → 0` and
`a^m_{k+1} → ∞` … then we can extract a convergent subsequence to a function
`u ∈ D⁰_μ(a_1, …, a_l, ∞, …, ∞)`."

## Statement

`exists_limit_classD`: weights converging in `EReal` (`a_j i → a' i`, possibly to `⊤ = ∞`) and
`σ_j → 0`; a subsequence converges (Definition 2.3) to a member of the class with weights `a'`
and `σ = 0`, and sections of the limit are eventually sections of the sequence (pointwise form,
used to pass `b(h) ≤ M` to the limit). `exists_limit_classD_of_bounded`: the same after
extracting a subsequence on which the weights converge (`EReal` is compact).

## Proof

`BoundaryViscosity.exists_subseq_tendsto_of_detHessian_bounds` with `R = μ⁻¹`, `ϱ = μ`, `M = 1`
gives the limit `(Ω', u')`, equation, and boundary data `φ₀`. Then: (5.1)–(5.2) by pointwise
convergence and Hausdorff convergence of the closed domains; (5.3) by
`ClassD_volume_sect_le_of_forall`, `ClassD_le_volume_sect_of_forall` and continuity in `h`;
`G' = Ω̄' ∩ {x_n = 0, Flat a', μ ∑ a_i² x_i² ≤ 1}`; the data are replaced by
`ClassD_closureData Ω' φ₀` (graph `= closure Φ₀`, same Definition 2.5 boundary values), whose bounds
come from `ClassD_limit_cases`, `ClassD_exists_approx` and `ClassD_exists_frontier_approx`.

## Deviations

* `G'` is chosen as the whole flat outer ellipsoid inside `Ω̄'` (Savin does not specify `G` in
  the limit); the inner ellipsoid lies in it by `ClassD_exists_approx`.
* The limit data are the lower semicontinuous regularization of the limit data graph (same
  boundary values in the sense of Definition 2.5).
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ}

theorem ClassD_xn_pos_of {Ω : Set (Ep m)} (hΩo : IsOpen Ω) (hΩ : ∀ x ∈ Ω, 0 ≤ xn x) {x : Ep m}
    (hx : x ∈ Ω) : 0 < xn x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩo x hx
  have hmem : x - (ε / 2) • en m ∈ Ω := hball (by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_en, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith)
  have := hΩ _ hmem
  rw [xn_sub, xn_smul, xn_en] at this
  linarith

theorem ClassD_isClosed_flat (a : Fin m → EReal) : IsClosed {x : Ep m | Flat a x} := by
  have : {x : Ep m | Flat a x} = ⋂ i, {x | a i = ⊤ → x (Fin.castSucc i) = 0} := by
    ext x; simp [Flat]
  rw [this]
  refine isClosed_iInter fun i => ?_
  by_cases hi : a i = ⊤
  · simp only [hi, forall_const]
    exact isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)).continuous continuous_const
  · simp only [hi, IsEmpty.forall_iff, ofPred_true]
    exact isClosed_univ

/-- **Savin p. 17** (compactness of the classes): limits of `D^{σ_j}_μ(a_j)` with `σ_j → 0`,
`a_j → a'` lie in `D⁰_μ(a')`. -/
theorem exists_limit_classD {μ lam Lam : ℝ} {σ : ℕ → ℝ} {a : ℕ → Fin m → EReal}
    {a' : Fin m → EReal} {Ω : ℕ → Set (Ep m)} {u : ℕ → Ep m → ℝ} {φ : ℕ → Ep m → EReal}
    {G : ℕ → Set (Ep m)} (hlam : 0 < lam) (hle : lam ≤ Lam)
    (hD : ∀ j, IsClassD μ (σ j) lam Lam (a j) (Ω j) (u j) (φ j) (G j))
    (hσ : Tendsto σ atTop (𝓝 0)) (ha : ∀ i, Tendsto (fun j => a j i) atTop (𝓝 (a' i))) :
    ∃ (ψ : ℕ → ℕ) (Ω' : Set (Ep m)) (u' : Ep m → ℝ) (φ' : Ep m → EReal) (G' : Set (Ep m)),
      StrictMono ψ ∧ IsClassD μ 0 lam Lam a' Ω' u' φ' G' ∧
      GraphTendsto (fun j => Ω (ψ j)) (fun j => u (ψ j)) Ω' u' ∧
      ∀ x ∈ Ω', ∀ h, u' x < h → ∀ᶠ j in atTop, x ∈ Ω (ψ j) ∧ u (ψ j) x < h := by
  have hμ : 0 < μ := (hD 0).μ_pos
  choose z hz using fun j => (hD j).ball_sub
  have hφM : ∀ k, ∀ x ∈ frontier (Ω k), ((-1 : ℝ) : EReal) ≤ φ k x ∧ φ k x ≤ ((1 : ℝ) : EReal) := by
    intro k x hx
    by_cases hxG : x ∈ G k
    · have h1 := (hD k).data_lower x hxG
      have h2 := (hD k).data_upper x hxG
      have h0 : (-1 : ℝ) ≤ μ * finSq (a k) x := by
        have := mul_nonneg hμ.le (finSq_nonneg (a k) x); linarith
      exact ⟨le_trans (by exact_mod_cast h0) h1, h2.trans (by exact_mod_cast min_le_left _ _)⟩
    · rw [(hD k).data_off x hx hxG]
      exact ⟨by exact_mod_cast (by norm_num : (-1 : ℝ) ≤ 1), le_of_eq (by norm_num)⟩
  obtain ⟨ψ, Ω', u', φ₀, z₀, hψ, hΩ'o, hΩ'c, hball, hΩ'R, hu', hG, hDT, hGE, hLE, hBD, -⟩ :=
    exists_subseq_tendsto_of_detHessian_bounds (R := μ⁻¹) (M := 1) (fun k => (hD k).isOpen)
        (fun k => (hD k).convex)
      (fun k => (hD k).sub_ball) hμ hz (fun k => (hD k).convexOn) hlam hle
      (fun k => (hD k).detGE) (fun k => (hD k).detLE) (fun k => (hD k).bdry) hφM
  -- the subsequence
  have hD' : ∀ j, IsClassD μ (σ (ψ j)) lam Lam (a (ψ j)) (Ω (ψ j)) (u (ψ j)) (φ (ψ j))
      (G (ψ j)) := fun j => hD (ψ j)
  have hσ' : Tendsto (fun j => σ (ψ j)) atTop (𝓝 0) := hσ.comp hψ.tendsto_atTop
  have ha' : ∀ i, Tendsto (fun j => a (ψ j) i) atTop (𝓝 (a' i)) := fun i =>
    (ha i).comp hψ.tendsto_atTop
  have ha_ge : ∀ i, (μ : EReal) ≤ a' i := fun i =>
    ge_of_tendsto (ha i) (Eventually.of_forall fun j => (hD j).a_ge i)
  have hΩo : ∀ k, IsOpen (Ω (ψ k)) := fun k => (hD' k).isOpen
  have hΩc : ∀ k, Convex ℝ (Ω (ψ k)) := fun k => (hD' k).convex
  have hΩne : ∀ k, (Ω (ψ k)).Nonempty := fun k => (hD' k).nonempty
  have hΩb : ∀ k, Bornology.IsBounded (Ω (ψ k)) := fun k => (hD' k).isBounded
  have hu : ∀ k, ConvexOn ℝ (Ω (ψ k)) (u (ψ k)) := fun k => (hD' k).convexOn
  have hM : ∀ k, ∀ x ∈ Ω (ψ k), |u (ψ k) x| ≤ 1 := fun k x hx =>
    abs_le.2 ⟨by linarith [(hD' k).nonneg x hx], (hD' k).le_one x hx⟩
  have hΩ'ne : Ω'.Nonempty := ⟨z₀, hball (mem_ball_self hμ)⟩
  have hΩ'b : Bornology.IsBounded Ω' := isBounded_closedBall.subset hΩ'R
  have hmemev : ∀ x ∈ Ω', ∀ᶠ k in atTop, x ∈ Ω (ψ k) := fun x hx =>
    eventually_mem_of_graphTendsto hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b hG hx
  have hconv : ∀ x ∈ Ω', Tendsto (fun k => u (ψ k) x) atTop (𝓝 (u' x)) := fun x hx =>
    tendsto_apply_of_graphTendsto hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b hu hu' hM hG hx
  have hnn : ∀ x ∈ Ω', 0 ≤ u' x := fun x hx =>
    ge_of_tendsto (hconv x hx) ((hmemev x hx).mono fun k hk => (hD' k).nonneg x hk)
  have hxn : ∀ x ∈ Ω', 0 ≤ xn x := fun x hx =>
    (hmemev x hx).exists.elim fun k hk => (hD' k).xn_nonneg x hk
  have hxpos : ∀ {x}, x ∈ Ω' → 0 < xn x := fun hx => ClassD_xn_pos_of hΩ'o hxn hx
  have hcl := tendsto_hausdorffEDist_closure_of_graphTendsto hG
  -- the set `G'`
  set G' : Set (Ep m) := {x | x ∈ closure Ω' ∧ xn x = 0 ∧ Flat a' x ∧ μ * finSq a' x ≤ 1}
    with hG'def
  have hG'fr : G' ⊆ frontier Ω' := fun x hx => by
    rw [hΩ'o.frontier_eq]
    exact ⟨hx.1, fun h => (hxpos h).ne' hx.2.1⟩
  have hμ1 : μ ≤ μ⁻¹ := (hD 0).μ_le_one.trans ((one_le_inv₀ hμ).2 (hD 0).μ_le_one)
  -- the data
  set Dc := closure (dataGraph Ω' φ₀) with hDcdef
  set φ' := ClassD_closureData Ω' φ₀ with hφ'def
  have hmemDc : ∀ z t, (z, t) ∈ Dc ↔ z ∈ frontier Ω' ∧ φ' z ≤ t := fun z t => by
    rw [hDcdef, ← ClassD_dataGraph_closureData]; rfl
  have hDT' : Tendsto (fun k => hausdorffEDist (dataGraph (Ω (ψ k)) (φ (ψ k))) Dc) atTop
      (𝓝 0) := by
    simp only [hDcdef, hausdorffEDist_closure_right]; exact hDT
  have hlow : ∀ z ∈ frontier Ω', ∀ t : ℝ, (z, t) ∈ Dc → (z ∈ G' ∧ μ * finSq a' z ≤ t) ∨ 1 ≤ t := by
    intro z hz t hzt
    obtain ⟨p, hp, hplim⟩ := exists_tendsto_of_tendsto_hausdorffEDist hDT' hzt
    rcases ClassD_limit_cases hμ hD' hσ' ha' ha_ge (z := fun j => (p j).1)
        (t := fun j => (p j).2) ((continuous_fst.tendsto _).comp hplim)
        ((continuous_snd.tendsto _).comp hplim) (hp.mono fun j hj => hj) with
      ⟨h1, h2, h3, h4⟩ | h
    · exact Or.inl ⟨⟨frontier_subset_closure hz, h1, h2, h3⟩, h4⟩
    · exact Or.inr h
  have hge : ∀ z ∈ frontier Ω', ∀ c : ℝ, (∀ t : ℝ, (z, t) ∈ Dc → c ≤ t) → (c : EReal) ≤ φ' z := by
    intro z hz c hc
    by_contra hlt
    push Not at hlt
    obtain ⟨t, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    exact absurd (EReal.coe_lt_coe_iff.1 h2) (not_lt.2 (hc t ((hmemDc z t).2 ⟨hz, h1.le⟩)))
  have hle1 : ∀ z ∈ frontier Ω', φ' z ≤ ((1 : ℝ) : EReal) := by
    intro z hz
    obtain ⟨w, hw, hwlim⟩ := ClassD_exists_frontier_approx hΩo hΩc hΩne hΩb
      (fun k => ⟨0, (hD' k).zero_mem⟩) hΩ'o hΩ'c hΩ'ne hΩ'b hG hz
    have hmem : (z, (1 : ℝ)) ∈ Dc :=
      mem_of_frequently_of_tendsto_hausdorffEDist isClosed_closure hDT'
        (hwlim.prodMk_nhds tendsto_const_nhds)
        (Frequently.of_forall fun j => ⟨hw j, (hφM _ _ (hw j)).2⟩)
    exact ((hmemDc z 1).1 hmem).2
  have hleq : ∀ z ∈ G', μ⁻¹ * finSq a' z ≤ 1 →
      φ' z ≤ ((μ⁻¹ * finSq a' z : ℝ) : EReal) := by
    intro z hzG hq
    obtain ⟨g, hgG, hglim, hgF⟩ := ClassD_exists_approx hμ hD' hσ' ha' ha_ge hzG.2.2.1 hq
    have htan : tanPart z = z := by simp [tanPart, hzG.2.1]
    rw [htan] at hglim
    have hmem : (z, μ⁻¹ * finSq a' z) ∈ Dc :=
      mem_of_frequently_of_tendsto_hausdorffEDist isClosed_closure hDT'
        (hglim.prodMk_nhds (hgF.const_mul μ⁻¹))
        (hgG.frequently.mono fun j hj => ⟨(hD' j).G_sub hj,
          ((hD' j).data_upper _ hj).trans (by exact_mod_cast min_le_right _ _)⟩)
    exact ((hmemDc _ _).1 hmem).2
  refine ⟨ψ, Ω', u', φ', G', hψ, ?_, hG, ?_⟩
  · exact
    { μ_pos := hμ
      isOpen := hΩ'o
      convex := hΩ'c
      convexOn := hu'
      detGE := hGE
      detLE := hLE
      nonneg := hnn
      le_one := fun x hx =>
        le_of_tendsto (hconv x hx) ((hmemev x hx).mono fun k hk => (hD' k).le_one x hk)
      zero_mem := by
        rw [hΩ'o.frontier_eq]
        refine ⟨mem_of_frequently_mem_of_tendsto_hausdorffEDist isClosed_closure hcl
          (Frequently.of_forall fun k => frontier_subset_closure (hD' k).zero_mem), fun h => ?_⟩
        have := hxpos h
        rw [xn_zero] at this
        exact lt_irrefl _ this
      ball_sub := ⟨z₀, hball⟩
      sub_ball := fun x hx => by
        have := interior_maximal hΩ'R hΩ'o hx
        rwa [interior_closedBall _ (inv_ne_zero hμ.ne')] at this
      xn_nonneg := hxn
      vol_lower := by
        intro h hh0 hh1
        have key : ∀ h₁ ∈ Ioo 0 h,
            ENNReal.ofReal (μ * h₁ ^ (((m + 1 : ℕ) : ℝ) / 2)) ≤ volume (sect Ω' u' h) :=
          fun h₁ hh₁ => ClassD_le_volume_sect_of_forall hΩ'o hΩ'c hΩ'R hu' hnn hG hh₁.2
            fun j => (hD' j).vol_lower h₁ hh₁.1 (hh₁.2.le.trans hh1)
        have hcont : Tendsto (fun h₁ : ℝ => ENNReal.ofReal (μ * h₁ ^ (((m + 1 : ℕ) : ℝ) / 2)))
            (𝓝[<] h) (𝓝 (ENNReal.ofReal (μ * h ^ (((m + 1 : ℕ) : ℝ) / 2)))) :=
          ((ENNReal.continuous_ofReal.tendsto _).comp
            (((Real.continuousAt_rpow_const h _ (Or.inl hh0.ne')).tendsto.const_mul μ))).mono_left
            nhdsWithin_le_nhds
        exact le_of_tendsto hcont (Filter.mem_of_superset (Ioo_mem_nhdsLT hh0) key)
      vol_upper := fun h hh0 hh1 =>
        ClassD_volume_sect_le_of_forall hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b hu hu' hM hG
          fun j => (hD' j).vol_upper h hh0 hh1
      a_ge := ha_ge
      G_closed := by
        have : G' = closure Ω' ∩ ({x | xn x = 0} ∩ ({x | Flat a' x} ∩
            {x | μ * finSq a' x ≤ 1})) := rfl
        rw [this]
        exact isClosed_closure.inter ((isClosed_eq continuous_xn continuous_const).inter
          ((ClassD_isClosed_flat a').inter
            (isClosed_le (continuous_const.mul (continuous_finSq a')) continuous_const)))
      G_sub := hG'fr
      G_xn := fun x hx => hx.2.1.le
      G_outer := fun x hx => ⟨hx.2.2.1, hx.2.2.2⟩
      G_inner := by
        intro x hfl hq
        obtain ⟨g, hgG, hglim, -⟩ := ClassD_exists_approx hμ hD' hσ' ha' ha_ge hfl hq
        have hcl' : tanPart x ∈ closure Ω' :=
          mem_of_frequently_of_tendsto_hausdorffEDist isClosed_closure hcl hglim
            (hgG.frequently.mono fun j hj => frontier_subset_closure ((hD' j).G_sub hj))
        have hF : finSq a' (tanPart x) = finSq a' x :=
          ClassD_finSq_congr _ fun i => tanPart_castSucc x i
        refine ⟨tanPart x, ⟨hcl', xn_tanPart x, fun i hi => by rw [tanPart_castSucc]; exact hfl i hi,
          ?_⟩, fun i => tanPart_castSucc x i⟩
        rw [hF]
        exact (mul_le_mul_of_nonneg_right hμ1 (finSq_nonneg _ _)).trans hq
      bdry := ClassD_hasBdryData_closureData hBD
      data_off := by
        intro z hz hzG
        refine le_antisymm (hle1 z hz) ?_
        have := hge z hz 1 fun t ht => (hlow z hz t ht).elim (fun h => absurd h.1 hzG) id
        exact_mod_cast this
      data_lower := fun z hzG => hge z (hG'fr hzG) _ fun t ht =>
        (hlow z (hG'fr hzG) t ht).elim (fun h => h.2) fun h => hzG.2.2.2.trans h
      data_upper := by
        intro z hzG
        by_cases hq : μ⁻¹ * finSq a' z ≤ 1
        · rw [min_eq_right hq]; exact hleq z hzG hq
        · rw [min_eq_left (not_le.1 hq).le]; exact hle1 z (hG'fr hzG) }
  · intro x hx h hlt
    exact (hmemev x hx).and ((hconv x hx).eventually (Iio_mem_nhds hlt))

/-- **Savin p. 17**, with extraction of the weights: any sequence in `D^{σ_j}_μ(a_j)` with
`σ_j → 0` has a subsequence converging to a member of `D⁰_μ(a')`, where `a_{ψ j} → a'` in
`EReal` (`a' i = ⊤` is Savin's `∞`). -/
theorem exists_limit_classD_of_bounded {μ lam Lam : ℝ} {σ : ℕ → ℝ} {a : ℕ → Fin m → EReal}
    {Ω : ℕ → Set (Ep m)} {u : ℕ → Ep m → ℝ} {φ : ℕ → Ep m → EReal}
    {G : ℕ → Set (Ep m)} (hlam : 0 < lam) (hle : lam ≤ Lam)
    (hD : ∀ j, IsClassD μ (σ j) lam Lam (a j) (Ω j) (u j) (φ j) (G j))
    (hσ : Tendsto σ atTop (𝓝 0)) :
    ∃ (ψ : ℕ → ℕ) (a' : Fin m → EReal) (Ω' : Set (Ep m)) (u' : Ep m → ℝ) (φ' : Ep m → EReal)
      (G' : Set (Ep m)), StrictMono ψ ∧ (∀ i, Tendsto (fun j => a (ψ j) i) atTop (𝓝 (a' i))) ∧
      IsClassD μ 0 lam Lam a' Ω' u' φ' G' ∧
      GraphTendsto (fun j => Ω (ψ j)) (fun j => u (ψ j)) Ω' u' ∧
      ∀ x ∈ Ω', ∀ h, u' x < h → ∀ᶠ j in atTop, x ∈ Ω (ψ j) ∧ u (ψ j) x < h := by
  obtain ⟨a', χ, hχ, hlim⟩ := CompactSpace.tendsto_subseq a
  have ha : ∀ i, Tendsto (fun j => a (χ j) i) atTop (𝓝 (a' i)) := fun i =>
    ((continuous_apply i).tendsto _).comp hlim
  obtain ⟨ψ, Ω', u', φ', G', hψ, hcl, hG, hev⟩ := exists_limit_classD hlam hle
    (fun j => hD (χ j)) (hσ.comp hχ.tendsto_atTop) ha
  exact ⟨χ ∘ ψ, a', Ω', u', φ', G', hχ.comp hψ, fun i => (ha i).comp hψ.tendsto_atTop, hcl, hG,
    hev⟩

end MongeAmpere.LocalizationClass

end
