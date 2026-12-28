/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.ConeImprovement

/-!
# Boundary data of `u ∈ D⁰_μ` on its sections (Savin p. 19 and p. 22)

Savin (p. 19, p. 22): "there exists a closed set `G_h ⊂ ∂S_h ∩ {z = 0, x_n = 0}` such that … the
boundary values `ϕ_h` of `u` on `∂S_h` satisfy `ϕ_h = h` on `∂S_h \ G_h`,
`μ|y|² ≤ ϕ_h ≤ min{h, μ⁻¹|y|²}` on `G_h`". In the sense of Definition 2.5 we take

* `G_h = G ∩ closure S_h ∩ {μ Σ aᵢ² yᵢ² ≤ h}` (`Gsec`),
* `ψ_h = min(φ, h)` on `G_h` and `ψ_h = h` elsewhere (`psiSec`),

and prove `HasBdryData S_h u ψ_h` (`restrict_hasBdryData`). The inclusion of the boundary graph
in the envelope is the segment-moving argument: a convex combination `P = Σ θᵢ Qᵢ` of data
points of `u` on `∂Ω` with height `< h` is rewritten as a convex combination of the points where
the segments `[P, Qᵢ]` leave `closure S_h`, which are data points of `ψ_h` (`pull`,
`mem_convexHull_sect`).
-/

public section

open Set Filter Topology Metric MeasureTheory

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ} {μ lam Lam : ℝ} {a : Fin m → EReal} {Ω : Set (Ep m)} {u : Ep m → ℝ}
  {φ : Ep m → EReal} {G : Set (Ep m)}

/-- Savin's `G_h`. -/
@[expose] def Gsec (Ω : Set (Ep m)) (u : Ep m → ℝ) (G : Set (Ep m)) (a : Fin m → EReal)
    (μ h : ℝ) : Set (Ep m) :=
  G ∩ closure (sect Ω u h) ∩ {g | μ * finSq a g ≤ h}

open Classical in
/-- Savin's `ϕ_h` (real valued). -/
@[expose] noncomputable def psiSec (Ω : Set (Ep m)) (u : Ep m → ℝ) (φ : Ep m → EReal)
    (G : Set (Ep m)) (a : Fin m → EReal) (μ h : ℝ) (z : Ep m) : ℝ :=
  if z ∈ Gsec Ω u G a μ h then min (φ z).toReal h else h

theorem psiSec_of_not_mem {h : ℝ} {z : Ep m} (hz : z ∉ Gsec Ω u G a μ h) :
    psiSec Ω u φ G a μ h z = h := by
  simp [psiSec, hz]

theorem psiSec_of_mem {h : ℝ} {z : Ep m} (hz : z ∈ Gsec Ω u G a μ h) :
    psiSec Ω u φ G a μ h z = min (φ z).toReal h := by
  simp [psiSec, hz]

theorem psiSec_le (h : ℝ) (z : Ep m) : psiSec Ω u φ G a μ h z ≤ h := by
  by_cases hz : z ∈ Gsec Ω u G a μ h
  · rw [psiSec_of_mem hz]; exact min_le_right _ _
  · rw [psiSec_of_not_mem hz]

/-! ### Closures of upper graphs -/

theorem convex_closure_upperGraph {D : Set (Ep m)} (hu : ConvexOn ℝ D u) :
    Convex ℝ (closure (upperGraph D u)) := by
  have : Convex ℝ (upperGraph D u) := hu.convex_epigraph
  exact this.closure

theorem fst_mem_closure {D : Set (Ep m)} {p : Ep m × ℝ} (hp : p ∈ closure (upperGraph D u)) :
    p.1 ∈ closure D :=
  map_mem_closure continuous_fst hp fun _ hq => hq.1

/-- **L1.** Points of `closure (upperGraph Ω u)` below height `h` are in the closure of the
upper graph over `S_h`. -/
theorem mem_closure_upperGraph_sect {h : ℝ} {p : Ep m × ℝ}
    (hp : p ∈ closure (upperGraph Ω u)) (hph : p.2 < h) :
    p ∈ closure (upperGraph (sect Ω u h) u) := by
  have hopen : IsOpen {q : Ep m × ℝ | q.2 < h} := isOpen_lt continuous_snd continuous_const
  refine closure_mono ?_ (hopen.inter_closure ⟨hph, hp⟩)
  rintro q ⟨hq1, hq2, hq3⟩
  exact ⟨⟨hq2, lt_of_le_of_lt hq3 hq1⟩, hq3⟩

/-- **L2.** Over `closure S_h`, heights `≥ h` are in the closure of the upper graph. -/
theorem mem_closure_upperGraph_sect' {h t : ℝ} {x : Ep m} (hx : x ∈ closure (sect Ω u h))
    (ht : h ≤ t) : (x, t) ∈ closure (upperGraph (sect Ω u h) u) :=
  map_mem_closure (f := fun y : Ep m => (y, t)) (t := upperGraph (sect Ω u h) u)
    (by fun_prop) hx fun y hy => ⟨hy, hy.2.le.trans ht⟩

theorem dataGraph_sub_closure (hu : HasBdryData Ω u φ) :
    dataGraph Ω φ ⊆ closure (upperGraph Ω u) := fun p hp => by
  have h1 : p ∈ envelopeGraph Ω φ := ⟨subset_closedConvexHull hp, hp.1, mem_univ _⟩
  rw [← hu] at h1
  exact h1.1

/-! ### The data on the sections -/

namespace IsClassD

theorem Gsec_sub_frontier (hD : IsClassD μ 0 lam Lam a Ω u φ G) (h : ℝ) :
    Gsec Ω u G a μ h ⊆ frontier (sect Ω u h) := by
  rintro g ⟨⟨hg, hcl⟩, -⟩
  rw [(isOpen_sect hD.isOpen hD.convexOn h).frontier_eq]
  refine ⟨hcl, fun hg' => ?_⟩
  have := hD.G_sub hg
  rw [hD.isOpen.frontier_eq] at this
  exact this.2 hg'.1

theorem isClosed_Gsec (hD : IsClassD μ 0 lam Lam a Ω u φ G) (h : ℝ) :
    IsClosed (Gsec Ω u G a μ h) :=
  (hD.G_closed.inter isClosed_closure).inter
    (isClosed_le (continuous_const.mul (continuous_finSq a)) continuous_const)

theorem phi_ne_top (hD : IsClassD μ 0 lam Lam a Ω u φ G) {z : Ep m} (hz : z ∈ G) : φ z ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (hD.data_upper z hz)

theorem phi_ne_bot (hD : IsClassD μ 0 lam Lam a Ω u φ G) {z : Ep m} (hz : z ∈ G) : φ z ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hD.data_lower z hz)

theorem coe_toReal_phi (hD : IsClassD μ 0 lam Lam a Ω u φ G) {z : Ep m} (hz : z ∈ G) :
    (((φ z).toReal : ℝ) : EReal) = φ z :=
  EReal.coe_toReal (hD.phi_ne_top hz) (hD.phi_ne_bot hz)

/-- Bounds of `ψ_h` on `G_h`. -/
theorem psiSec_bounds (hD : IsClassD μ 0 lam Lam a Ω u φ G) {h : ℝ} {g : Ep m}
    (hg : g ∈ Gsec Ω u G a μ h) :
    μ * finSq a g ≤ psiSec Ω u φ G a μ h g ∧ psiSec Ω u φ G a μ h g ≤ μ⁻¹ * finSq a g := by
  rw [psiSec_of_mem hg]
  have hG := hg.1.1
  have h1 : μ * finSq a g ≤ (φ g).toReal := by
    have := hD.data_lower g hG
    rw [← hD.coe_toReal_phi hG] at this
    exact_mod_cast this
  have h2 : (φ g).toReal ≤ min 1 (μ⁻¹ * finSq a g) := by
    have := hD.data_upper g hG
    rw [← hD.coe_toReal_phi hG] at this
    exact_mod_cast this
  exact ⟨le_min h1 hg.2, (min_le_left _ _).trans (h2.trans (min_le_right _ _))⟩

/-- `y`-vectors with `μ⁻¹ Σ aᵢ² yᵢ² < h ≤ 1` belong to `G_h`. -/
theorem mem_Gsec (hD : IsClassD μ 0 lam Lam a Ω u φ G) {h : ℝ} (hh1 : h ≤ 1) {x : Ep m}
    (hx : IsY a x) (hxh : μ⁻¹ * finSq a x < h) : x ∈ Gsec Ω u G a μ h := by
  have hμ := hD.μ_pos
  have hμ1 := hD.μ_le_one
  obtain ⟨g, hg, hgx⟩ := hD.G_inner x hx.2 (by linarith)
  have hY := hD.isY_of_mem_G hg
  have hgx' : g = x := by
    ext i
    induction i using Fin.lastCases with
    | last => exact hY.1.trans hx.1.symm
    | cast j => exact hgx j
  subst hgx'
  have hfs := finSq_nonneg a g
  have hφ : (φ g).toReal ≤ μ⁻¹ * finSq a g := by
    have := hD.data_upper g hg
    rw [← hD.coe_toReal_phi hg] at this
    exact (EReal.coe_le_coe_iff.1 this).trans (min_le_right _ _)
  have hdat : (g, (φ g).toReal) ∈ dataGraph Ω φ :=
    ⟨hD.G_sub hg, (hD.coe_toReal_phi hg).ge⟩
  have hcl := mem_closure_upperGraph_sect (h := h) (dataGraph_sub_closure hD.bdry hdat)
    (by simp only; linarith)
  refine ⟨⟨hg, fst_mem_closure hcl⟩, ?_⟩
  change μ * finSq a g ≤ h
  have : μ * finSq a g ≤ μ⁻¹ * finSq a g := by
    have : μ ≤ μ⁻¹ := hμ1.trans ((one_le_inv₀ hμ).2 hμ1)
    exact mul_le_mul_of_nonneg_right this hfs
  linarith

/-! ### The segment-moving argument -/

theorem exists_gt_of_eventually {t₀ : ℝ} {p : ℝ → Prop} (hp : ∀ᶠ t in 𝓝 t₀, p t) (h1 : t₀ < 1) :
    ∃ t, t₀ < t ∧ t ≤ 1 ∧ p t := by
  have h2 : ∀ᶠ t in 𝓝[>] t₀, (p t ∧ t < 1) ∧ t ∈ Ioi t₀ :=
    ((hp.and (Iio_mem_nhds h1)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := h2.exists
  exact ⟨t, ht3, ht2.le, ht1⟩

/-- **Pulling a data point.** -/
theorem pull (hD : IsClassD μ 0 lam Lam a Ω u φ G) {h : ℝ} (hh1 : h ≤ 1)
    {P Q : Ep m × ℝ} (hP : P ∈ closure (upperGraph Ω u)) (hPh : P.2 < h)
    (hQ : Q ∈ dataGraph Ω φ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ P + t • (Q - P) ∈
      dataGraph (sect Ω u h) (fun z => (psiSec Ω u φ G a μ h z : EReal)) := by
  set D := sect Ω u h with hDdef
  have hDo : IsOpen D := isOpen_sect hD.isOpen hD.convexOn h
  have hconv := convex_closure_upperGraph (u := u) hD.convexOn
  have hQcl := dataGraph_sub_closure hD.bdry hQ
  set seg : ℝ → Ep m × ℝ := fun t => P + t • (Q - P) with hseg
  have hsegc : Continuous seg := by fun_prop
  have hseg2 : ∀ t, (seg t).2 = P.2 + t * (Q.2 - P.2) := fun t => by
    change (P + t • (Q - P)).2 = _; simp
  have hsegin : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ closure (upperGraph Ω u) :=
    fun t ht => hconv.add_smul_sub_mem hP hQcl ht
  have hlow : ∀ t ∈ Icc (0 : ℝ) 1, (seg t).2 < h → (seg t).1 ∈ closure D := fun t ht hth =>
    fst_mem_closure (mem_closure_upperGraph_sect (hsegin t ht) hth)
  set Λ : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ (seg t).1 ∈ closure D} with hΛ
  have hΛc : IsClosed Λ :=
    isClosed_Icc.inter (isClosed_closure.preimage (continuous_fst.comp hsegc))
  have hΛb : BddAbove Λ := ⟨1, fun t ht => ht.1.2⟩
  have h0 : (0 : ℝ) ∈ Λ :=
    ⟨⟨le_rfl, zero_le_one⟩, hlow 0 ⟨le_rfl, zero_le_one⟩ (by rw [hseg2]; simpa using hPh)⟩
  set t₁ := sSup Λ with ht₁
  have ht₁mem : t₁ ∈ Λ := hΛc.csSup_mem ⟨0, h0⟩ hΛb
  have hnot : ∀ t, t₁ < t → t ≤ 1 → (seg t).1 ∉ closure D := fun t ht ht1 hmem =>
    not_le.2 ht (le_csSup hΛb ⟨⟨(ht₁mem.1.1).trans ht.le, ht1⟩, hmem⟩)
  -- `t₁ > 0`
  have ht₁pos : 0 < t₁ := by
    set d := h - P.2
    have hd : 0 < d := by simp only [d]; linarith
    set t₀ := min 1 (d / (2 * (|Q.2 - P.2| + 1))) with ht₀
    have ht₀pos : 0 < t₀ := lt_min one_pos (by positivity)
    have ht₀1 : t₀ ≤ 1 := min_le_left _ _
    have hlt : (seg t₀).2 < h := by
      rw [hseg2]
      have h1 : t₀ * (Q.2 - P.2) ≤ t₀ * |Q.2 - P.2| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) ht₀pos.le
      have h2 : t₀ * |Q.2 - P.2| ≤ d / 2 := by
        have h3 : t₀ ≤ d / (2 * (|Q.2 - P.2| + 1)) := min_le_right _ _
        have h4 : d / (2 * (|Q.2 - P.2| + 1)) * |Q.2 - P.2| ≤ d / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [abs_nonneg (Q.2 - P.2)]
        exact (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)).trans h4
      simp only [d] at h2
      linarith
    have := hlow t₀ ⟨ht₀pos.le, ht₀1⟩ hlt
    exact ht₀pos.trans_le (le_csSup hΛb ⟨⟨ht₀pos.le, ht₀1⟩, this⟩)
  refine ⟨t₁, ht₁pos, ht₁mem.1.2, ?_⟩
  rcases (ht₁mem.1.2).lt_or_eq with hlt1 | heq1
  · -- the segment leaves `closure S_h` at `t₁ < 1`
    have hge : h ≤ (seg t₁).2 := by
      by_contra hc
      push Not at hc
      have hev : ∀ᶠ t in 𝓝 t₁, (seg t).2 < h :=
        ((continuous_snd.comp hsegc).continuousAt).eventually (gt_mem_nhds hc)
      obtain ⟨t, htt, ht1, hth⟩ := exists_gt_of_eventually hev hlt1
      exact hnot t htt ht1 (hlow t ⟨ht₁pos.le.trans htt.le, ht1⟩ hth)
    have hnD : (seg t₁).1 ∉ D := by
      intro hin
      have hev : ∀ᶠ t in 𝓝 t₁, (seg t).1 ∈ D :=
        ((continuous_fst.comp hsegc).continuousAt).eventually (hDo.mem_nhds hin)
      obtain ⟨t, htt, ht1, htD⟩ := exists_gt_of_eventually hev hlt1
      exact hnot t htt ht1 (subset_closure htD)
    refine ⟨by rw [hDo.frontier_eq]; exact ⟨ht₁mem.2, hnD⟩, ?_⟩
    exact EReal.coe_le_coe_iff.2 ((psiSec_le (Ω := Ω) (u := u) (φ := φ) (G := G) (a := a)
      (μ := μ) h _).trans hge)
  · -- the segment reaches `Q`
    have hsQ : P + t₁ • (Q - P) = Q := by rw [heq1]; simp
    have hQcl' : Q.1 ∈ closure D := by rw [← hsQ]; exact ht₁mem.2
    have hQΩ : Q.1 ∉ Ω := by
      have := hQ.1
      rw [hD.isOpen.frontier_eq] at this
      exact this.2
    rw [hsQ]
    refine ⟨by rw [hDo.frontier_eq]; exact ⟨hQcl', fun h' => hQΩ h'.1⟩, ?_⟩
    change ((psiSec Ω u φ G a μ h Q.1 : ℝ) : EReal) ≤ ((Q.2 : ℝ) : EReal)
    by_cases hG : Q.1 ∈ Gsec Ω u G a μ h
    · rw [psiSec_of_mem hG]
      have h1 : (φ Q.1).toReal ≤ Q.2 := by
        have := hQ.2
        rw [← hD.coe_toReal_phi hG.1.1] at this
        exact_mod_cast this
      exact_mod_cast (min_le_left _ _).trans h1
    · rw [psiSec_of_not_mem hG]
      by_contra hc
      push Not at hc
      have hc' : Q.2 < h := by exact_mod_cast hc
      have hQG : Q.1 ∈ G := by
        by_contra hnG
        have := hQ.2
        rw [hD.data_off Q.1 hQ.1 hnG] at this
        have : (1 : ℝ) ≤ Q.2 := by exact_mod_cast this
        linarith
      have hφ : (φ Q.1).toReal ≤ Q.2 := by
        have := hQ.2
        rw [← hD.coe_toReal_phi hQG] at this
        exact_mod_cast this
      have hlow' : μ * finSq a Q.1 ≤ (φ Q.1).toReal := by
        have := hD.data_lower Q.1 hQG
        rw [← hD.coe_toReal_phi hQG] at this
        exact_mod_cast this
      exact hG ⟨⟨hQG, hQcl'⟩, by change μ * finSq a Q.1 ≤ h; linarith⟩

/-- Convex combinations of data points of `u` below height `h` are convex combinations of data
points of `ψ_h`. -/
theorem mem_convexHull_sect (hD : IsClassD μ 0 lam Lam a Ω u φ G) {h : ℝ} (hh1 : h ≤ 1)
    {P : Ep m × ℝ} (hP : P ∈ convexHull ℝ (dataGraph Ω φ)) (hPh : P.2 < h) :
    P ∈ convexHull ℝ (dataGraph (sect Ω u h) (fun z => (psiSec Ω u φ G a μ h z : EReal))) := by
  have hPcl : P ∈ closure (upperGraph Ω u) :=
    convexHull_min (dataGraph_sub_closure hD.bdry)
      (convex_closure_upperGraph hD.convexOn) hP
  rw [convexHull_eq] at hP
  obtain ⟨ι, t, w, z, hw0, hw1, hz, hPc⟩ := hP
  have hpull : ∀ i ∈ t, ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ P + s • (z i - P) ∈
      dataGraph (sect Ω u h) (fun z => (psiSec Ω u φ G a μ h z : EReal)) :=
    fun i hi => hD.pull hh1 hPcl hPh (hz i hi)
  choose! s hs0 hs1 hsR using hpull
  set v : ι → ℝ := fun i => w i / s i
  set R : ι → Ep m × ℝ := fun i => P + s i • (z i - P)
  have hv0 : ∀ i ∈ t, 0 ≤ v i := fun i hi => div_nonneg (hw0 i hi) (hs0 i hi).le
  have hvw : ∀ i ∈ t, w i ≤ v i := fun i hi => by
    simp only [v]; rw [le_div_iff₀ (hs0 i hi)]
    exact mul_le_of_le_one_right (hw0 i hi) (hs1 i hi)
  have hvs : 1 ≤ ∑ i ∈ t, v i := hw1 ▸ Finset.sum_le_sum hvw
  have hcm : t.centerMass v R = P := by
    have hsum : ∑ i ∈ t, v i • R i = (∑ i ∈ t, v i) • P := by
      have h1 : ∀ i ∈ t, v i • R i = v i • P + w i • z i - w i • P := fun i hi => by
        simp only [v, R, smul_add, smul_sub, smul_smul]
        rw [div_mul_cancel₀ _ (hs0 i hi).ne']
        abel
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_smul, ← Finset.sum_smul, hw1, one_smul]
      have : ∑ i ∈ t, w i • z i = P := by
        rw [← hPc, Finset.centerMass, hw1, inv_one, one_smul]
      rw [this]; abel
    rw [Finset.centerMass, hsum, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  rw [← hcm]
  exact t.centerMass_mem_convexHull hv0 (by linarith) fun i hi => hsR i hi

/-- **Boundary data on sections** (Savin p. 19 and p. 22, Definition 2.5): for
`u ∈ D⁰_μ(a)` and `0 < h ≤ 1`, `u` has boundary data `ψ_h` on `S_h`. -/
theorem restrict_hasBdryData (hD : IsClassD μ 0 lam Lam a Ω u φ G) {h : ℝ} (hh1 : h ≤ 1) :
    HasBdryData (sect Ω u h) u (fun z => (psiSec Ω u φ G a μ h z : EReal)) := by
  set D := sect Ω u h
  set ψ : Ep m → EReal := fun z => (psiSec Ω u φ G a μ h z : EReal)
  have hDc : Convex ℝ D := convex_sect hD.convexOn h
  have hconvD := convex_closure_upperGraph (u := u) (hD.convexOn.subset (sect_subset Ω u h) hDc)
  apply Subset.antisymm
  · rintro ⟨x, t⟩ ⟨hcl, hfr, -⟩
    refine ⟨?_, hfr, mem_univ _⟩
    by_cases hth : h ≤ t
    · exact subset_closedConvexHull ⟨hfr, EReal.coe_le_coe_iff.2 ((psiSec_le h x).trans hth)⟩
    push Not at hth
    have hxΩ : x ∉ Ω := by
      intro hx
      have hbv := mem_closure_upperGraph_iff.1 hcl
      obtain ⟨hb, hux⟩ := bdryValue_sect_of_mem hD.isOpen hD.convexOn hfr hx
      rw [hb] at hbv
      have : u x ≤ t := by exact_mod_cast hbv
      linarith
    have hclΩ : (x, t) ∈ closure (upperGraph Ω u) :=
      closure_mono (fun p (hp : p ∈ upperGraph D u) => (⟨hp.1.1, hp.2⟩ : p ∈ upperGraph Ω u)) hcl
    have hxfr : x ∈ frontier Ω := by
      rw [hD.isOpen.frontier_eq]
      exact ⟨closure_mono (sect_subset Ω u h) (frontier_subset_closure hfr), hxΩ⟩
    have hmem : (x, t) ∈ bdryGraph Ω u := ⟨hclΩ, hxfr, mem_univ _⟩
    rw [hD.bdry] at hmem
    have h1 := hmem.1
    rw [closedConvexHull_eq_closure_convexHull] at h1 ⊢
    have hopen : IsOpen {q : Ep m × ℝ | q.2 < h} := isOpen_lt continuous_snd continuous_const
    refine closure_mono ?_ (hopen.inter_closure ⟨hth, h1⟩)
    rintro q ⟨hq1, hq2⟩
    exact hD.mem_convexHull_sect hh1 hq2 hq1
  · rintro ⟨x, t⟩ ⟨hcch, hfr, -⟩
    refine ⟨?_, hfr, mem_univ _⟩
    refine closedConvexHull_min (fun p (hp : p ∈ dataGraph D ψ) => ?_) hconvD isClosed_closure hcch
    obtain ⟨hp1, hp2⟩ := hp
    have hp2' : psiSec Ω u φ G a μ h p.1 ≤ p.2 := EReal.coe_le_coe_iff.1 hp2
    by_cases hth : h ≤ p.2
    · exact mem_closure_upperGraph_sect' (frontier_subset_closure hp1) hth
    push Not at hth
    have hG : p.1 ∈ Gsec Ω u G a μ h := by
      by_contra hG
      rw [psiSec_of_not_mem hG] at hp2'
      linarith
    rw [psiSec_of_mem hG] at hp2'
    have hφ : (φ p.1).toReal ≤ p.2 := by
      rcases min_le_iff.1 hp2' with h' | h'
      · exact h'
      · linarith
    have hdat : p ∈ dataGraph Ω φ := ⟨hD.G_sub hG.1.1, by
      rw [← hD.coe_toReal_phi hG.1.1]; exact_mod_cast hφ⟩
    exact mem_closure_upperGraph_sect (dataGraph_sub_closure hD.bdry hdat) hth

end IsClassD

end MongeAmpere.LocalizationClass

end
