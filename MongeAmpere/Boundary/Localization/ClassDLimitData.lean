/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.ClassD

/-!
# The set `G` and the boundary data in the limit of the classes `D^σ_μ`

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §5, p. 17. Auxiliary lemmas for
`exists_limit_classD`:

* `ClassD_finSq_eq`, `ClassD_tendsto_partialSq`: `∑ a_i² x_i²` along converging weights in `EReal`
  (only the coordinates with finite limit weight are kept);
* `ClassD_exists_approx`: every point of the inner ellipsoid of the limit weights is the limit of
  points `g_j ∈ G_j`, with `finSq (a j) g_j → finSq a' x` (Savin (5.5) ⇒ (5.9), inner part);
* `ClassD_limit_cases`: limits of points `(z_j, t_j)` of the data graphs `Φ_j` either lie over
  the limit flat set `{x_n = 0, Flat a', μ ∑ a_i² x_i² ≤ 1}` with `μ ∑ a_i² x_i² ≤ t`, or have
  `t ≥ 1` (Savin (5.6)–(5.7) ⇒ (5.10)–(5.11), lower bounds);
* `ClassD_exists_frontier_approx`: boundary points of the limit domain are limits of boundary
  points;
* `ClassD_dataGraph_closureData`: the closure of a data graph is again a data graph.
-/

public section

open Set Filter Topology Metric

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ}

/-! ### Weighted sums -/

/-- `finSq` without the case split (`toReal ⊤ = 0`). -/
theorem ClassD_finSq_eq (a : Fin m → EReal) (x : Ep m) :
    finSq a x = ∑ i, (a i).toReal ^ 2 * x (Fin.castSucc i) ^ 2 := by
  unfold finSq
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [h, EReal.toReal_top]; ring
  · rfl

theorem ClassD_finSq_congr (a : Fin m → EReal) {x y : Ep m}
    (h : ∀ i, x (Fin.castSucc i) = y (Fin.castSucc i)) : finSq a x = finSq a y := by
  simp only [ClassD_finSq_eq, h]

theorem ClassD_finSq_smul (a : Fin m → EReal) (c : ℝ) (x : Ep m) :
    finSq a (c • x) = c ^ 2 * finSq a x := by
  simp only [ClassD_finSq_eq, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- The part of `finSq b x` over the coordinates where `a'` is finite. -/
@[expose] noncomputable def ClassD_partialSq (a' b : Fin m → EReal) (x : Ep m) : ℝ :=
  ∑ i, if a' i = ⊤ then 0 else (b i).toReal ^ 2 * x (Fin.castSucc i) ^ 2

theorem ClassD_partialSq_self (a' : Fin m → EReal) (x : Ep m) :
    ClassD_partialSq a' a' x = finSq a' x := rfl

theorem ClassD_partialSq_le (a' b : Fin m → EReal) (x : Ep m) :
    ClassD_partialSq a' b x ≤ finSq b x := by
  rw [ClassD_finSq_eq]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs
  · positivity
  · exact le_rfl

theorem ClassD_partialSq_eq_of_flat (a' b : Fin m → EReal) {x : Ep m}
    (hx : ∀ i, a' i = ⊤ → x (Fin.castSucc i) = 0) : ClassD_partialSq a' b x = finSq b x := by
  rw [ClassD_finSq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rw [hx i h]; ring
  · rfl

/-- Convergence of the partial sums along converging weights and points. -/
theorem ClassD_tendsto_partialSq {a : ℕ → Fin m → EReal} {a' : Fin m → EReal}
    (ha : ∀ i, Tendsto (fun j => a j i) atTop (𝓝 (a' i))) (hbot : ∀ i, a' i ≠ ⊥)
    {z : ℕ → Ep m} {z₀ : Ep m} (hz : Tendsto z atTop (𝓝 z₀)) :
    Tendsto (fun j => ClassD_partialSq a' (a j) (z j)) atTop (𝓝 (finSq a' z₀)) := by
  rw [← ClassD_partialSq_self]
  unfold ClassD_partialSq
  refine tendsto_finsetSum _ fun i _ => ?_
  split_ifs with h
  · exact tendsto_const_nhds
  · have h1 := (EReal.tendsto_toReal h (hbot i)).comp (ha i)
    have h2 : Tendsto (fun j => z j (Fin.castSucc i)) atTop (𝓝 (z₀ (Fin.castSucc i))) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)).continuous.tendsto _).comp hz
    exact (h1.pow 2).mul (h2.pow 2)

theorem ClassD_ne_bot {μ : ℝ} (_hμ : 0 < μ) {b : EReal} (hb : (μ : EReal) ≤ b) : b ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot μ) hb

/-! ### Inner approximants -/

/-- Points of the inner ellipsoid of the limit weights are limits of points of `G_j`. -/
theorem ClassD_exists_approx {μ lam Lam : ℝ} {σ : ℕ → ℝ} {a : ℕ → Fin m → EReal}
    {a' : Fin m → EReal} {Ω : ℕ → Set (Ep m)} {u : ℕ → Ep m → ℝ} {φ : ℕ → Ep m → EReal}
    {G : ℕ → Set (Ep m)} (hμ : 0 < μ)
    (hD : ∀ j, IsClassD μ (σ j) lam Lam (a j) (Ω j) (u j) (φ j) (G j))
    (hσ : Tendsto σ atTop (𝓝 0)) (ha : ∀ i, Tendsto (fun j => a j i) atTop (𝓝 (a' i)))
    (ha' : ∀ i, (μ : EReal) ≤ a' i) {x : Ep m} (hx : Flat a' x) (hxq : μ⁻¹ * finSq a' x ≤ 1) :
    ∃ g : ℕ → Ep m, (∀ᶠ j in atTop, g j ∈ G j) ∧ Tendsto g atTop (𝓝 (tanPart x)) ∧
      Tendsto (fun j => finSq (a j) (g j)) atTop (𝓝 (finSq a' x)) := by
  classical
  have hbot : ∀ i, a' i ≠ ⊥ := fun i => ClassD_ne_bot hμ (ha' i)
  -- the weighted sums at `x` converge
  have hF : Tendsto (fun j => finSq (a j) x) atTop (𝓝 (finSq a' x)) := by
    have h := ClassD_tendsto_partialSq ha hbot (tendsto_const_nhds (x := x))
    refine h.congr fun j => ClassD_partialSq_eq_of_flat _ _ hx
  set s : ℕ → ℝ := fun j => 1 / max 1 (Real.sqrt (finSq (a j) x / μ)) with hs
  have hs1 : Tendsto s atTop (𝓝 1) := by
    have hq : finSq a' x / μ ≤ 1 := by rw [div_eq_inv_mul]; exact hxq
    have hlim : 1 / max 1 (Real.sqrt (finSq a' x / μ)) = 1 := by
      rw [max_eq_left (Real.sqrt_le_one.2 hq), div_one]
    rw [← hlim]
    exact tendsto_const_nhds.div (tendsto_const_nhds.max (hF.div_const μ).sqrt)
      (lt_max_of_lt_left one_pos).ne'
  -- after scaling, `s j • x'` lies in the inner ellipsoid of `a j`, for large `j`
  have hflat : ∀ᶠ j in atTop, Flat (a j) (s j • x) := by
    refine Filter.eventually_all.2 fun i => ?_
    by_cases hi : a' i = ⊤
    · exact Eventually.of_forall fun j _ => by
        simp [PiLp.smul_apply, hx i hi]
    · filter_upwards [(ha i).eventually (isOpen_ne.mem_nhds hi)] with j hj hj'
      exact absurd hj' hj
  have hin : ∀ j, μ⁻¹ * finSq (a j) (s j • x) ≤ 1 := fun j => by
    rw [ClassD_finSq_smul]
    have hF0 : 0 ≤ finSq (a j) x := finSq_nonneg _ _
    have hM : 1 ≤ max 1 (Real.sqrt (finSq (a j) x / μ)) := le_max_left _ _
    have hMpos : 0 < max 1 (Real.sqrt (finSq (a j) x / μ)) := one_pos.trans_le hM
    have hM2 : finSq (a j) x / μ ≤ (max 1 (Real.sqrt (finSq (a j) x / μ))) ^ 2 :=
      calc finSq (a j) x / μ = (Real.sqrt (finSq (a j) x / μ)) ^ 2 :=
            (Real.sq_sqrt (div_nonneg hF0 hμ.le)).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    have heq : μ⁻¹ * (s j ^ 2 * finSq (a j) x) =
        (finSq (a j) x / μ) / (max 1 (Real.sqrt (finSq (a j) x / μ))) ^ 2 := by
      simp only [hs]; field_simp
    rw [heq, div_le_one (pow_pos hMpos 2)]
    exact hM2
  -- choose the points of `G j`
  let P : ℕ → Ep m → Prop := fun j g => g ∈ G j ∧ ∀ i, g (Fin.castSucc i) = s j * x (Fin.castSucc i)
  have hex : ∀ᶠ j in atTop, ∃ g, P j g := hflat.mono fun j hj => by
    obtain ⟨g, hg, hgi⟩ := (hD j).G_inner (s j • x) hj (hin j)
    exact ⟨g, hg, fun i => by rw [hgi i]; rfl⟩
  let g : ℕ → Ep m := fun j => if h : ∃ g, P j g then h.choose else 0
  have hgP : ∀ᶠ j in atTop, P j (g j) := hex.mono fun j hj => by
    simp only [g, hj, ↓reduceDIte]; exact hj.choose_spec
  refine ⟨g, hgP.mono fun j hj => hj.1, ?_, ?_⟩
  · -- `g j = s j • x' + x_n(g j) e_n`, `0 ≤ x_n(g j) ≤ σ j`
    have hdecomp : ∀ᶠ j in atTop, g j = s j • tanPart x + xn (g j) • en m := hgP.mono fun j hj => by
      ext k
      refine Fin.lastCases ?_ (fun i => ?_) k
      · simp [xn, tanPart, en]
      · simp [hj.2 i, tanPart_castSucc, en_castSucc]
    have hxn : Tendsto (fun j => xn (g j)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hσ ?_ ?_
      · exact hgP.mono fun j hj =>
          (hD j).xn_nonneg_closure (frontier_subset_closure ((hD j).G_sub hj.1))
      · exact hgP.mono fun j hj => (hD j).G_xn _ hj.1
    have hlim : Tendsto (fun j => s j • tanPart x + xn (g j) • en m) atTop
        (𝓝 ((1 : ℝ) • tanPart x + (0 : ℝ) • en m)) :=
      (hs1.smul_const _).add (hxn.smul_const _)
    rw [one_smul, zero_smul, add_zero] at hlim
    exact hlim.congr' (hdecomp.mono fun j hj => hj.symm)
  · have hlim : Tendsto (fun j => s j ^ 2 * finSq (a j) x) atTop (𝓝 (1 ^ 2 * finSq a' x)) :=
      (hs1.pow 2).mul hF
    rw [one_pow, one_mul] at hlim
    refine hlim.congr' (hgP.mono fun j hj => ?_)
    rw [← ClassD_finSq_smul]
    exact ClassD_finSq_congr _ fun i => by rw [hj.2 i]; rfl

/-! ### Limits of points of the data graphs -/

/-- Limits of points `(z_j, t_j)` of the data graphs: either over the limit flat set with
`μ ∑ a_i² z_i² ≤ t`, or with `t ≥ 1`. -/
theorem ClassD_limit_cases {μ lam Lam : ℝ} {σ : ℕ → ℝ} {a : ℕ → Fin m → EReal}
    {a' : Fin m → EReal} {Ω : ℕ → Set (Ep m)} {u : ℕ → Ep m → ℝ} {φ : ℕ → Ep m → EReal}
    {G : ℕ → Set (Ep m)} (hμ : 0 < μ)
    (hD : ∀ j, IsClassD μ (σ j) lam Lam (a j) (Ω j) (u j) (φ j) (G j))
    (hσ : Tendsto σ atTop (𝓝 0)) (ha : ∀ i, Tendsto (fun j => a j i) atTop (𝓝 (a' i)))
    (ha' : ∀ i, (μ : EReal) ≤ a' i) {z : ℕ → Ep m} {t : ℕ → ℝ} {z₀ : Ep m} {t₀ : ℝ}
    (hz : Tendsto z atTop (𝓝 z₀)) (ht : Tendsto t atTop (𝓝 t₀))
    (hmem : ∀ᶠ j in atTop, z j ∈ frontier (Ω j) ∧ φ j (z j) ≤ t j) :
    (xn z₀ = 0 ∧ Flat a' z₀ ∧ μ * finSq a' z₀ ≤ 1 ∧ μ * finSq a' z₀ ≤ t₀) ∨ 1 ≤ t₀ := by
  have hbot : ∀ i, a' i ≠ ⊥ := fun i => ClassD_ne_bot hμ (ha' i)
  by_cases hA : ∃ᶠ j in atTop, z j ∈ G j
  swap
  · right
    rw [not_frequently] at hA
    refine ge_of_tendsto ht ((hmem.and hA).mono fun j hj => ?_)
    have h1 := (hD j).data_off _ hj.1.1 hj.2
    have h2 := hj.1.2
    rw [h1] at h2
    exact_mod_cast h2
  left
  have hcont_i : ∀ i : Fin m, Continuous fun y : Ep m => y (Fin.castSucc i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)).continuous
  refine ⟨?_, ?_, ?_⟩
  · -- `x_n = 0`
    have h0 : 0 ≤ xn z₀ := ge_of_tendsto ((continuous_xn.tendsto _).comp hz)
      (hmem.mono fun j hj => (hD j).xn_nonneg_closure (frontier_subset_closure hj.1))
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) h0
    have hfr : ∃ᶠ j in atTop, z j ∈ {y : Ep m | xn y ≤ ε} :=
      (hA.and_eventually ((tendsto_order.1 hσ).2 ε hε)).mono fun j hj =>
        ((hD j).G_xn _ hj.1).trans hj.2.le
    have := (isClosed_le continuous_xn continuous_const).mem_of_frequently_of_tendsto hfr hz
    simpa using this
  · -- `Flat a' z₀`
    intro i hi
    have hsq : ∀ K : ℝ, 0 < K → z₀ (Fin.castSucc i) ^ 2 ≤ 1 / (μ * K ^ 2) := by
      intro K hK
      have hev := EReal.tendsto_nhds_top_iff_real.1 (hi ▸ ha i) K
      have hfr : ∃ᶠ j in atTop,
          z j ∈ {y : Ep m | y (Fin.castSucc i) ^ 2 ≤ 1 / (μ * K ^ 2)} := by
        refine (hA.and_eventually hev).mono fun j hj => ?_
        obtain ⟨hzG, hKa⟩ := hj
        show z j (Fin.castSucc i) ^ 2 ≤ 1 / (μ * K ^ 2)
        obtain ⟨hfl, hout⟩ := (hD j).G_outer _ hzG
        by_cases htop : a j i = ⊤
        · rw [hfl i htop, zero_pow two_ne_zero]; positivity
        · have hb : a j i ≠ ⊥ := ne_bot_of_gt hKa
          have hKr : K < (a j i).toReal := by
            rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal htop hb]; exact hKa
          have hterm : (a j i).toReal ^ 2 * z j (Fin.castSucc i) ^ 2 ≤ finSq (a j) (z j) := by
            rw [ClassD_finSq_eq]
            exact Finset.single_le_sum (f := fun i => (a j i).toReal ^ 2 * z j (Fin.castSucc i) ^ 2)
              (fun _ _ => by positivity) (Finset.mem_univ i)
          have hK2 : K ^ 2 ≤ (a j i).toReal ^ 2 := pow_le_pow_left₀ hK.le hKr.le 2
          rw [le_div_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right hK2 (sq_nonneg (z j (Fin.castSucc i)))
          nlinarith
      exact (isClosed_le ((hcont_i i).pow 2) continuous_const).mem_of_frequently_of_tendsto hfr hz
    by_contra hne
    have hc : 0 < z₀ (Fin.castSucc i) ^ 2 := by positivity
    set c := z₀ (Fin.castSucc i) ^ 2
    set K := max 1 (2 / (μ * c))
    have hK1 : 1 ≤ K := le_max_left _ _
    have hK2 : 2 / (μ * c) ≤ K := le_max_right _ _
    have h := hsq K (one_pos.trans_le hK1)
    have hμc : 0 < μ * c := mul_pos hμ hc
    have h3 : 2 ≤ μ * c * K := by
      rw [div_le_iff₀ hμc] at hK2; linarith
    have h4 : μ * c * K ≤ μ * c * K ^ 2 := by
      have := mul_le_mul_of_nonneg_left (le_self_pow₀ hK1 two_ne_zero) hμc.le
      simpa using this
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  · -- the two quadratic bounds
    have hP := ClassD_tendsto_partialSq ha hbot hz
    have hP' : Tendsto (fun j => μ * ClassD_partialSq a' (a j) (z j)) atTop
        (𝓝 (μ * finSq a' z₀)) := hP.const_mul μ
    have hbound : ∃ᶠ j in atTop, μ * ClassD_partialSq a' (a j) (z j) ≤ 1 ∧
        μ * ClassD_partialSq a' (a j) (z j) ≤ t j := by
      refine (hA.and_eventually hmem).mono fun j hj => ?_
      obtain ⟨hzG, -, hφt⟩ := hj
      have hle : μ * ClassD_partialSq a' (a j) (z j) ≤ μ * finSq (a j) (z j) :=
        mul_le_mul_of_nonneg_left (ClassD_partialSq_le _ _ _) hμ.le
      refine ⟨hle.trans ((hD j).G_outer _ hzG).2, hle.trans ?_⟩
      have := ((hD j).data_lower _ hzG).trans hφt
      exact_mod_cast this
    refine ⟨isClosed_Iic.mem_of_frequently_of_tendsto (hbound.mono fun j hj => hj.1) hP', ?_⟩
    have := (isClosed_le continuous_fst continuous_snd).mem_of_frequently_of_tendsto
      (hbound.mono fun j hj => hj.2) (hP'.prodMk_nhds ht)
    exact this

/-! ### Boundary points of the limit domain -/

/-- Every boundary point of the limit domain is a limit of boundary points. -/
theorem ClassD_exists_frontier_approx {Ω : ℕ → Set (Ep m)} {u : ℕ → Ep m → ℝ}
    {Ω' : Set (Ep m)} {u' : Ep m → ℝ} (hΩo : ∀ k, IsOpen (Ω k)) (hΩc : ∀ k, Convex ℝ (Ω k))
    (hΩne : ∀ k, (Ω k).Nonempty) (hΩb : ∀ k, Bornology.IsBounded (Ω k))
    (hfr : ∀ k, (frontier (Ω k)).Nonempty) (hΩ'o : IsOpen Ω') (hΩ'c : Convex ℝ Ω')
    (hΩ'ne : Ω'.Nonempty) (hΩ'b : Bornology.IsBounded Ω') (hG : GraphTendsto Ω u Ω' u')
    {z : Ep m} (hz : z ∈ frontier Ω') :
    ∃ w : ℕ → Ep m, (∀ j, w j ∈ frontier (Ω j)) ∧ Tendsto w atTop (𝓝 z) := by
  classical
  obtain ⟨y, hy, hyz⟩ := exists_tendsto_of_tendsto_hausdorffEDist
    (tendsto_hausdorffEDist_closure_of_graphTendsto hG) (frontier_subset_closure hz)
  have hH := tendsto_hausdorffDist_closure_of_graphTendsto hG
  have hex : ∀ j, ∃ w ∈ frontier (Ω j), dist (y j) w < infDist (y j) (frontier (Ω j)) +
      1 / (j + 1) := fun j =>
    (infDist_lt_iff (hfr j)).1 (lt_add_of_pos_right _ (by positivity))
  choose w hw hwd using hex
  refine ⟨w, hw, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hyz' : Tendsto (fun j => dist (y j) z) atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 hyz
  have hbound : Tendsto (fun j => 2 * dist (y j) z +
      hausdorffDist (closure (Ω j)) (closure Ω') + 1 / ((j : ℝ) + 1)) atTop (𝓝 (2 * 0 + 0 + 0)) :=
    ((hyz'.const_mul 2).add hH).add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [mul_zero, add_zero, add_zero] at hbound
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hbound
  filter_upwards [hy] with j hj
  have h1 := infDist_frontier_le_dist_add_hausdorffDist (hΩo j) (hΩc j) (hΩne j) (hΩb j) hΩ'o
    hΩ'c hΩ'ne hΩ'b hz hj
  have h2 := hwd j
  have h3 := dist_triangle (w j) (y j) z
  rw [dist_comm (w j) (y j)] at h3
  linarith

/-! ### Closure of a data graph -/

/-- The data whose graph is the closure of `dataGraph Ω φ`. -/
@[expose] noncomputable def ClassD_closureData (Ω : Set (Ep m)) (φ : Ep m → EReal) (z : Ep m) : EReal :=
  sInf ((fun t : ℝ => (t : EReal)) '' {t | (z, t) ∈ closure (dataGraph Ω φ)})

theorem ClassD_dataGraph_closureData (Ω : Set (Ep m)) (φ : Ep m → EReal) :
    dataGraph Ω (ClassD_closureData Ω φ) = closure (dataGraph Ω φ) := by
  set D := dataGraph Ω φ
  have hDfr : closure D ⊆ frontier Ω ×ˢ univ :=
    closure_minimal (fun p hp => ⟨hp.1, mem_univ _⟩) (isClosed_frontier.prod isClosed_univ)
  -- upward closure of `closure D`
  have hup : ∀ p ∈ closure D, ∀ c : ℝ, 0 ≤ c → (p.1, p.2 + c) ∈ closure D := by
    intro p hp c hc
    let f : Ep m × ℝ → Ep m × ℝ := fun q => (q.1, q.2 + c)
    have hf : Continuous f := continuous_fst.prodMk (continuous_snd.add continuous_const)
    have hfD : f '' D ⊆ D := by
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨hq.1, hq.2.trans ?_⟩
      exact_mod_cast (le_add_of_nonneg_right hc : q.2 ≤ q.2 + c)
    exact closure_mono hfD (image_closure_subset_closure_image hf ⟨p, hp, rfl⟩)
  ext p
  constructor
  · rintro ⟨hz, hle⟩
    have hε : ∀ ε : ℝ, 0 < ε → (p.1, p.2 + ε) ∈ closure D := by
      intro ε hε
      have hlt : ClassD_closureData Ω φ p.1 < ((p.2 + ε : ℝ) : EReal) :=
        hle.trans_lt (by exact_mod_cast (lt_add_of_pos_right p.2 hε))
      obtain ⟨_, ⟨t, ht, rfl⟩, htlt⟩ := sInf_lt_iff.1 hlt
      have htlt' : t < p.2 + ε := EReal.coe_lt_coe_iff.1 htlt
      have := hup _ ht (p.2 + ε - t) (by linarith)
      simpa using this
    have hlim : Tendsto (fun k : ℕ => (p.1, p.2 + 1 / ((k : ℝ) + 1))) atTop (𝓝 (p.1, p.2 + 0)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [add_zero] at hlim
    exact isClosed_closure.mem_of_tendsto hlim
      (Eventually.of_forall fun k => hε _ (by positivity))
  · intro hp
    refine ⟨(hDfr hp).1, sInf_le ⟨p.2, by simpa using hp, rfl⟩⟩

/-- Replacing the data by the closure of its graph keeps Definition 2.5. -/
theorem ClassD_hasBdryData_closureData {Ω : Set (Ep m)} {u : Ep m → ℝ} {φ : Ep m → EReal}
    (h : HasBdryData Ω u φ) : HasBdryData Ω u (ClassD_closureData Ω φ) := by
  unfold HasBdryData envelopeGraph at h ⊢
  rw [ClassD_dataGraph_closureData, closedConvexHull_closure_eq_closedConvexHull]
  exact h

end MongeAmpere.LocalizationClass

end
