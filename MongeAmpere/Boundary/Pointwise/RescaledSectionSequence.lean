/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.RescaledDomainGeometry
public import MongeAmpere.Boundary.Compactness.CompactnessOfSolutions
public import MongeAmpere.Boundary.SmoothApprox.ViscosityOfClassical
public import MongeAmpere.Boundary.SmoothApprox.FrontierConvergence
public import MongeAmpere.Boundary.Pogorelov.HalfDomainLinearChange

/-!
# Savin's Lemma 7.5: the sections `{w < 1}` and their boundary data

Source: Savin, arXiv 1101.5436, proof of Lemma 7.5, p. 31 ("`u_m : S₁(u_m) → ℝ` converges").
For `w`, `D` in the class of Lemma 7.4 (`RescaledData`) with `0 ∈ D̄`:

* the section `secD D w = {w < 1}` carries the Def. 2.5 data `w|_{∂S}`, `λ ≤ det D²w ≤ Λ`, and
  `0 ≤ w ≤ 1` on `∂S` (`secD_compactData`);
* on `∂D ∩ B̄_{k⁻¹}`: `x_n ≤ Cσ`, `|w - p(x')| ≤ Cσ` with `p(x') = quadP (qOp e Bp) x`;
* a point of `∂D` with `w < 1` lies on `∂S` (`mem_frontier_secD`);
* `RescaledSeq`: a sequence of such data with `σ_j → 0`.
-/

public section

open Set Metric Filter Topology EMetric
open scoped RealInnerProductSpace ENNReal

namespace MongeAmpere.BoundaryExpansion.Compactness

open MongeAmpere MongeAmpere.BoundaryPointwise MongeAmpere.BoundaryViscosity

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

variable {k σ α f₀ lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin (m + 1))}
  {D : Set (EuclideanSpace ℝ (Fin (m + 1)))} {w g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {Bq Bp : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}

/-! ### Points of `D̄` and of `∂D` -/

theorem inner_nonneg_of_mem_closure (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) {x : F}
    (hx : x ∈ closure D) : 0 ≤ ⟪x, e⟫ := by
  have hK : IsClosed {y : F | 0 ≤ ⟪y, e⟫} := isClosed_le continuous_const (by fun_prop)
  exact closure_minimal (fun y hy => (R.inner_pos y hy).le) hK hx

/-- `|x|^{2+α} ≤ k^{-(2+α)}` on `B̄_{k⁻¹}`. -/
theorem rpow_le_kinv (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) (hα : 0 ≤ α) {x : F}
    (hxk : ‖x‖ ≤ k⁻¹) : ‖x‖ ^ (2 + α) ≤ k⁻¹ ^ (2 + α) :=
  Real.rpow_le_rpow (norm_nonneg _) hxk (by linarith)

/-- On `∂D ∩ B̄_{k⁻¹}`: `x_n ≤ σ(k⁻² + k^{-(2+α)})`. -/
theorem frontier_inner_le_big (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) (hα : 0 ≤ α)
    {x : F} (hx : x ∈ frontier D) (hxk : ‖x‖ ≤ k⁻¹) :
    ⟪x, e⟫ ≤ σ * (k⁻¹ ^ 2 + k⁻¹ ^ (2 + α)) := by
  have h1 := R.bdry_q x hx hxk
  have h2 := abs_bilin_tanPart_le R.norm_e Bq x
  have hσ : 0 ≤ σ := (norm_nonneg _).trans R.q_small
  have h3 : ‖Bq‖ * ‖x‖ ^ 2 ≤ σ * k⁻¹ ^ 2 :=
    mul_le_mul R.q_small (pow_le_pow_left₀ (norm_nonneg _) hxk 2) (sq_nonneg _) hσ
  have h4 : σ * ‖x‖ ^ (2 + α) ≤ σ * k⁻¹ ^ (2 + α) :=
    mul_le_mul_of_nonneg_left (rpow_le_kinv R hα hxk) hσ
  rw [abs_le] at h1 h2
  linarith

/-- On `∂D ∩ B̄_{k⁻¹}`: `|w - p(x')| ≤ σ k^{-(2+α)}`. -/
theorem abs_w_sub_quad_le (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) (hα : 0 ≤ α)
    {x : F} (hx : x ∈ frontier D) (hxk : ‖x‖ ≤ k⁻¹) :
    |w x - quadP (qOp e Bp) x| ≤ σ * k⁻¹ ^ (2 + α) := by
  rw [quadP_qOp]
  have hσ : 0 ≤ σ := (norm_nonneg _).trans R.q_small
  exact (R.bdry_p x hx hxk).trans (mul_le_mul_of_nonneg_left (rpow_le_kinv R hα hxk) hσ)

/-! ### The section -/

/-- A point of `D̄` with `w < 1` lies in the closure of the section (segment towards a point of
the section). -/
theorem mem_closure_secD (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) {c y : F}
    (hc : c ∈ secD D w) (hy : y ∈ closure D) (hwy : w y < 1) : y ∈ closure (secD D w) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set s : ℝ := min (1 / 2) (ε / (2 * (‖c - y‖ + 1))) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hsε : s * ‖c - y‖ < ε := by
    have h1 : s ≤ ε / (2 * (‖c - y‖ + 1)) := min_le_right _ _
    have h2 : s * (‖c - y‖ + 1) ≤ ε / 2 := by
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    nlinarith [norm_nonneg (c - y)]
  have hcD : c ∈ interior D := by rw [R.isOpen.interior_eq]; exact hc.1
  have hmem := R.convex.combo_closure_interior_mem_interior hy hcD
    (by linarith : (0 : ℝ) ≤ 1 - s) hs0 (by ring)
  rw [R.isOpen.interior_eq] at hmem
  refine ⟨(1 - s) • y + s • c, ⟨hmem, ?_⟩, ?_⟩
  · have h := R.convexOn.2 hy (subset_closure hc.1) (by linarith : (0 : ℝ) ≤ 1 - s) hs0.le
      (by ring)
    simp only [smul_eq_mul] at h
    have := hc.2
    nlinarith
  · rw [dist_eq_norm]
    have : y - ((1 - s) • y + s • c) = -(s • (c - y)) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hs0.le]
    exact hsε

/-- A point of `∂D` with `w < 1` lies on the boundary of the section. -/
theorem mem_frontier_secD (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) {c y : F}
    (hc : c ∈ secD D w) (hy : y ∈ frontier D) (hwy : w y < 1) : y ∈ frontier (secD D w) := by
  rw [(isOpen_secD R).frontier_eq]
  refine ⟨mem_closure_secD R hc (frontier_subset_closure hy) hwy, fun h => ?_⟩
  have := hy.2
  rw [R.isOpen.interior_eq] at this
  exact this h.1

/-- Points of the boundary of the section: `w ≤ 1`, `|x| ≤ k⁻¹`, and `w < 1` forces `x ∈ ∂D`. -/
theorem frontier_secD_cases (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) {z : F}
    (hz : z ∈ frontier (secD D w)) :
    w z ≤ 1 ∧ 0 ≤ w z ∧ z ∈ closure D ∧ ‖z‖ ≤ k⁻¹ ∧ (w z < 1 → z ∈ frontier D) := by
  have hcl := frontier_subset_closure hz
  obtain ⟨h1, h2, h3⟩ := norm_lt_of_mem_closure_secD R hcl
  refine ⟨h2, R.nonneg z h3, h3, h1, fun hw => ?_⟩
  rw [R.isOpen.frontier_eq]
  refine ⟨h3, fun hzD => ?_⟩
  have hzS : z ∈ secD D w := ⟨hzD, hw⟩
  have := hz.2
  rw [(isOpen_secD R).interior_eq] at this
  exact this hzS

theorem convexOn_secD (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) :
    ConvexOn ℝ (secD D w) w :=
  R.convexOn.subset ((secD_subset D w).trans subset_closure) (convex_secD R)

theorem continuousOn_closure_secD (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) :
    ContinuousOn w (closure (secD D w)) :=
  R.continuousOn.mono (closure_mono (secD_subset D w))

theorem hasBdryData_secD (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) :
    HasBdryData (secD D w) w (fun z => (w z : EReal)) :=
  SmoothApproximation.hasBdryData_of_continuousOn (convexOn_secD R) (continuousOn_closure_secD R)

/-- A viscosity bound with right hand side `g` on `D` gives the constant bound on the section. -/
theorem detGE_secD (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) {c : ℝ}
    (hc : ∀ x ∈ secD D w, c ≤ g x) : DetHessianGE (secD D w) w c := by
  intro x hx φ hφ hmax
  refine (hc x hx).trans (R.detGE x hx.1 φ hφ ?_)
  exact IsMaxFilter.filter_mono hmax (nhdsWithin_le_iff.2
    (mem_nhdsWithin_of_mem_nhds ((isOpen_secD R).mem_nhds hx)))

theorem detLE_secD (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) {c : ℝ}
    (hc : ∀ x ∈ secD D w, g x ≤ c) : DetHessianLE (secD D w) w c := by
  intro x hx φ hφ hconv hmin
  refine (R.detLE x hx.1 φ hφ hconv ?_).trans (hc x hx)
  exact IsMinFilter.filter_mono hmin (nhdsWithin_le_iff.2
    (mem_nhdsWithin_of_mem_nhds ((isOpen_secD R).mem_nhds hx)))

theorem detGE_lam_secD (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) :
    DetHessianGE (secD D w) w lam := fun x hx φ hφ hmax =>
  R.detGE_lam x hx.1 φ hφ (IsMaxFilter.filter_mono hmax (nhdsWithin_le_iff.2
    (mem_nhdsWithin_of_mem_nhds ((isOpen_secD R).mem_nhds hx))))

theorem detLE_Lam_secD (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) :
    DetHessianLE (secD D w) w Lam := fun x hx φ hφ hconv hmin =>
  R.detLE_Lam x hx.1 φ hφ hconv (IsMinFilter.filter_mono hmin (nhdsWithin_le_iff.2
    (mem_nhdsWithin_of_mem_nhds ((isOpen_secD R).mem_nhds hx))))

/-- `|g - f₀| ≤ σ k^{-α}` on the section. -/
theorem abs_g_sub_le (R : RescaledData k σ α f₀ lam Lam e D w g Bq Bp) (hα : 0 ≤ α) {x : F}
    (hx : x ∈ secD D w) : |g x - f₀| ≤ σ * k⁻¹ ^ α := by
  have hxk : ‖x‖ ≤ k⁻¹ := (R.sec_outer x (subset_closure hx.1) hx.2).le
  have hσ : 0 ≤ σ := (norm_nonneg _).trans R.q_small
  exact (R.rhs x hx.1 hxk).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hxk hα) hσ)

/-! ### Sequences -/

/-- A sequence of data of Lemma 7.4 with `σ_j → 0` (and `σ_j` small enough for the geometry). -/
structure RescaledSeq (k α lam Lam : ℝ) (e : F) (σ f₀ : ℕ → ℝ) (D : ℕ → Set F) (w g : ℕ → F → ℝ)
    (Bq Bp : ℕ → F →L[ℝ] F →L[ℝ] ℝ) : Prop where
  resc : ∀ j, RescaledData k (σ j) α (f₀ j) lam Lam e (D j) (w j) (g j) (Bq j) (Bp j)
  zero_mem : ∀ j, (0 : F) ∈ closure (D j)
  σ_pos : ∀ j, 0 < σ j
  σ_small8 : ∀ j, 8 * σ j < 1
  σ_small : ∀ j, 4 * σ j * rad k ^ 2 < kap k / 4
  σ_lim : Tendsto σ atTop (𝓝 0)
  α_nonneg : 0 ≤ α
  lam_pos : 0 < lam
  lam_le : lam ≤ Lam
  f_mem : ∀ j, lam ≤ f₀ j ∧ f₀ j ≤ Lam

variable {σs f₀s : ℕ → ℝ} {Ds : ℕ → Set (EuclideanSpace ℝ (Fin (m + 1)))}
  {ws gs : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {Bqs Bps : ℕ → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}

theorem RescaledSeq.comp (H : RescaledSeq k α lam Lam e σs f₀s Ds ws gs Bqs Bps) {ψ : ℕ → ℕ}
    (hψ : Tendsto ψ atTop atTop) :
    RescaledSeq k α lam Lam e (σs ∘ ψ) (f₀s ∘ ψ) (Ds ∘ ψ) (ws ∘ ψ) (gs ∘ ψ) (Bqs ∘ ψ)
        (Bps ∘ ψ) where
  resc j := H.resc (ψ j)
  zero_mem j := H.zero_mem (ψ j)
  σ_pos j := H.σ_pos (ψ j)
  σ_small8 j := H.σ_small8 (ψ j)
  σ_small j := H.σ_small (ψ j)
  σ_lim := H.σ_lim.comp hψ
  α_nonneg := H.α_nonneg
  lam_pos := H.lam_pos
  lam_le := H.lam_le
  f_mem j := H.f_mem (ψ j)

/-- The centre `κ e/2` of the uniform interior ball. -/
theorem RescaledSeq.center_mem (H : RescaledSeq k α lam Lam e σs f₀s Ds ws gs Bqs Bps) (j : ℕ) :
    (kap k / 2) • e ∈ secD (Ds j) (ws j) :=
  ball_subset_secD (H.resc j) H.α_nonneg (H.zero_mem j) (H.σ_pos j) (H.σ_small8 j)
    (H.σ_small j) (mem_ball_self (by have := kap_pos (H.resc j).k_pos; positivity))

/-! ### Continuity of `(A, x) ↦ ⟪A x, x⟫/2` -/

theorem tendsto_quadP {A : ℕ → F →L[ℝ] F} {A₀ : F →L[ℝ] F} {x : ℕ → F} {x₀ : F}
    (hA : Tendsto A atTop (𝓝 A₀)) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun j => quadP (A j) (x j)) atTop (𝓝 (quadP A₀ x₀)) := by
  have h1 : Tendsto (fun j => A j (x j)) atTop (𝓝 (A₀ x₀)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (A₀, x₀)).comp (hA.prodMk_nhds hx)
  have h2 : Tendsto (fun j => ⟪A j (x j), x j⟫ / 2) atTop (𝓝 (⟪A₀ x₀, x₀⟫ / 2)) :=
    (h1.inner hx).div_const 2
  exact h2

end MongeAmpere.BoundaryExpansion.Compactness

end
