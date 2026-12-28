/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Global.BoundaryStrip
public import MongeAmpere.Boundary.Global.HolderGluingOfStrip
public import MongeAmpere.Boundary.Global.DeepPlaneSeparation
public import MongeAmpere.Boundary.Global.DeepInteriorEstimate

/-!
# Global `C^{2,α}(Ω̄)` estimate ([S] Thm 7.3, p. 37)

`exists_global_c2Alpha_of_perturbative`: on a uniformly convex `C^{2,α}` domain, for convex
classical solutions of `det D²u = f`, `λ ≤ f`, `‖f‖_{C^α} ≤ K`, with `C^{2,α}` boundary data `φ`,
Lipschitz, with supporting planes of bounded slope and uniform quadratic separation on `∂Ω`,
`‖u‖_{C^{2,α}(Ω)} ≤ C`, given [S] Thm 7.1 in the form `PointwiseC2AlphaSep` (lower separation on all
of `∂Ω`) and the perturbative interior estimate (`InteriorPerturbativeC2Alpha`).

Structure ([S] p. 37): expansion at each boundary point (`exists_boundary_expansion`); the
strip `dist(·, ∂Ω) ≤ t_s` (`strip_point`, from `strip_estimate`); positivity of `D²u` in the
strip gives a uniform gap (`exists_gap`) and hence the deep-interior estimate
(`exists_deep_interior_holder`); the pieces are glued by `norm_sub_le_global`.
-/

public section

open Set Metric Filter
open scoped NNReal RealInnerProductSpace Topology

namespace MongeAmpere.GlobalRegularity

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `‖opForm A‖ ≤ ‖A‖`. -/
theorem norm_opForm_le (A : (E d) →L[ℝ] E d) : ‖opForm A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun v w => ?_
  rw [opForm_apply, Real.norm_eq_abs]
  calc |⟪A v, w⟫| ≤ ‖A v‖ * ‖w‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖A‖ * ‖v‖ * ‖w‖ := mul_le_mul_of_nonneg_right (A.le_opNorm v) (norm_nonneg _)

/-- A positive `t ≤ b` with `a t^α ≤ η`. -/
theorem exists_small_rpow {α : ℝ} (hα : 0 < α) {a η b : ℝ} (ha : 0 ≤ a) (hη : 0 < η)
    (hb : 0 < b) : ∃ t : ℝ, 0 < t ∧ t ≤ b ∧ a * t ^ α ≤ η := by
  set s := (η / (a + 1)) ^ α⁻¹ with hs
  have hq : 0 < η / (a + 1) := div_pos hη (by linarith)
  have hs0 : 0 < s := Real.rpow_pos_of_pos hq _
  refine ⟨min b s, lt_min hb hs0, min_le_left _ _, ?_⟩
  have h1 : (min b s) ^ α ≤ s ^ α :=
    Real.rpow_le_rpow (lt_min hb hs0).le (min_le_right _ _) hα.le
  rw [hs, Real.rpow_inv_rpow hq.le hα.ne'] at h1
  have h2 : a * (η / (a + 1)) ≤ η := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  calc a * (min b s) ^ α ≤ a * (η / (a + 1)) := mul_le_mul_of_nonneg_left h1 ha
    _ ≤ η := h2

/-- `∂Ω` is nonempty and compact for a nonempty bounded open `Ω ⊆ ℝ^d`, `d ≥ 1`. -/
theorem frontier_nonempty_isCompact (hd : 0 < d) {Ω : Set (E d)} (hne : Ω.Nonempty)
    (hb : Bornology.IsBounded Ω) : (frontier Ω).Nonempty ∧ IsCompact (frontier Ω) := by
  refine ⟨nonempty_frontier_iff.2 ⟨hne, fun hU => ?_⟩,
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)⟩
  obtain ⟨R, hR⟩ := hb.subset_ball 0
  set R' := max R 0 + 1
  have hmem := hR (hU ▸ mem_univ (EuclideanSpace.single (⟨0, hd⟩ : Fin d) R'))
  have h1 : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) R'‖ = R' := by
    have : 0 < R' := by positivity
    simp [abs_of_pos this]
  rw [mem_ball_zero_iff, h1] at hmem
  have : R ≤ max R 0 := le_max_left _ _
  linarith

/-- Distance to `∂Ω` is positive in `Ω`, and the ball of that radius lies in `Ω`. -/
theorem infDist_pos_and_ball_subset {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hfr : (frontier Ω).Nonempty) {x : E d} (hx : x ∈ Ω) :
    0 < infDist x (frontier Ω) ∧ ball x (infDist x (frontier Ω)) ⊆ Ω := by
  refine ⟨(isClosed_frontier.notMem_iff_infDist_pos hfr).1 fun h => ?_, fun y hy => ?_⟩
  · rw [hΩo.frontier_eq] at h; exact h.2 hx
  · exact SectionShrinking.mem_of_dist_lt_infDist_frontier hΩo hx (mem_ball.1 hy)

/-- **The strip** `dist(x, ∂Ω) ≤ t_s` ([S] Cor 7.2): with a nearest boundary point `z`,
`‖D²u(x) - D²P_z‖ ≤ C_s t^α` and `[D²u]_{α, B_{t/2}(x)} ≤ C_s`, `C_s = C₂ (8|C| + 2K)`. -/
theorem strip_point {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {lam Λ ε₀ C₂ : ℝ}
    (hPB : PerturbBound d α lam Λ ε₀ C₂) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hfr : (frontier Ω).Nonempty) (hfc : IsCompact (frontier Ω))
    {u f : (E d) → ℝ} (hu : ConvexOn ℝ (closure Ω) u) (hC2 : ContDiffOn ℝ 2 u Ω)
    (hdet : ∀ x ∈ Ω, (hessianMatrix u x).det = f x) {K : ℝ} (hK : 0 ≤ K)
    (hfK : ∀ x ∈ Ω, ∀ x' ∈ Ω, |f x - f x'| ≤ K * ‖x - x'‖ ^ (α : ℝ))
    {f₀ c : (E d) → ℝ} {b : (E d) → E d} {A : (E d) → (E d) →L[ℝ] E d} {CE r : ℝ}
    (hE : ∀ z ∈ frontier Ω, (∀ v w, ⟪A z v, w⟫ = ⟪v, A z w⟫) ∧ (∀ v, 0 ≤ ⟪A z v, v⟫) ∧
      (A z).det = f₀ z ∧ lam ≤ f₀ z ∧ (∀ x ∈ Ω, |f x - f₀ z| ≤ K * ‖x - z‖ ^ (α : ℝ)) ∧
      ‖A z‖ ≤ Λ ∧ ∀ x ∈ Ω, ‖x - z‖ < r →
        |u x - quadAt (c z) (b z) z (A z) x| ≤ CE * ‖x - z‖ ^ (2 + (α : ℝ)))
    {ts : ℝ} (htr : 2 * ts < r) (hsmall : (8 * |CE| + 2 * K) * ts ^ (α : ℝ) ≤ ε₀) :
    ∀ x ∈ Ω, infDist x (frontier Ω) ≤ ts → ∃ z ∈ frontier Ω,
      dist x z = infDist x (frontier Ω) ∧
      ‖fderiv ℝ (fderiv ℝ u) x - opForm (A z)‖ ≤
        C₂ * (8 * |CE| + 2 * K) * infDist x (frontier Ω) ^ (α : ℝ) ∧
      ∀ x' ∈ ball x (infDist x (frontier Ω) / 2),
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) x'‖ ≤
          C₂ * (8 * |CE| + 2 * K) * ‖x - x'‖ ^ (α : ℝ) := by
  intro x hx hxt
  obtain ⟨z, hz, hdz⟩ := hfc.exists_infDist_eq_dist hfr x
  obtain ⟨ht, hball⟩ := infDist_pos_and_ball_subset hΩo hfr hx
  have hyz : ‖x - z‖ ≤ infDist x (frontier Ω) := by rw [← dist_eq_norm, ← hdz]
  obtain ⟨hAs, hApos, hAdet, hlam, hf₀, hAn, hexp⟩ := hE z hz
  have hsm : (8 * |CE| + 2 * K) * infDist x (frontier Ω) ^ (α : ℝ) ≤ ε₀ :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le hxt α.coe_nonneg)
      (by positivity)).trans hsmall
  have hst := strip_estimate hα1 hPB hu hC2 hdet hfK hAs hApos hAn hAdet hlam hf₀ hexp ht hball
    hyz (by linarith) hK hsm
  have hc := hst x (mem_ball_self (half_pos ht))
  refine ⟨z, hz, hdz.symm, ?_, fun x' hx' => hc.2 x' hx'⟩
  rw [mul_assoc]; exact hc.1

/-- `‖D²u‖` bound and lower bound `D²u ≥ c₀/2` in the strip. -/
theorem strip_bounds {Ω : Set (E d)} {F : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ}
    {A : (E d) → (E d) →L[ℝ] E d} {α Λ Cs ts c₀ : ℝ} (hα0 : 0 ≤ α)
    (hS : ∀ x ∈ Ω, infDist x (frontier Ω) ≤ ts → ∃ z ∈ frontier Ω,
      dist x z = infDist x (frontier Ω) ∧
      ‖F x - opForm (A z)‖ ≤ Cs * infDist x (frontier Ω) ^ α ∧
      ∀ x' ∈ ball x (infDist x (frontier Ω) / 2), ‖F x - F x'‖ ≤ Cs * ‖x - x'‖ ^ α)
    (hCs : 0 ≤ Cs) (hAn : ∀ z ∈ frontier Ω, ‖A z‖ ≤ Λ)
    (hAc : ∀ z ∈ frontier Ω, ∀ v, c₀ * ‖v‖ ^ 2 ≤ ⟪A z v, v⟫) (hsm : Cs * ts ^ α ≤ c₀ / 2) :
    ∀ x ∈ Ω, infDist x (frontier Ω) ≤ ts →
      ‖F x‖ ≤ Λ + Cs * ts ^ α ∧ ∀ v, c₀ / 2 * ‖v‖ ^ 2 ≤ F x v v := by
  intro x hx hxt
  obtain ⟨z, hz, -, hF, -⟩ := hS x hx hxt
  have hF' : ‖F x - opForm (A z)‖ ≤ Cs * ts ^ α :=
    hF.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow infDist_nonneg hxt hα0) hCs)
  refine ⟨?_, fun v => ?_⟩
  · have h1 : ‖F x‖ ≤ ‖opForm (A z)‖ + ‖F x - opForm (A z)‖ :=
      norm_le_insert' (F x) (opForm (A z))
    linarith [(norm_opForm_le (A z)).trans (hAn z hz)]
  · have h1 := (F x - opForm (A z)).le_opNorm₂ v v
    have h2 : F x v v = ⟪A z v, v⟫ + (F x - opForm (A z)) v v := by
      simp [opForm_apply]
    have h3 := neg_abs_le ((F x - opForm (A z)) v v)
    rw [Real.norm_eq_abs] at h1
    have h4 : ‖F x - opForm (A z)‖ * ‖v‖ * ‖v‖ ≤ Cs * ts ^ α * ‖v‖ ^ 2 := by
      rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hF' (sq_nonneg _)
    have h5 : Cs * ts ^ α * ‖v‖ ^ 2 ≤ c₀ / 2 * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hsm (sq_nonneg _)
    have := hAc z hz v
    rw [h2]
    linarith

/-- **Hessian bounds for one solution** from the boundary expansions, the strip and the
deep-interior estimate (the latter given as a consequence of the strip lower bound). -/
theorem hessian_bounds (hd : 1 ≤ d) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : (α : ℝ) ≤ 1)
    {Ω : Set (E d)} {μ M : ℝ} {ν : (E d) → E d} {Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ}
    (h : BoundaryGeometry.UniformBoundaryGeometry α Ω μ M ν Q)
    (hfr : (frontier Ω).Nonempty) (hfc : IsCompact (frontier Ω))
    {lam CE r ε₀ C₂ ts CI rI : ℝ} {K : ℝ≥0} (hlam : 0 < lam) (hr : 0 < r)
    (hPB : PerturbBound d α lam (max CE 1) ε₀ C₂) (hC₂ : 0 ≤ C₂) (hCI : 0 ≤ CI)
    (hts : 0 < ts) (htsμ : ts ≤ μ / 2) (htsr : ts ≤ r / 8)
    (hsmall : (8 * |CE| + 2 * K) * ts ^ (α : ℝ) ≤ ε₀)
    (hsmall2 : C₂ * (8 * |CE| + 2 * K) * ts ^ (α : ℝ) ≤ lam / max CE 1 ^ (d - 1) / 2)
    (hrI : 0 < rI)
    {u f : (E d) → ℝ} (hu : ConvexOn ℝ (closure Ω) u) (hC2 : ContDiffOn ℝ 2 u Ω)
    (hdet : ∀ x ∈ Ω, (hessianMatrix u x).det = f x)
    (hfK : ∀ x ∈ Ω, ∀ x' ∈ Ω, |f x - f x'| ≤ K * ‖x - x'‖ ^ (α : ℝ))
    (hexpz : ∀ z ∈ frontier Ω, ∃ (f₀ c : ℝ) (b : E d) (A : (E d) →L[ℝ] E d),
        (∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) ∧ A.det = f₀ ∧ lam ≤ f₀ ∧ f₀ ≤ K ∧
        (∀ x ∈ Ω, |f x - f₀| ≤ K * ‖x - z‖ ^ (α : ℝ)) ∧ ‖A‖ ≤ CE ∧
        ∀ x ∈ Ω, ‖x - z‖ < r →
          |u x - (c + ⟪b, x - z⟫ + ⟪A (x - z), x - z⟫ / 2)| ≤ CE * ‖x - z‖ ^ (2 + (α : ℝ)))
    (hint : (∀ x ∈ Ω, infDist x (frontier Ω) ≤ ts → ∀ v,
        lam / max CE 1 ^ (d - 1) / 2 * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ u) x v v) →
      ∀ y ∈ Ω, ts / 4 ≤ infDist y (frontier Ω) → ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ CI ∧
        ∀ z ∈ Ω, ts / 4 ≤ infDist z (frontier Ω) → ‖y - z‖ < rI →
          ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖ ≤ CI * ‖y - z‖ ^ (α : ℝ)) :
    (∀ y ∈ Ω, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤
        max CI (max CE 1 + C₂ * (8 * |CE| + 2 * K) * ts ^ (α : ℝ))) ∧
    ∀ y₁ ∈ Ω, ∀ y₂ ∈ Ω, ‖fderiv ℝ (fderiv ℝ u) y₁ - fderiv ℝ (fderiv ℝ u) y₂‖ ≤
      (CI + 4 * (C₂ * (8 * |CE| + 2 * K)) + 5 * (500 * |CE|) +
        2 * max CI (max CE 1 + C₂ * (8 * |CE| + 2 * K) * ts ^ (α : ℝ)) /
          (min rI (ts / 4)) ^ (α : ℝ)) * ‖y₁ - y₂‖ ^ (α : ℝ) := by
  classical
  have hE' : ∀ z, ∃ (f₀ c : ℝ) (b : E d) (A : (E d) →L[ℝ] E d), z ∈ frontier Ω →
      (∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) ∧ A.det = f₀ ∧ lam ≤ f₀ ∧ f₀ ≤ K ∧
        (∀ x ∈ Ω, |f x - f₀| ≤ K * ‖x - z‖ ^ (α : ℝ)) ∧ ‖A‖ ≤ CE ∧
        ∀ x ∈ Ω, ‖x - z‖ < r →
          |u x - quadAt c b z A x| ≤ CE * ‖x - z‖ ^ (2 + (α : ℝ)) := by
    intro z
    by_cases hz : z ∈ frontier Ω
    · obtain ⟨f₀, c, b, A, H⟩ := hexpz z hz
      exact ⟨f₀, c, b, A, fun _ => H⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hz⟩
  choose f₀ c b A hA using hE'
  have hE : ∀ z ∈ frontier Ω, (∀ v w, ⟪A z v, w⟫ = ⟪v, A z w⟫) ∧ (∀ v, 0 ≤ ⟪A z v, v⟫) ∧
      (A z).det = f₀ z ∧ lam ≤ f₀ z ∧ (∀ x ∈ Ω, |f x - f₀ z| ≤ K * ‖x - z‖ ^ (α : ℝ)) ∧
      ‖A z‖ ≤ max CE 1 ∧ ∀ x ∈ Ω, ‖x - z‖ < r →
        |u x - quadAt (c z) (b z) z (A z) x| ≤ CE * ‖x - z‖ ^ (2 + (α : ℝ)) := by
    intro z hz
    obtain ⟨hAs, hAdet, hl, -, hf₀, hAn, hexp⟩ := hA z hz
    exact ⟨hAs, inner_nonneg_of_expansion hα0 hα1 h hz hu hAs hr hexp, hAdet, hl, hf₀,
      hAn.trans (le_max_left _ _), hexp⟩
  have hS := strip_point hα1 hPB h.isOpen hfr hfc hu hC2 hdet K.coe_nonneg hfK hE
    (by linarith) hsmall
  have hCs : 0 ≤ C₂ * (8 * |CE| + 2 * K) := by positivity
  have hAc : ∀ z ∈ frontier Ω, ∀ v, lam / max CE 1 ^ (d - 1) * ‖v‖ ^ 2 ≤ ⟪A z v, v⟫ :=
    fun z hz => by
      obtain ⟨hAs, hApos, hAdet, hl, -, hAn, -⟩ := hE z hz
      exact le_inner_of_det hd hAs hApos hlam hAn (hAdet ▸ hl)
  have hSB := strip_bounds α.coe_nonneg hS hCs (fun z hz => (hE z hz).2.2.2.2.2.1) hAc hsmall2
  have hI := hint fun x hx hxt => (hSB x hx hxt).2
  have hts4 : 0 < ts / 4 := by linarith
  refine ⟨fun y hy => ?_, ?_⟩
  · rcases le_or_gt (infDist y (frontier Ω)) ts with hyt | hyt
    · exact (hSB y hy hyt).1.trans (le_max_right _ _)
    · exact (hI y hy (by linarith)).1.trans (le_max_left _ _)
  refine norm_sub_le_global (G := fun z => opForm (A z)) α.coe_nonneg hα1 hCs
    (by positivity) hCI (lt_min hrI hts4) (min_le_right _ _) hS ?_
    (fun y hy hyt z hz hzt hyz => (hI y hy hyt).2 z hz hzt (hyz.trans_le (min_le_left _ _)))
    (fun y hy => ?_)
  · intro z₁ hz₁ z₂ hz₂ τ hτ hτts hzz
    obtain ⟨hA₁, -, -, -, -, -, hexp₁⟩ := hE z₁ hz₁
    obtain ⟨hA₂, -, -, -, -, -, hexp₂⟩ := hE z₂ hz₂
    exact norm_opForm_sub_le hα1 h hz₁ hA₁ hA₂ hexp₁ hexp₂ hτ (by linarith) (by linarith) hzz
  · rcases le_or_gt (infDist y (frontier Ω)) ts with hyt | hyt
    · exact (hSB y hy hyt).1.trans (le_max_right _ _)
    · exact (hI y hy (by linarith)).1.trans (le_max_left _ _)

/-- `|u| ≤ Mφ + L₀ μ⁻¹` and `‖Du‖ ≤ L₀` from the boundary values and the Lipschitz bound. -/
theorem abs_le_and_norm_fderiv_le {α : ℝ≥0} {Ω : Set (E d)} {μ M : ℝ} {ν : (E d) → E d}
    {Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ} (h :
    BoundaryGeometry.UniformBoundaryGeometry α Ω μ M ν Q)
    (hfr : (frontier Ω).Nonempty) {u φ : (E d) → ℝ} {Mφ L : ℝ}
    (hφ0 : ∀ z ∈ frontier Ω, |φ z| ≤ Mφ) (hbd : ∀ x ∈ frontier Ω, u x = φ x)
    (hLip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u y - u x| ≤ L * ‖y - x‖) :
    ∀ x ∈ Ω, |u x| ≤ Mφ + max L 0 * μ⁻¹ ∧ ‖fderiv ℝ u x‖ ≤ max L 0 := by
  intro x hx
  have hL₀ : 0 ≤ max L 0 := le_max_right _ _
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz⟩ := hfr
    have h1 := hLip z (frontier_subset_closure hz) x (subset_closure hx)
    have h2 := h.norm_sub_le hz (subset_closure hx)
    have h3 : L * ‖x - z‖ ≤ max L 0 * μ⁻¹ :=
      (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left h2 hL₀)
    have h4 := hφ0 z hz
    rw [← hbd z hz] at h4
    have h5 := abs_sub_abs_le_abs_sub (u x) (u z)
    linarith
  · refine norm_fderiv_le_of_lip' ℝ hL₀ ?_
    filter_upwards [h.isOpen.mem_nhds hx] with y hy
    rw [Real.norm_eq_abs]
    exact (hLip x (subset_closure hx) y (subset_closure hy)).trans
      (mul_le_mul_of_nonneg_right (le_max_left L 0) (norm_nonneg _))

/-- **Global `C^{2,α}(Ω̄)` estimate** (`infra:boundary_global`; [S] Thm 7.3, p. 28 and p. 37),
for classical solutions, given [S] Thm 7.1 (`PointwiseC2AlphaSep`, lower separation on all of `∂Ω`)
and the perturbative interior estimate (`InteriorPerturbativeC2Alpha`, [S] Rem 7.7 /
Caffarelli). `C` depends only on `Ω, φ (through Mφ), λ, L, P, ϱ, K, α, d`. -/
theorem exists_global_c2Alpha_of_perturbative (hd : 2 ≤ d) {α : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    (h71 : PointwiseC2AlphaSep d α) (hP2 : InteriorPerturbativeC2Alpha d α)
    {Ω : Set (E d)} (hΩ : IsUniformlyConvexDomain 2 α Ω) {φ : (E d) → ℝ} {Mφ : ℝ}
    (hφ0 : ∀ z ∈ frontier Ω, |φ z| ≤ Mφ)
    (hφ : ∀ z ∈ frontier Ω, ∃ (g : E d) (B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ), ‖g‖ ≤ Mφ ∧
      ‖B‖ ≤ Mφ ∧ ∀ x ∈ frontier Ω,
        |φ x - φ z - ⟪g, x - z⟫ - B (x - z) (x - z) / 2| ≤ Mφ * ‖x - z‖ ^ (2 + (α : ℝ)))
    {lam L P ϱ : ℝ} (hlam : 0 < lam) (hϱ : 0 < ϱ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ f u : (E d) → ℝ, ConvexOn ℝ (closure Ω) u →
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, (hessianMatrix u x).det = f x) → (∀ x ∈ Ω, lam ≤ f x) →
      HolderNormLE 0 α Ω f K → (∀ x ∈ frontier Ω, u x = φ x) →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u y - u x| ≤ L * ‖y - x‖) →
      (∀ z ∈ frontier Ω, ∃ p : E d, ‖p‖ ≤ P ∧ ∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y) →
      (∀ z ∈ frontier Ω, ∀ p : E d, (∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y) →
        ∀ y ∈ frontier Ω, ϱ * ‖y - z‖ ^ 2 ≤ u y - u z - ⟪p, y - z⟫) →
      HolderNormLE 2 α Ω u C := by
  have hα0 : 0 < α := hα.1
  have hα1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα.2.le
  have hα0' : (0 : ℝ) < α := by exact_mod_cast hα0
  obtain ⟨μ, M, ν, Q, h⟩ := hΩ.exists_uniformBoundaryGeometry hα0
  obtain ⟨hfr, hfc⟩ := frontier_nonempty_isCompact (by omega) hΩ.nonempty hΩ.isBounded
  obtain ⟨r, CE, hr, -, hBE⟩ :=
    exists_boundary_expansion (L := L) (P := P) hα0 hα1 h71 hΩ hφ hlam hϱ K
  obtain ⟨ε₀, C₂, hε₀, hC₂, hPB⟩ := hP2 lam (max CE 1) hlam
  have hΛ : 0 < max CE 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hc₀ : 0 < lam / max CE 1 ^ (d - 1) := div_pos hlam (pow_pos hΛ _)
  have hE0 : 0 ≤ 8 * |CE| + 2 * (K : ℝ) := by positivity
  obtain ⟨ts, hts, htsb, htsa⟩ := exists_small_rpow hα0'
    (le_max_of_le_left hE0 : 0 ≤ max (8 * |CE| + 2 * (K : ℝ)) (C₂ * (8 * |CE| + 2 * K)))
    (lt_min hε₀ (half_pos hc₀)) (lt_min (half_pos h.μ_pos) (by linarith : 0 < r / 8))
  have htsα : 0 ≤ ts ^ (α : ℝ) := Real.rpow_nonneg hts.le _
  have hsmall : (8 * |CE| + 2 * K) * ts ^ (α : ℝ) ≤ ε₀ :=
    ((mul_le_mul_of_nonneg_right (le_max_left _ _) htsα).trans htsa).trans (min_le_left _ _)
  have hsmall2 : C₂ * (8 * |CE| + 2 * K) * ts ^ (α : ℝ) ≤ lam / max CE 1 ^ (d - 1) / 2 :=
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) htsα).trans htsa).trans (min_le_right _ _)
  obtain ⟨κ, hκ, hgap⟩ := exists_gap hΩ.isOpen hΩ.convex hΩ.isBounded hts (half_pos hc₀)
    (by linarith : 0 < ts / 4)
  obtain ⟨CI, rI, hrI, hCI, hint⟩ := exists_deep_interior_holder (L := L) hd hα hΩ.isOpen
    hΩ.convex hΩ.isBounded hΩ.nonempty hlam (by linarith : 0 < ts / 4) hκ K
  set Msup := max CI (max CE 1 + C₂ * (8 * |CE| + 2 * K) * ts ^ (α : ℝ)) with hMsup
  set Ch := CI + 4 * (C₂ * (8 * |CE| + 2 * K)) + 5 * (500 * |CE|) +
    2 * Msup / (min rI (ts / 4)) ^ (α : ℝ) with hCh
  set Cfin := max (max (Mφ + max L 0 * μ⁻¹) (max L 0)) (max Msup Ch) with hCfin
  refine ⟨Cfin.toNNReal, fun f u hu hcont hC2 hdet hlo hfK hbd hLip hsupp hsep => ?_⟩
  have hexpz := hBE f u hu hcont hC2 hdet hlo hfK hbd hLip hsupp hsep
  have hfK' : ∀ x ∈ Ω, ∀ x' ∈ Ω, |f x - f x'| ≤ K * ‖x - x'‖ ^ (α : ℝ) :=
    fun x hx x' hx' => by
      rw [← dist_eq_norm]; exact Compat.abs_sub_le_of_holderNormLE_zero hfK hx hx'
  obtain ⟨hM, hH⟩ := hessian_bounds (by omega) hα0 hα1 h hfr hfc hlam hr hPB hC₂ hCI hts
    (htsb.trans (min_le_left _ _)) (htsb.trans (min_le_right _ _)) hsmall hsmall2 hrI hu hC2
    hdet hfK' hexpz fun hlow => hint f u hu hcont hC2 hdet hlo hfK hLip
      fun y hy hyδ z hz => hgap u hu hC2 hlow y hy hyδ z hz
  have hB := abs_le_and_norm_fderiv_le h hfr hφ0 hbd hLip
  have hb : MongeAmpere.HasC2AlphaBound Ω u α Cfin := by
    refine ⟨hΩ.isOpen, hC2, fun x hx y hy => ⟨?_, ?_, ?_, ?_⟩⟩
    · exact (hB x hx).1.trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (hB x hx).2.trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hM x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [dist_eq_norm]
      exact (hH x hx y hy).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg (norm_nonneg _) _))
  exact Compat.holderNormLE_of_hasC2AlphaBound hb

end MongeAmpere.GlobalRegularity

end
