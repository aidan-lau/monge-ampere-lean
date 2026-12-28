/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.KrylovModelDomain
public import MongeAmpere.Elliptic.EvansKrylov.Supergradient
import MongeAmpere.Elliptic.EvansKrylov.Directions
import MongeAmpere.Elliptic.LinearDirichlet.C2AlphaComposition
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The pulled-back tangential function solves a uniformly elliptic equation

With `φ = φ_τ` (`tangentPhi`), the chart `Ĝ` and the cutoff `η`, set

  `φ̃(y) = η(y) φ(Ĝ y)`  (`krylovFn`).

At `y ∈ U₀ ∩ B_{ρ₁}` let `b, λ` be an eigenbasis of `D²u(Ĝ y)`, `DĜ(y) = σ O`, `c_i = O⁻¹ b_i`, and

  `a(y) = σ⁻² ∑ λ_i⁻¹ c_i ⊗ c_i`.

Then `a(y)` is elliptic with constants depending only on `n, k` (`σ ∈ [16/25, 16/9]`) and, by the
second-order chain rule (`D²(φ∘Ĝ)[c,c] = σ² D²φ[Oc, Oc] + Dφ[D²Ĝ[c,c]]`) and the product rule,

  `tr(a(y) D²φ̃(y)) = η tr((D²u)⁻¹ D²φ)(Ĝ y) + O(1)`,

bounded by `tanTrace` plus lower-order terms (`exists_coeff_krylovFn`).
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace
open MongeAmpere

namespace MongeAmpere.HalfDomainPogorelov

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Rank-one sums -/

theorem inner_sum_rankOne_apply (cb : OrthonormalBasis (Fin n) ℝ E) (d : Fin n → ℝ) (ξ : E) :
    ⟪(∑ i, d i • MongeAmpere.rankOneSymm (cb i)) ξ, ξ⟫_ℝ =
      ∑ i, d i * ⟪cb i, ξ⟫_ℝ ^ 2 := by
  simp only [sum_apply, smul_apply,
    MongeAmpere.rankOneSymm_apply, sum_inner, real_inner_smul_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem ellipticCoeff_sum_rankOne (cb : OrthonormalBasis (Fin n) ℝ E) {d : Fin n → ℝ}
    {l L : ℝ} (hd : ∀ i, l ≤ d i ∧ d i ≤ L) :
    MongeAmpere.EllipticCoeff l L
      (∑ i, d i • MongeAmpere.rankOneSymm (cb i)) := by
  intro ξ
  rw [inner_sum_rankOne_apply, ← cb.sum_sq_inner_right ξ, Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i).1 (sq_nonneg _)
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i).2 (sq_nonneg _)

theorem traceComp_sum_rankOne (cb : OrthonormalBasis (Fin n) ℝ E) (d : Fin n → ℝ)
    (H : E →L[ℝ] E) :
    MongeAmpere.traceComp
        (∑ i, d i • MongeAmpere.rankOneSymm (cb i)) H =
      ∑ i, d i * ⟪H (cb i), cb i⟫_ℝ := by
  rw [MongeAmpere.traceComp_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MongeAmpere.traceComp_smul_left, MongeAmpere.traceComp_comm,
    MongeAmpere.traceComp_rankOne]

/-! ### Derivatives of `φ ∘ Ĝ` -/

variable [NeZero n] {δ : ℝ} {e : EuclideanSpace ℝ (Fin n)}

omit [NeZero n] in
theorem isOpen_setOf_contDiffAt_two (φ : E → ℝ) : IsOpen {x : E | ContDiffAt ℝ 2 φ x} :=
  isOpen_iff_mem_nhds.2 fun _ hx => hx.eventually (by simp)

theorem contDiffAt_comp_chartMap (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {φ : E → ℝ}
    {y : E} (hy : ‖y‖ ≤ 1 / 4) (hφ : ContDiffAt ℝ 2 φ (chartMap δ e y)) :
    ContDiffAt ℝ 2 (fun z => φ (chartMap δ e z)) y :=
  hφ.comp y (contDiffAt_chartMap (m := 2) (chartW_ne_zero he hδ hδ2 hy))

/-- `D(φ∘Ĝ)(y) v = σ Dφ(Ĝ y)(O v)`. -/
theorem fderiv_comp_chartMap_apply (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2) {φ : E → ℝ}
    {y : E} (hy : ‖y‖ ≤ 1 / 4) (hφ : DifferentiableAt ℝ φ (chartMap δ e y)) (v : E) :
    fderiv ℝ (fun z => φ (chartMap δ e z)) y v =
      chartSigma δ e y * fderiv ℝ φ (chartMap δ e y) (chartO δ e y v) := by
  have hG : DifferentiableAt ℝ (chartMap δ e) y :=
    (contDiffAt_chartMap (m := 1) (chartW_ne_zero he hδ hδ2 hy)).differentiableAt (by norm_num)
  rw [show (fun z => φ (chartMap δ e z)) = φ ∘ chartMap δ e from rfl, fderiv_comp y hφ hG,
    ContinuousLinearMap.comp_apply, fderiv_chartMap_apply hδ hδ2 (chartW_ne_zero he hδ hδ2 hy),
    map_smul, smul_eq_mul]

/-- **Second-order chain rule through the conformal chart**:
`D²(φ∘Ĝ)(y)[v,v] = σ² ⟪D²φ(Ĝ y) O v, O v⟫ + Dφ(Ĝ y)[D²Ĝ(y)[v,v]]`. -/
theorem fderiv_fderiv_comp_chartMap_apply (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2)
    {φ : E → ℝ} {y : E} (hy : ‖y‖ < 1 / 4) (hφ : ContDiffAt ℝ 2 φ (chartMap δ e y)) (v : E) :
    fderiv ℝ (fderiv ℝ (fun z => φ (chartMap δ e z))) y v v =
      chartSigma δ e y ^ 2 * ⟪hessian φ (chartMap δ e y) (chartO δ e y v), chartO δ e y v⟫_ℝ +
        fderiv ℝ φ (chartMap δ e y) (fderiv ℝ (fderiv ℝ (chartMap δ e)) y v v) := by
  set U : Set E := {x | ContDiffAt ℝ 2 φ x} with hU
  have hUo : IsOpen U := isOpen_setOf_contDiffAt_two φ
  have hcont : ContinuousOn (chartMap δ e) (ball (0 : E) (1 / 4)) := fun z hz =>
    (contDiffAt_chartMap (m := 0) (chartW_ne_zero he hδ hδ2 (by
      rw [mem_ball, dist_zero_right] at hz; exact hz.le))).continuousAt.continuousWithinAt
  set Vs : Set E := ball (0 : E) (1 / 4) ∩ chartMap δ e ⁻¹' U with hVs
  have hVo : IsOpen Vs := hcont.isOpen_inter_preimage isOpen_ball hUo
  have hφU : ContDiffOn ℝ 2 φ U := fun x hx => hx.contDiffWithinAt
  have hGV : ContDiffOn ℝ 2 (chartMap δ e) Vs := fun z hz =>
    (contDiffAt_chartMap (m := 2) (chartW_ne_zero he hδ hδ2 (by
      have := hz.1; rw [mem_ball, dist_zero_right] at this; exact this.le))).contDiffWithinAt
  have hyV : y ∈ Vs := ⟨by rw [mem_ball, dist_zero_right]; exact hy, hφ⟩
  rw [fderiv_fderiv_comp_apply hUo hVo hφU hGV (fun z hz => hz.2) hyV v v,
    fderiv_chartMap_apply hδ hδ2 (chartW_ne_zero he hδ hδ2 hy.le)]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← hessian_inner]
  ring

/-! ### The coefficient -/

/-- The localized, pulled-back tangential function `φ̃ = η · (φ_τ ∘ Ĝ)`. -/
@[expose] noncomputable def krylovFn (n : ℕ) [NeZero n] {k : ℝ} (hk : 0 < k) (δ : ℝ)
    (e τ : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun z => krylovBump n hk z * tangentPhi δ e τ u (chartMap δ e z)

/-- The ellipticity constants of the pulled-back coefficient. -/
@[expose] noncomputable def krylovLam (n : ℕ) (k : ℝ) : ℝ := 81 / 256 * (hessBound n k)⁻¹

@[expose] noncomputable def krylovLAM (n : ℕ) (k : ℝ) : ℝ := 625 / 256 * (ellipConst n k)⁻¹

/-- The bound on `tr(a D²φ̃)` and on `|∇φ̃|`. -/
@[expose] noncomputable def krylovC0 (n : ℕ) (k c₂ M : ℝ) : ℝ :=
  tanTrace n k + n * krylovLAM n k * (tanLip n k * c₂ + phiBound n k * M + 4 * M * tanLip n k) +
    (2 * tanLip n k + phiBound n k * M)

namespace HalfDomainSetting

variable {k : ℝ} {Ω V : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}

omit [NeZero n] in
theorem abs_clm_apply_le (A : E →L[ℝ] ℝ) (w : E) : |A w| ≤ ‖A‖ * ‖w‖ := by
  rw [← Real.norm_eq_abs]; exact A.le_opNorm w

/-- **The pulled-back equation.** At `y ∈ U₀ ∩ B_{ρ₁}` there is a coefficient `a`,
`krylovLam ≤ a ≤ krylovLAM`, with `|tr(a D²φ̃(y))| ≤ krylovC0`. -/
theorem exists_coeff_krylovFn (h : HalfDomainSetting δ k e Ω V u) (hk : 0 < k)
    (hδ2 : δ ≤ 1 / 2) (hδs : δ ≤ deltaSmall n k) {τ : E} (hτ : ‖τ‖ ≤ 1) {c₂ M : ℝ}
    (hc₂ : ∀ y : E, ‖y‖ ≤ 1 / 4 → ‖fderiv ℝ (fderiv ℝ (chartMap δ e)) y‖ ≤ c₂)
    (hM : ∀ y : E, ‖fderiv ℝ (krylovBump n hk) y‖ ≤ M ∧
      ‖fderiv ℝ (fderiv ℝ (krylovBump n hk)) y‖ ≤ M)
    {y : E} (hyU : y ∈ modelDom) (hyr : ‖y‖ < chartRad n k) :
    ∃ a : E →L[ℝ] E, MongeAmpere.EllipticCoeff (krylovLam n k) (krylovLAM n k) a ∧
      |MongeAmpere.traceComp a (hessian (krylovFn n hk δ e τ u) y)| ≤ krylovC0 n k c₂ M := by
  have he := h.norm_e
  have hδ := h.delta_nonneg
  have hy4 : ‖y‖ ≤ 1 / 4 := hyr.le.trans (chartRad_le_quarter n k)
  have hy4' : ‖y‖ < 1 / 4 := hyr.trans_le (chartRad_le_quarter n k)
  have hq : modelQ y < 0 := mem_modelDom_iff.1 hyU
  set x := chartMap δ e y with hxdef
  have hx : x ∈ Ω := h.chartMap_mem hδ2 hyr.le hq
  have hxr : ‖x‖ ≤ pogRadius n k := h.norm_chartMap_le_pogRadius hδ2 hyr.le
  have hxk2 : ‖x‖ ≤ k / 2 := hxr.trans (pogRadius_le h.k_pos h.k_le_one)
  obtain ⟨b, lam, hb, hlam, -, htr⟩ :=
    h.exists_eigen_inverse_hessian hδ2 hδs (subset_closure hx) hxr
  set σ := chartSigma δ e y with hσdef
  obtain ⟨hσ1, hσ2⟩ := chartSigma_bounds he hδ hδ2 hy4
  have hσ0 : 0 < σ := by linarith
  set O := chartO δ e y with hOdef
  set cb := b.map O.symm with hcbdef
  have hcb : ∀ i, O (cb i) = b i := fun i => by simp [hcbdef]
  have hcbn : ∀ i, ‖cb i‖ = 1 := fun i => cb.orthonormal.1 i
  have hE0 := ellipConst_pos n hk
  have hH0 := hessBound_pos n hk
  have hlam0 : ∀ i, 0 < lam i := fun i => hE0.trans_le (hlam i).1
  set d : Fin n → ℝ := fun i => (σ ^ 2)⁻¹ * (lam i)⁻¹ with hddef
  have hs1 : 81 / 256 ≤ (σ ^ 2)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by positivity)]; nlinarith
  have hs2 : (σ ^ 2)⁻¹ ≤ 625 / 256 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hl1 : ∀ i, (hessBound n k)⁻¹ ≤ (lam i)⁻¹ := fun i =>
    (inv_le_inv₀ hH0 (hlam0 i)).2 (hlam i).2
  have hl2 : ∀ i, (lam i)⁻¹ ≤ (ellipConst n k)⁻¹ := fun i =>
    (inv_le_inv₀ (hlam0 i) hE0).2 (hlam i).1
  have hd : ∀ i, krylovLam n k ≤ d i ∧ d i ≤ krylovLAM n k := fun i =>
    ⟨mul_le_mul hs1 (hl1 i) (by positivity) (by positivity),
      mul_le_mul hs2 (hl2 i) (inv_pos.2 (hlam0 i)).le (by norm_num)⟩
  refine ⟨∑ i, d i • MongeAmpere.rankOneSymm (cb i), ellipticCoeff_sum_rankOne cb hd, ?_⟩
  rw [traceComp_sum_rankOne]
  -- smoothness
  set φ := tangentPhi δ e τ u with hφdef
  set η := krylovBump n hk with hηdef
  have hφx : ContDiffAt ℝ 2 φ x := h.contDiffAt_tangentPhi τ (subset_closure hx)
  have hψ : ContDiffAt ℝ 2 (fun z => φ (chartMap δ e z)) y :=
    contDiffAt_comp_chartMap he hδ hδ2 hy4 hφx
  have hη : ContDiffAt ℝ 2 η y := η.contDiff.contDiffAt
  -- the lower-order remainder
  set R : Fin n → ℝ := fun i =>
    η y * fderiv ℝ φ x (fderiv ℝ (fderiv ℝ (chartMap δ e)) y (cb i) (cb i)) +
      φ x * fderiv ℝ (fderiv ℝ η) y (cb i) (cb i) +
      2 * (fderiv ℝ η y (cb i) * fderiv ℝ (fun z => φ (chartMap δ e z)) y (cb i)) with hRdef
  have hi : ∀ i, d i * ⟪hessian (krylovFn n hk δ e τ u) y (cb i), cb i⟫_ℝ =
      η y * ((lam i)⁻¹ * ⟪hessian φ x (b i), b i⟫_ℝ) + d i * R i := by
    intro i
    rw [hessian_inner, show krylovFn n hk δ e τ u = fun z => η z * φ (chartMap δ e z) from rfl,
      fderiv_fderiv_mul_apply hη hψ, fderiv_fderiv_comp_chartMap_apply he hδ hδ2 hy4' hφx,
      ← hOdef, ← hσdef, hcb]
    simp only [hddef, hRdef]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib, ← Finset.mul_sum, ← htr]
  -- bounds
  have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ η y)).trans (hM y).1
  have hc₂0 : 0 ≤ c₂ :=
    (norm_nonneg (fderiv ℝ (fderiv ℝ (chartMap δ e)) y)).trans (hc₂ y hy4)
  have hTL : 0 ≤ tanLip n k := by
    have := hessBound_pos n hk; have := lipConst_pos n hk; unfold tanLip; positivity
  have hφb : 0 ≤ phiBound n k := by have := lipConst_pos n hk; unfold phiBound; positivity
  have hDφ : ‖fderiv ℝ φ x‖ ≤ tanLip n k :=
    h.norm_fderiv_tangentPhi_le hδ2 hδs hτ (subset_closure hx) hxr
  have hφ0 : |φ x| ≤ phiBound n k := h.abs_tangentPhi_le hδ2 hτ (subset_closure hx) hxk2
  have hη0 : 0 ≤ η y := η.nonneg
  have hη1 : η y ≤ 1 := η.le_one
  have hRb : ∀ i, |R i| ≤ tanLip n k * c₂ + phiBound n k * M + 4 * M * tanLip n k := by
    intro i
    have h1 : |fderiv ℝ φ x (fderiv ℝ (fderiv ℝ (chartMap δ e)) y (cb i) (cb i))| ≤
        tanLip n k * c₂ := by
      refine (abs_clm_apply_le _ _).trans (mul_le_mul hDφ ?_ (norm_nonneg _) hTL)
      calc ‖fderiv ℝ (fderiv ℝ (chartMap δ e)) y (cb i) (cb i)‖
          ≤ ‖fderiv ℝ (fderiv ℝ (chartMap δ e)) y‖ * ‖cb i‖ * ‖cb i‖ :=
            ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ c₂ := by rw [hcbn, mul_one, mul_one]; exact hc₂ y hy4
    have h2 : |fderiv ℝ (fderiv ℝ η) y (cb i) (cb i)| ≤ M := by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ (fderiv ℝ η) y (cb i) (cb i)‖
          ≤ ‖fderiv ℝ (fderiv ℝ η) y‖ * ‖cb i‖ * ‖cb i‖ := ContinuousLinearMap.le_opNorm₂ _ _ _
        _ ≤ M := by rw [hcbn, mul_one, mul_one]; exact (hM y).2
    have h3 : |fderiv ℝ η y (cb i)| ≤ M :=
      (abs_clm_apply_le _ _).trans (by rw [hcbn, mul_one]; exact (hM y).1)
    have h4 : |fderiv ℝ (fun z => φ (chartMap δ e z)) y (cb i)| ≤ 2 * tanLip n k := by
      rw [fderiv_comp_chartMap_apply he hδ hδ2 hy4 (hφx.differentiableAt (by norm_num)),
        abs_mul, abs_of_pos hσ0]
      have h5 : |fderiv ℝ φ x (O (cb i))| ≤ tanLip n k := by
        refine (abs_clm_apply_le _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map, hcbn, mul_one]; exact hDφ
      exact mul_le_mul (by linarith) h5 (abs_nonneg _) (by norm_num)
    simp only [hRdef]
    calc |η y * fderiv ℝ φ x (fderiv ℝ (fderiv ℝ (chartMap δ e)) y (cb i) (cb i)) +
          φ x * fderiv ℝ (fderiv ℝ η) y (cb i) (cb i) +
          2 * (fderiv ℝ η y (cb i) * fderiv ℝ (fun z => φ (chartMap δ e z)) y (cb i))|
        ≤ |η y| * |fderiv ℝ φ x (fderiv ℝ (fderiv ℝ (chartMap δ e)) y (cb i) (cb i))| +
          |φ x| * |fderiv ℝ (fderiv ℝ η) y (cb i) (cb i)| +
          2 * (|fderiv ℝ η y (cb i)| * |fderiv ℝ (fun z => φ (chartMap δ e z)) y (cb i)|) := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
          · rw [abs_mul, abs_mul]
          · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 1 * (tanLip n k * c₂) + phiBound n k * M + 2 * (M * (2 * tanLip n k)) := by
          rw [abs_of_nonneg hη0]
          gcongr
      _ = tanLip n k * c₂ + phiBound n k * M + 4 * M * tanLip n k := by ring
  have hsum : |∑ i, d i * R i| ≤
      n * krylovLAM n k * (tanLip n k * c₂ + phiBound n k * M + 4 * M * tanLip n k) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |d i * R i| ≤ ∑ _i : Fin n,
          krylovLAM n k * (tanLip n k * c₂ + phiBound n k * M + 4 * M * tanLip n k) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_pos (by have := hlam0 i; positivity)]
          exact mul_le_mul (hd i).2 (hRb i) (abs_nonneg _) (by unfold krylovLAM; positivity)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have htrb := h.abs_traceComp_hessian_tangentPhi_le hδ2 hδs hτ hx hxr
  calc |η y * MongeAmpere.traceComp (Ring.inverse (hessian u x)) (hessian φ x) + ∑ i, d i * R i|
      ≤ |η y| * |MongeAmpere.traceComp (Ring.inverse (hessian u x)) (hessian φ x)| +
          |∑ i, d i * R i| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 * tanTrace n k +
          n * krylovLAM n k * (tanLip n k * c₂ + phiBound n k * M + 4 * M * tanLip n k) := by
        rw [abs_of_nonneg hη0]; gcongr
    _ ≤ krylovC0 n k c₂ M := by
        unfold krylovC0; nlinarith [mul_nonneg hφb hM0]

end HalfDomainSetting

end MongeAmpere.HalfDomainPogorelov

end
