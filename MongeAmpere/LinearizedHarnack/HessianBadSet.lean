/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Analysis.Mollification.SmoothCutoff
public import MongeAmpere.AlexandrovMeasure.MeasureOfContDiff
public import MongeAmpere.Compat.Holder
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# The bad set of the Hessian and the smoothed density

The bad set ([Le] = N. Q. Le, arXiv:1603.04763, p. 13), in hypothesis form. No cited result is used.

Data: a bounded open `G ⊆ B_R` (the normalized section `S₄`), a depth `δ > 0`, the depth region
`G_δ = {x : δ ≤ dist(x, Gᶜ)}` (it contains `S₃` when `dist(S₃, ∂S₄) ≥ δ`), and a convex
`u ∈ C²(G)` with `|Du| ≤ M` on `G_{δ/2}` ([Le] Lemma 2.6 gives this bound on normalized
sections). The bad set is

`H_ε = {x ∈ G_δ : ε tr D²u(x) ≥ 1}`.

[Le] uses `‖D²u‖ ≥ 1/ε`; the trace is used instead (for `D²u ≥ 0`, `‖D²u‖ ≤ tr D²u`, and the
doubling step uses exactly `tr D²u ≤ 1/ε` off `H_ε`, via `cg5#matrix` (c)).

* `integral_cutoff_mul_trace_hessian_le` — **replacement of [Le]'s divergence theorem**: one
  integration by parts against a cutoff `ψ = 1` on `G_δ`, `supp ψ ⊆ G_{δ/2}`,
  `|Dψ| ≤ C/δ`: `∫ ψ Δu = -∫ Dψ · Du ≤ C_B`, `C_B = C_B(d, R, δ, M)`.
* `volume_badSet_le` — `|H_ε| ≤ C_B ε` (Chebyshev).
* `isCompact_badSet` — `H_ε` is compact.
* `exists_smooth_density` — the smoothed indicator `φ_ε`: `C^∞`, `ε ≤ φ_ε ≤ 1`, `φ_ε = 1` on
  `H_ε`, `φ_ε = ε` off an open `U ⊆ G` with `|U| ≤ |H_ε| + ε`, and `‖φ_ε‖_{C^{0,1/2}(G)}`
  finite (`HolderNormLE 0 (1/2) G φ_ε K` for some `K`, which depends on `ε` and `u`; only
  its existence is used, by `exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure`'s `ContDiffOn`
  conclusion).
-/

public section

open MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology ContDiff

namespace MongeAmpere.LinearizedHarnack

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### The depth region -/

/-- A point at positive depth `dist(x, Gᶜ) ≥ δ > 0` lies in `G`. -/
theorem mem_of_le_infDist_compl {G : Set E} {δ : ℝ} (hδ : 0 < δ) {x : E}
    (hx : δ ≤ infDist x Gᶜ) : x ∈ G := by
  by_contra hxG
  rw [infDist_zero_of_mem hxG] at hx
  linarith

/-- The depth region `G_δ` is closed. -/
theorem isClosed_depthRegion (G : Set E) (δ : ℝ) : IsClosed {x : E | δ ≤ infDist x Gᶜ} :=
  isClosed_le continuous_const (continuous_infDist_pt _)

/-- The depth region of a bounded set is compact. -/
theorem isCompact_depthRegion {G : Set E} (hGb : Bornology.IsBounded G) {δ : ℝ} (hδ : 0 < δ) :
    IsCompact {x : E | δ ≤ infDist x Gᶜ} :=
  isCompact_of_isClosed_isBounded (isClosed_depthRegion G δ)
    (hGb.subset fun _ hx => mem_of_le_infDist_compl hδ hx)

/-- The closed `δ/2`-thickening of `G_δ` lies in `G_{δ/2}`. -/
theorem cthickening_depthRegion_subset {G : Set E} (hGb : Bornology.IsBounded G) {δ : ℝ}
    (hδ : 0 < δ) :
    cthickening (δ / 2) {x : E | δ ≤ infDist x Gᶜ} ⊆ {x : E | δ / 2 ≤ infDist x Gᶜ} := by
  intro x hx
  rw [(isCompact_depthRegion hGb hδ).cthickening_eq_biUnion_closedBall (by linarith)] at hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
  have h1 := infDist_le_infDist_add_dist (x := y) (y := x) (s := Gᶜ)
  rw [mem_closedBall] at hxy
  have : dist y x ≤ δ / 2 := by rw [dist_comm]; exact hxy
  change δ / 2 ≤ infDist x Gᶜ
  have hy' : δ ≤ infDist y Gᶜ := hy
  linarith

/-! ### Second derivatives along coordinate directions -/

/-- The coordinate vector `eᵢ`. -/
local notation "e" i => (EuclideanSpace.single i (1 : ℝ) : E)

/-- The `i`-th partial derivative `∂ᵢu` of a `C²` function is `C¹` on the open set. -/
theorem contDiffOn_partial {G : Set E} (hGo : IsOpen G) {u : E → ℝ} (hu : ContDiffOn ℝ 2 u G)
    (v : E) : ContDiffOn ℝ 1 (fun x => fderiv ℝ u x v) G :=
  (hu.fderiv_of_isOpen hGo (by norm_num)).clm_apply contDiffOn_const

/-- `∂ᵥ(∂ᵥu) = D²u(v, v)` on the open set. -/
theorem fderiv_partial_apply {G : Set E} (hGo : IsOpen G) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u G) {x : E} (hx : x ∈ G) (v : E) :
    fderiv ℝ (fun y => fderiv ℝ u y v) x v = fderiv ℝ (fderiv ℝ u) x v v := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ u) x :=
    ((hu.fderiv_of_isOpen hGo (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableOn
      one_ne_zero).differentiableAt (hGo.mem_nhds hx)
  rw [fderiv_clm_apply h1 (differentiableAt_const v)]
  simp

/-- The trace of the Hessian is the sum of the pure second derivatives. -/
theorem trace_hessianMatrix_eq (u : E → ℝ) (x : E) :
    (hessianMatrix u x).trace = ∑ i, fderiv ℝ (fderiv ℝ u) x (e i) (e i) := rfl

/-- `tr D²u` is continuous on the open set. -/
theorem continuousOn_trace_hessianMatrix {G : Set E} (hGo : IsOpen G) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u G) : ContinuousOn (fun x => (hessianMatrix u x).trace) G := by
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) G :=
    (hu.fderiv_of_isOpen hGo (by norm_num)).continuousOn_fderiv_of_isOpen hGo le_rfl
  simp only [trace_hessianMatrix_eq]
  exact continuousOn_finsetSum _ fun i _ => (h2.clm_apply continuousOn_const).clm_apply
    continuousOn_const

/-- `tr D²u ≥ 0` for convex `u`. -/
theorem trace_hessianMatrix_nonneg {G : Set E} (hGo : IsOpen G) {u : E → ℝ}
    (hu : ConvexOn ℝ G u) (hu2 : ContDiffOn ℝ 2 u G) {x : E} (hx : x ∈ G) :
    0 ≤ (hessianMatrix u x).trace := by
  rw [trace_hessianMatrix_eq]
  exact Finset.sum_nonneg fun i _ => fderiv_fderiv_apply_self_nonneg hGo hu hu2 hx _

/-! ### Integration by parts against a cutoff -/

/-- A product `ψ f` with `ψ` continuous, `tsupport ψ` compact in the open `G` and `f` continuous
on `G` is continuous and compactly supported, hence integrable. -/
theorem integrable_mul_of_tsupport_subset {G : Set E} (hGo : IsOpen G) {ψ f : E → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψG : tsupport ψ ⊆ G)
    (hf : ContinuousOn f G) : Integrable (fun x => ψ x * f x) := by
  have hcont : Continuous fun x => ψ x * f x := by
    refine (hψ.continuousOn.mul hf).continuous_of_tsupport_subset hGo ?_
    exact (tsupport_mul_subset_left).trans hψG
  exact hcont.integrable_of_hasCompactSupport hψc.mul_right

/-- **Integration by parts against a cutoff**: for `ψ ∈ C^∞_c` with `tsupport ψ ⊆ G` and
`u ∈ C²(G)`, `∫ ψ tr D²u = -∑ᵢ ∫ ∂ᵢψ ∂ᵢu`. -/
theorem integral_mul_trace_hessian_eq {G : Set E} (hGo : IsOpen G) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u G) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψG : tsupport ψ ⊆ G) :
    ∫ x, ψ x * (hessianMatrix u x).trace =
      -∑ i, ∫ x, fderiv ℝ ψ x (e i) * fderiv ℝ u x (e i) := by
  have hψ1 : Continuous ψ := hψ.continuous
  have hdψ : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv (by simp)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  -- each coordinate
  have hcoord : ∀ i, ∫ x, ψ x * fderiv ℝ (fderiv ℝ u) x (e i) (e i) =
      -∫ x, fderiv ℝ ψ x (e i) * fderiv ℝ u x (e i) := by
    intro i
    set g : E → ℝ := fun x => fderiv ℝ u x (e i) with hg
    have hgC := contDiffOn_partial hGo hu (e i)
    have hgc : ContinuousOn g G := hgC.continuousOn
    have hg'c : ContinuousOn (fun x => fderiv ℝ g x (e i)) G :=
      (hgC.continuousOn_fderiv_of_isOpen hGo le_rfl).clm_apply continuousOn_const
    have hgd : ∀ x ∈ G, DifferentiableAt ℝ g x := fun x hx =>
      (hgC.differentiableOn one_ne_zero).differentiableAt (hGo.mem_nhds hx)
    have heq : ∀ x, ψ x * fderiv ℝ (fderiv ℝ u) x (e i) (e i) = ψ x * fderiv ℝ g x (e i) := by
      intro x
      by_cases hx : x ∈ G
      · rw [hg, fderiv_partial_apply hGo hu hx]
      · have : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hψG h)
        rw [this, zero_mul, zero_mul]
    simp_rw [heq]
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
      (fun x _ => hψd x) (fun x hx => hgd x (hψG hx))
    · have h := integrable_mul_of_tsupport_subset hGo (ψ := fun x => fderiv ℝ ψ x (e i))
        (hdψ.clm_apply continuous_const) (hψc.fderiv_apply (𝕜 := ℝ) (e i))
        ((tsupport_fderiv_apply_subset ℝ (e i)).trans hψG) hgc
      exact h
    · exact integrable_mul_of_tsupport_subset hGo hψ1 hψc hψG hg'c
    · exact integrable_mul_of_tsupport_subset hGo hψ1 hψc hψG hgc
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable fun x => ψ x * fderiv ℝ (fderiv ℝ u) x (e i) (e i) := by
    intro i _
    have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) G :=
      (hu.fderiv_of_isOpen hGo (by norm_num)).continuousOn_fderiv_of_isOpen hGo le_rfl
    exact integrable_mul_of_tsupport_subset hGo hψ1 hψc hψG
      ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)
  simp_rw [trace_hessianMatrix_eq, Finset.mul_sum]
  rw [integral_finsetSum _ hint, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hcoord i

/-! ### The measure of the bad set -/

/-- **`∫ ψ Δu ≤ C_B` and `|H_ε| ≤ C_B ε`** ([Le] p. 13, divergence theorem replaced by an
integration by parts against a cutoff). There is `C_B = C_B(d, R, δ, M)` such that for every
open `G ⊆ B_R`, every convex `u ∈ C²(G)` with `|Du| ≤ M` on `G_{δ/2}` and every `ε > 0`,
`|{x ∈ G_δ : ε tr D²u(x) ≥ 1}| ≤ C_B ε`. -/
theorem exists_volume_badSet_le {R δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) :
    ∃ C_B : ℝ, 0 ≤ C_B ∧ ∀ (G : Set E) (u : E → ℝ), IsOpen G → G ⊆ ball 0 R →
      ConvexOn ℝ G u → ContDiffOn ℝ 2 u G →
      (∀ x, δ / 2 ≤ infDist x Gᶜ → ‖fderiv ℝ u x‖ ≤ M) →
      ∀ ε : ℝ, 0 < ε →
        volume.real {x : E | δ ≤ infDist x Gᶜ ∧ 1 ≤ ε * (hessianMatrix u x).trace} ≤
          C_B * ε := by
  obtain ⟨C₁, C₂, hC₁, -, hcut⟩ := @exists_smoothCutoff E _ _ _ _ _ _
  set V := volume.real (ball (0 : E) R) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨d * (C₁ / (δ / 2) * M * V), by positivity, fun G u hGo hGR hu hu2 hDu ε hε => ?_⟩
  have hGb : Bornology.IsBounded G := isBounded_ball.subset hGR
  set K := {x : E | δ ≤ infDist x Gᶜ} with hK
  obtain ⟨ψ, hψ, hψc, hψ01, hψ1, hψsupp, hψD, -⟩ :=
    hcut K (isCompact_depthRegion hGb hδ) 0 (δ / 2) le_rfl (by linarith)
  have hsupp2 : tsupport ψ ⊆ {x : E | δ / 2 ≤ infDist x Gᶜ} := by
    exact hψsupp.trans (cthickening_depthRegion_subset hGb hδ)
  have hψG : tsupport ψ ⊆ G := fun x hx => mem_of_le_infDist_compl (by linarith) (hsupp2 hx)
  have hψ0 : ∀ x, x ∉ tsupport ψ → ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  -- the function `f = ψ tr D²u`
  set f : E → ℝ := fun x => ψ x * (hessianMatrix u x).trace with hf
  have hfint : Integrable f := integrable_mul_of_tsupport_subset hGo hψ.continuous hψc hψG
    (continuousOn_trace_hessianMatrix hGo hu2)
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · exact mul_nonneg (hψ01 x).1 (trace_hessianMatrix_nonneg hGo hu hu2 (hψG hx))
    · simp [hf, hψ0 x hx]
  -- `∫ f ≤ C_B`
  have hbound : ∀ i : Fin d, |∫ x, fderiv ℝ ψ x (e i) * fderiv ℝ u x (e i)| ≤
      C₁ / (δ / 2) * M * V := by
    intro i
    have hzero : ∀ x, x ∉ ball (0 : E) R → fderiv ℝ ψ x (e i) * fderiv ℝ u x (e i) = 0 := by
      intro x hx
      have hxs : x ∉ tsupport (fderiv ℝ ψ) := fun h => hx (hGR (hψG (tsupport_fderiv_subset ℝ h)))
      rw [image_eq_zero_of_notMem_tsupport hxs]
      simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun x _ => ?_
    rw [norm_mul]
    have hn1 : ‖(e i)‖ = 1 := by simp
    by_cases hx : x ∈ tsupport ψ
    · have h1 : ‖fderiv ℝ ψ x (e i)‖ ≤ C₁ / (δ / 2) := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [hn1, mul_one]
        simpa using hψD x
      have h2 : ‖fderiv ℝ u x (e i)‖ ≤ M := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [hn1, mul_one]
        exact hDu x (hsupp2 hx)
      exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    · have hxs : x ∉ tsupport (fderiv ℝ ψ) := fun h => hx (tsupport_fderiv_subset ℝ h)
      rw [image_eq_zero_of_notMem_tsupport hxs]
      simp only [zero_apply, norm_zero, zero_mul]
      positivity
  have hIf : ∫ x, f x ≤ d * (C₁ / (δ / 2) * M * V) := by
    rw [hf, integral_mul_trace_hessian_eq hGo hu2 hψ hψc hψG]
    calc -∑ i, ∫ x, fderiv ℝ ψ x (e i) * fderiv ℝ u x (e i)
        ≤ ∑ i : Fin d, |∫ x, fderiv ℝ ψ x (e i) * fderiv ℝ u x (e i)| := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_le_sum fun i _ => neg_le_abs _
      _ ≤ ∑ _i : Fin d, C₁ / (δ / 2) * M * V := Finset.sum_le_sum fun i _ => hbound i
      _ = d * (C₁ / (δ / 2) * M * V) := by simp
  -- Chebyshev
  have hcheb := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hf0) hfint (1 / ε)
  have hsub : {x : E | δ ≤ infDist x Gᶜ ∧ 1 ≤ ε * (hessianMatrix u x).trace} ⊆
      {x | 1 / ε ≤ f x} := by
    intro x ⟨hxK, hx1⟩
    simp only [mem_ofPred_eq, hf]
    rw [hψ1 x (by rw [cthickening_zero]; exact subset_closure hxK), one_mul, div_le_iff₀ hε]
    linarith
  have hfin : volume {x | 1 / ε ≤ f x} ≠ (⊤ : ℝ≥0∞) := by
    refine ne_top_of_le_ne_top (measure_ball_lt_top (x := (0 : E)) (r := R)).ne
      (measure_mono fun x hx => ?_)
    by_contra hxR
    have hxs : x ∉ tsupport ψ := fun h => hxR (hGR (hψG h))
    have : f x = 0 := by simp [hf, hψ0 x hxs]
    have h1 : (0 : ℝ) < 1 / ε := by positivity
    have : 1 / ε ≤ f x := hx
    linarith
  have hmono := measureReal_mono hsub hfin
  have h1 : 1 / ε * volume.real {x : E | δ ≤ infDist x Gᶜ ∧ 1 ≤ ε * (hessianMatrix u x).trace}
      ≤ d * (C₁ / (δ / 2) * M * V) :=
    (mul_le_mul_of_nonneg_left hmono (by positivity)).trans (hcheb.trans hIf)
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hε] at h1
  linarith

/-- The bad set `H_ε = {x ∈ G_δ : ε tr D²u(x) ≥ 1}` of a `C²` function on a bounded open `G` is
compact. -/
theorem isCompact_badSet {G : Set E} (hGo : IsOpen G) (hGb : Bornology.IsBounded G) {u : E → ℝ}
    (hu2 : ContDiffOn ℝ 2 u G) {δ : ℝ} (hδ : 0 < δ) (ε : ℝ) :
    IsCompact {x : E | δ ≤ infDist x Gᶜ ∧ 1 ≤ ε * (hessianMatrix u x).trace} := by
  have hKG : {x : E | δ ≤ infDist x Gᶜ} ⊆ G := fun x hx => mem_of_le_infDist_compl hδ hx
  have hc : ContinuousOn (fun x => ε * (hessianMatrix u x).trace) {x : E | δ ≤ infDist x Gᶜ} :=
    (continuousOn_const.mul (continuousOn_trace_hessianMatrix hGo hu2)).mono hKG
  have hcl := hc.preimage_isClosed_of_isClosed (isClosed_depthRegion G δ)
    (isClosed_Ici (a := (1 : ℝ)))
  refine (isCompact_depthRegion hGb hδ).of_isClosed_subset ?_ fun x hx => hx.1
  exact hcl

/-! ### The smoothed density `φ_ε` -/

/-- **The smoothed indicator `φ_ε`** ([Le] p. 13): for a compact `H ⊆ G_δ` and `0 < ε ≤ 1`
there is `φ ∈ C^∞` with `ε ≤ φ ≤ 1`, `φ = 1` on `H`, `φ = ε` off a closed `U ⊆ G` with
`|U| ≤ |H| + ε`, and a finite `C^{0,1/2}(G)` norm. -/
theorem exists_smooth_density {G : Set E} (hGb : Bornology.IsBounded G) {δ : ℝ} (hδ : 0 < δ)
    {H : Set E} (hH : IsCompact H) (hHG : H ⊆ {x : E | δ ≤ infDist x Gᶜ}) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, ε ≤ φ x ∧ φ x ≤ 1) ∧ (∀ x ∈ H, φ x = 1) ∧
      (∃ U : Set E, U ⊆ G ∧ IsClosed U ∧ volume.real U ≤ volume.real H + ε ∧
        ∀ x, x ∉ U → φ x = ε) ∧
      ∀ c : ℝ, 0 ≤ c → ∃ K : ℝ≥0, HolderNormLE 0 (1 / 2) G (fun x => c * φ x) K := by
  -- a thickening of `H` of small measure
  have hlim := tendsto_measure_cthickening_of_isCompact (μ := (volume : Measure E)) hH
  have hHfin : volume H < ⊤ := hH.measure_lt_top
  have hlt : volume H < volume H + ENNReal.ofReal ε :=
    ENNReal.lt_add_right hHfin.ne (by simpa using hε)
  obtain ⟨r, hr, hrδ, hrH⟩ : ∃ r : ℝ, 0 < r ∧ r < δ / 2 ∧
      volume (cthickening r H) < volume H + ENNReal.ofReal ε := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), volume (cthickening r H) < volume H + ENNReal.ofReal ε :=
      nhdsWithin_le_nhds (hlim.eventually (gt_mem_nhds hlt))
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 (δ / 2) := Ioo_mem_nhdsGT (by linarith)
    obtain ⟨r, hr1, hr2⟩ := (h1.and h2).exists
    exact ⟨r, hr2.1, hr2.2, hr1⟩
  set U := cthickening r H with hU
  have hUG : U ⊆ G := by
    intro x hx
    have h1 : U ⊆ cthickening (δ / 2) {x : E | δ ≤ infDist x Gᶜ} :=
      (cthickening_mono hrδ.le H).trans (cthickening_subset_of_subset _ hHG)
    exact mem_of_le_infDist_compl (by linarith) (cthickening_depthRegion_subset hGb hδ (h1 hx))
  set χ := smoothCutoff H 0 r with hχ
  have hχd : ContDiff ℝ ∞ χ := contDiff_smoothCutoff hr
  have hχ01 : ∀ x, χ x ∈ Icc 0 1 := smoothCutoff_mem_Icc hr
  have hχc : HasCompactSupport χ := hasCompactSupport_smoothCutoff hH le_rfl hr
  set φ : E → ℝ := fun x => ε + (1 - ε) * χ x with hφ
  have hφb : ∀ x, ε ≤ φ x ∧ φ x ≤ 1 := by
    intro x
    have := hχ01 x
    constructor <;> nlinarith [this.1, this.2]
  refine ⟨φ, contDiff_const.add (contDiff_const.mul hχd), hφb, fun x hx => ?_,
    ⟨U, hUG, isClosed_cthickening, ?_, fun x hx => ?_⟩, ?_⟩
  · have : χ x = 1 :=
      smoothCutoff_eq_one le_rfl hr (by rw [cthickening_zero]; exact subset_closure hx)
    simp [hφ, this]
  · rw [measureReal_def, measureReal_def]
    have hfin : volume H + ENNReal.ofReal ε ≠ ⊤ := (ENNReal.add_lt_top.2 ⟨hHfin, by simp⟩).ne
    calc (volume U).toReal ≤ (volume H + ENNReal.ofReal ε).toReal :=
          ENNReal.toReal_mono hfin hrH.le
      _ = (volume H).toReal + ε := by
          rw [ENNReal.toReal_add hHfin.ne (by simp), ENNReal.toReal_ofReal hε.le]
  · have : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hx (tsupport_smoothCutoff_subset le_rfl hr h)
    simp [hφ, this]
  · -- the Hölder norm of `c φ`
    intro c hc
    obtain ⟨C, hC⟩ := hχd.lipschitzWith_of_hasCompactSupport hχc (by simp)
    have hL : LipschitzWith (Real.toNNReal c * C) fun x => c * φ x := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq, show c * φ x - c * φ y = c * (1 - ε) * (χ x - χ y) by simp only [hφ]; ring,
        abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - ε),
        ← Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ hc, mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc
      calc (1 - ε) * dist (χ x) (χ y) ≤ 1 * dist (χ x) (χ y) :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ ≤ C * dist x y := by rw [one_mul]; exact hC.dist_le_mul x y
    obtain ⟨ρ, hρ⟩ := hGb.subset_closedBall 0
    set D : ℝ≥0 := Real.toNNReal (2 * max ρ 0) with hD
    have hA : ∀ x ∈ G, ∀ y ∈ G, edist x y ≤ D := by
      intro x hx y hy
      rw [edist_dist]
      have h1 := mem_closedBall_zero_iff.1 (hρ hx)
      have h2 := mem_closedBall_zero_iff.1 (hρ hy)
      have : dist x y ≤ 2 * max ρ 0 := by
        rw [dist_eq_norm]
        linarith [norm_sub_le x y, le_max_left ρ 0]
      exact ENNReal.ofReal_le_ofReal this
    have hH12 := (hL.lipschitzOnWith (s := G)).holderOnWith.of_le hA (s := 1 / 2)
      (by norm_num)
    refine ⟨max (Real.toNNReal c) (Real.toNNReal c * C * D ^ ((1 : ℝ≥0) - 1 / 2 : ℝ)),
      Compat.holderNormLE_zero_iff.2 ⟨hL.continuous.continuousOn, fun x _ => ?_,
        hH12.mono_const (le_max_right _ _)⟩⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (hε.le.trans (hφb x).1))]
    calc c * φ x ≤ c * 1 := mul_le_mul_of_nonneg_left (hφb x).2 hc
      _ = (Real.toNNReal c : ℝ) := by rw [mul_one, Real.coe_toNNReal _ hc]
      _ ≤ _ := by exact_mod_cast le_max_left _ _

end MongeAmpere.LinearizedHarnack

end
