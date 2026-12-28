/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.SmoothApprox.FrontierConvergence
public import MongeAmpere.Boundary.SmoothApprox.HalfDomainApproximantSolutions
public import MongeAmpere.Dirichlet.Smooth.Domain.SmoothRamp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Savin's boundary data of Thm 6.4 and smooth approximating data

Source ([S] = O. Savin, JAMS 26 (2013), arXiv 1101.5436, Thm 6.4). [S] Thm 6.4 prescribes (Def. 2.5)

  `u = p` on `{p < 1} ∩ ∂Ω ∩ {x_n = 0}`,  `u = 1` on the rest of `∂Ω`.

For `p = |x'|²/2` (`faceQuad`; the general `p` is reduced to it by a linear map, see
`Boundary/Pogorelov/HalfDomainLinearChange.lean`) this is `savinData e x = min(1, |x'|²/2)` if
`x_n = 0`, `1` otherwise.

The data `savinData` is discontinuous across the edge of the face, so `dataTendsto_of_frontier`
(continuous limit data) does not apply, and `capData` (which is `|x'|²/2 < 1` also on the curved
part of `∂Ω` near the face) has a *different* Def. 2.5 envelope. We use instead the smooth data

  `approxData j η e x = χ(x_n/η) capRamp_j(x) + (1 - χ(x_n/η))`,

with `χ = 1` on `x_n ≤ η`, `χ = 0` on `x_n ≥ 2η`, and `capRamp_j = q - smoothRamp(j(q - 1))/j`
(`q = |x'|²/2`; `= q` where `q ≤ 1`, in `[1, 1 + 1/j]` where `q ≥ 1`), and prove the data
convergence `dataTendsto_savin` ([S] Def. 2.3 b)) when `η → 0`, `j → ∞` and the frontiers
converge with rate `a ≤ η`. The only geometric input is `exists_face_near`: boundary points of
`Ω` with small `x_n` are close to the flat part `∂Ω ∩ {x_n = 0}` (compactness of `∂Ω`).
-/

public section

open Set Metric Filter Topology EMetric
open scoped InnerProductSpace ContDiff ENNReal

namespace MongeAmpere.HalfDomainViscosity

open MongeAmpere MongeAmpere.BoundaryViscosity MongeAmpere.HalfDomainPogorelov MongeAmpere.SmoothApproximation

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Savin's data -/

/-- **[S] Thm 6.4's data for `p = |x'|²/2`**: `min(1, |x'|²/2)` on the plane `x_n = 0`, `1` off
it (on `∂Ω` with `Ω ⊆ {x_n > 0}` the plane part is the flat face). -/
@[expose] noncomputable def savinData (e x : E) : ℝ :=
  if ⟪x, e⟫_ℝ = 0 then min 1 (faceQuad e x) else 1

theorem savinData_of_eq_zero {e x : E} (h : ⟪x, e⟫_ℝ = 0) :
    savinData e x = min 1 (faceQuad e x) := by unfold savinData; simp [h]

theorem savinData_of_ne_zero {e x : E} (h : ⟪x, e⟫_ℝ ≠ 0) : savinData e x = 1 := by
    unfold savinData; simp [h]

theorem savinData_le_one (e x : E) : savinData e x ≤ 1 := by
  unfold savinData
  split_ifs
  · exact min_le_left _ _
  · exact le_rfl

theorem savinData_nonneg {e : E} (he : ‖e‖ = 1) (x : E) : 0 ≤ savinData e x := by
  unfold savinData
  split_ifs
  · exact le_min zero_le_one (faceQuad_nonneg he x)
  · exact zero_le_one

/-! ### The smooth approximating data -/

/-- `q - smoothRamp(j (q - 1)) / j` with `q = |x'|²/2`. -/
@[expose] noncomputable def capRamp (j : ℝ) (e x : E) : ℝ :=
  faceQuad e x - smoothRamp (j * (faceQuad e x - 1)) / j

/-- The cutoff `χ(x_n / η)`, `= 1` for `x_n ≤ η`, `= 0` for `x_n ≥ 2η`. -/
@[expose] noncomputable def cutoff (η : ℝ) (e x : E) : ℝ :=
  Real.smoothTransition (2 - ⟪x, e⟫_ℝ / η)

/-- The smooth approximating data `χ capRamp_j + (1 - χ)`. -/
@[expose] noncomputable def approxData (j η : ℝ) (e x : E) : ℝ :=
  cutoff η e x * capRamp j e x + (1 - cutoff η e x)

private theorem smoothRamp_le_self {s : ℝ} (hs : 0 ≤ s) : smoothRamp s ≤ s := by
  have := monotone_sub_smoothRamp hs
  simp only [smoothRamp_zero, sub_zero] at this
  linarith

theorem capRamp_of_le {j : ℝ} (hj : 0 < j) {e x : E} (h : faceQuad e x ≤ 1) :
    capRamp j e x = faceQuad e x := by
  have : j * (faceQuad e x - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hj.le (by linarith)
  rw [capRamp, smoothRamp_of_nonpos this, zero_div, sub_zero]

theorem min_le_capRamp {j : ℝ} (hj : 0 < j) (e x : E) :
    min 1 (faceQuad e x) ≤ capRamp j e x := by
  rcases le_total (faceQuad e x) 1 with h | h
  · rw [capRamp_of_le hj h]; exact min_le_right _ _
  · have hs : 0 ≤ j * (faceQuad e x - 1) := mul_nonneg hj.le (by linarith)
    have h1 := smoothRamp_le_self hs
    have h2 : smoothRamp (j * (faceQuad e x - 1)) / j ≤ faceQuad e x - 1 := by
      rw [div_le_iff₀ hj]; linarith
    rw [capRamp]
    linarith [min_le_left 1 (faceQuad e x)]

theorem capRamp_le {j : ℝ} (hj : 0 < j) (e x : E) :
    capRamp j e x ≤ min 1 (faceQuad e x) + 1 / j := by
  have hj1 : 0 < 1 / j := by positivity
  rcases le_total (faceQuad e x) 1 with h | h
  · rw [capRamp_of_le hj h, min_eq_right h]; linarith
  · rw [min_eq_left h]
    have h1 := sub_le_smoothRamp (j * (faceQuad e x - 1))
    have h2 := smoothRamp_nonneg 1
    have h3 : faceQuad e x - 1 - 1 / j ≤ smoothRamp (j * (faceQuad e x - 1)) / j := by
      rw [le_div_iff₀ hj]
      have : (faceQuad e x - 1 - 1 / j) * j = j * (faceQuad e x - 1) - 1 := by
        rw [sub_mul, one_div, inv_mul_cancel₀ hj.ne']; ring
      rw [this]; linarith
    rw [capRamp]
    linarith

theorem cutoff_nonneg (η : ℝ) (e x : E) : 0 ≤ cutoff η e x := Real.smoothTransition.nonneg _

theorem cutoff_le_one (η : ℝ) (e x : E) : cutoff η e x ≤ 1 := Real.smoothTransition.le_one _

theorem cutoff_eq_one {η : ℝ} (hη : 0 < η) {e x : E} (h : ⟪x, e⟫_ℝ ≤ η) : cutoff η e x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : ⟪x, e⟫_ℝ / η ≤ 1 := by rw [div_le_one hη]; exact h
  linarith

theorem cutoff_eq_zero {η : ℝ} (hη : 0 < η) {e x : E} (h : 2 * η ≤ ⟪x, e⟫_ℝ) :
    cutoff η e x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ ⟪x, e⟫_ℝ / η := by rw [le_div_iff₀ hη]; exact h
  linarith

theorem contDiff_approxData (j η : ℝ) (e : E) : ContDiff ℝ ∞ (approxData j η e) := by
  have hq := contDiff_faceQuad e
  have hc : ContDiff ℝ ∞ (cutoff η e) := by
    have h : cutoff η e = fun x => Real.smoothTransition (2 - ⟪x, e⟫_ℝ / η) := rfl
    rw [h]
    have hi : ContDiff ℝ ∞ fun x : E => ⟪x, e⟫_ℝ :=
      contDiff_inner.comp (contDiff_id.prodMk contDiff_const)
    exact Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (hi.div_const η))
  have hr : ContDiff ℝ ∞ (capRamp j e) := by
    have h : capRamp j e = fun x => faceQuad e x - smoothRamp (j * (faceQuad e x - 1)) / j := rfl
    rw [h]
    exact hq.sub
      ((contDiff_smoothRamp.comp (contDiff_const.mul (hq.sub contDiff_const))).div_const j)
  have h : approxData j η e = fun x => cutoff η e x * capRamp j e x + (1 - cutoff η e x) := rfl
  rw [h]
  exact (hc.mul hr).add (contDiff_const.sub hc)

theorem approxData_eq_capRamp {j η : ℝ} (hη : 0 < η) {e x : E} (h : ⟪x, e⟫_ℝ ≤ η) :
    approxData j η e x = capRamp j e x := by
  rw [approxData, cutoff_eq_one hη h]; ring

theorem approxData_eq_one {j η : ℝ} (hη : 0 < η) {e x : E} (h : 2 * η ≤ ⟪x, e⟫_ℝ) :
    approxData j η e x = 1 := by
  rw [approxData, cutoff_eq_zero hη h]; ring

theorem min_le_approxData {j : ℝ} (hj : 0 < j) (η : ℝ) (e x : E) :
    min 1 (faceQuad e x) ≤ approxData j η e x := by
  have hc0 := cutoff_nonneg η e x
  have hc1 := cutoff_le_one η e x
  have h1 := mul_le_mul_of_nonneg_left (min_le_capRamp hj e x) hc0
  have h2 := mul_le_mul_of_nonneg_left (min_le_left 1 (faceQuad e x)) (sub_nonneg.2 hc1)
  rw [approxData]
  nlinarith

theorem approxData_le {j : ℝ} (hj : 0 < j) (η : ℝ) (e x : E) :
    approxData j η e x ≤ 1 + 1 / j := by
  have hc0 := cutoff_nonneg η e x
  have hc1 := cutoff_le_one η e x
  have hj1 : 0 < 1 / j := by positivity
  have hr : capRamp j e x ≤ 1 + 1 / j :=
    (capRamp_le hj e x).trans (by linarith [min_le_left 1 (faceQuad e x)])
  have h1 := mul_le_mul_of_nonneg_left hr hc0
  have h2 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 1 + 1 / j by linarith) (sub_nonneg.2 hc1)
  rw [approxData]
  nlinarith

theorem approxData_le_two {j : ℝ} (hj : 1 ≤ j) (η : ℝ) (e x : E) : approxData j η e x ≤ 2 := by
  have h := approxData_le (by linarith : (0 : ℝ) < j) η e x
  have : 1 / j ≤ 1 := by rw [div_le_one (by linarith)]; exact hj
  linarith

theorem approxData_le_of_le {j η : ℝ} (hj : 0 < j) (hη : 0 < η) {e x : E} (h : ⟪x, e⟫_ℝ ≤ η) :
    approxData j η e x ≤ min 1 (faceQuad e x) + 1 / j := by
  rw [approxData_eq_capRamp hη h]; exact capRamp_le hj e x

/-! ### Elementary estimates -/

/-- `|q(a) - q(b)| ≤ |a - b| (|a| + |b|)` for `q = |x'|²/2`. -/
theorem abs_faceQuad_sub_le {e : E} (he : ‖e‖ = 1) (a b : E) :
    |faceQuad e a - faceQuad e b| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
  have h1 : ‖a‖ ^ 2 - ‖b‖ ^ 2 = ⟪a - b, a + b⟫_ℝ := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm b a]
    ring
  have h2 : ⟪a, e⟫_ℝ ^ 2 - ⟪b, e⟫_ℝ ^ 2 = ⟪a - b, e⟫_ℝ * ⟪a + b, e⟫_ℝ := by
    rw [inner_sub_left, inner_add_left]; ring
  have key : faceQuad e a - faceQuad e b =
      (⟪a - b, a + b⟫_ℝ - ⟪a - b, e⟫_ℝ * ⟪a + b, e⟫_ℝ) / 2 := by
    rw [faceQuad_def, faceQuad_def, ← h1, ← h2]; ring
  have hab : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have hA : |⟪a - b, a + b⟫_ℝ| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hab (norm_nonneg _))
  have hB : |⟪a - b, e⟫_ℝ * ⟪a + b, e⟫_ℝ| ≤ ‖a - b‖ * (‖a‖ + ‖b‖) := by
    rw [abs_mul]
    have e1 := abs_real_inner_le_norm (a - b) e
    have e2 := abs_real_inner_le_norm (a + b) e
    rw [he, mul_one] at e1 e2
    exact mul_le_mul e1 (e2.trans hab) (abs_nonneg _) (norm_nonneg _)
  rw [key, abs_div, abs_two, div_le_iff₀ two_pos]
  linarith [abs_sub (⟪a - b, a + b⟫_ℝ) (⟪a - b, e⟫_ℝ * ⟪a + b, e⟫_ℝ)]

theorem min_one_le_add (a b : ℝ) : min 1 a ≤ min 1 b + |a - b| := by
  rcases le_total 1 b with h | h
  · rw [min_eq_left h]; linarith [min_le_left 1 a, abs_nonneg (a - b)]
  · rw [min_eq_right h]; linarith [min_le_right 1 a, le_abs_self (a - b)]

/-- **Boundary points with small `x_n` are near the flat face** (compactness of `∂Ω`). -/
theorem exists_face_near {e : E} {Ω : Set E} (hb : Bornology.IsBounded Ω)
    (hpos : ∀ x ∈ frontier Ω, 0 ≤ ⟪x, e⟫_ℝ) (h0 : (0 : E) ∈ frontier Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ w ∈ frontier Ω, ⟪w, e⟫_ℝ < σ →
      ∃ w' ∈ frontier Ω, ⟪w', e⟫_ℝ = 0 ∧ ‖w - w'‖ < ε := by
  set F : Set E := frontier Ω ∩ {x | ⟪x, e⟫_ℝ = 0} with hF
  have hF0 : (0 : E) ∈ F := ⟨h0, by simp⟩
  have hcpt : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  set K : Set E := frontier Ω ∩ {x | ε ≤ infDist x F} with hK
  have hKc : IsClosed K :=
    isClosed_frontier.inter (isClosed_le continuous_const (continuous_infDist_pt F))
  have hKk : IsCompact K := hcpt.of_isClosed_subset hKc inter_subset_left
  have hnear : ∀ w ∈ frontier Ω, w ∉ K →
      ∃ w' ∈ frontier Ω, ⟪w', e⟫_ℝ = 0 ∧ ‖w - w'‖ < ε := by
    intro w hw hwK
    have hlt : infDist w F < ε := by
      by_contra hc
      exact hwK ⟨hw, not_lt.1 hc⟩
    obtain ⟨w', hw'F, hd⟩ := (Metric.infDist_lt_iff ⟨0, hF0⟩).1 hlt
    exact ⟨w', hw'F.1, hw'F.2, by rwa [← dist_eq_norm]⟩
  by_cases hKe : K.Nonempty
  · have hcont : Continuous fun x : E => ⟪x, e⟫_ℝ := continuous_id.inner continuous_const
    obtain ⟨w₀, hw₀K, hmin⟩ := hKk.exists_isMinOn hKe hcont.continuousOn
    refine ⟨⟪w₀, e⟫_ℝ, lt_of_le_of_ne (hpos w₀ hw₀K.1) fun h => ?_, fun w hw hlt => ?_⟩
    · have hw₀F : w₀ ∈ F := ⟨hw₀K.1, h.symm⟩
      have := hw₀K.2
      simp only [mem_ofPred_eq, Metric.infDist_zero_of_mem hw₀F] at this
      linarith
    · refine hnear w hw fun hwK => ?_
      have := hmin hwK
      simp only [mem_ofPred_eq] at this
      linarith
  · exact ⟨1, one_pos, fun w hw _ => hnear w hw fun hwK => hKe ⟨w, hwK⟩⟩

private theorem edist_pair_le' {z w : E} {s t r : ℝ} (hzw : ‖z - w‖ ≤ r) (hst : |s - t| ≤ r) :
    edist ((z, s) : E × ℝ) (w, t) ≤ ENNReal.ofReal r := by
  rw [Prod.edist_eq]
  refine max_le ?_ ?_
  · rw [edist_dist, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal hzw
  · rw [edist_dist, Real.dist_eq]; exact ENNReal.ofReal_le_ofReal hst

/-- A point of the data graph of `g` over `∂A` is close to the data graph of `h` over `∂B` when
each `z ∈ ∂A` has some `w ∈ ∂B` with `|z - w| ≤ r` and `h w ≤ g z + r`. -/
private theorem exists_dataGraph_near' {A B : Set E} {g h : E → ℝ} {r : ℝ}
    (hr : ∀ z ∈ frontier A, ∃ w ∈ frontier B, ‖z - w‖ ≤ r ∧ h w - g z ≤ r) (hr0 : 0 ≤ r) :
    ∀ p ∈ dataGraph A (fun z => (g z : EReal)), ∃ q ∈ dataGraph B (fun z => (h z : EReal)),
      edist p q ≤ ENNReal.ofReal r := by
  rintro ⟨z, s⟩ ⟨hz, hzs⟩
  have hzs' : g z ≤ s := by simpa using hzs
  obtain ⟨w, hw, hzw, hgw⟩ := hr z hz
  refine ⟨(w, max s (h w)), ⟨hw, by simp⟩, edist_pair_le' hzw ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (by linarith [le_max_left s (h w)])]
  rcases le_total s (h w) with hsw | hsw
  · rw [max_eq_right hsw]; linarith
  · rw [max_eq_left hsw]; linarith

/-- **Convergence of the approximating data to Savin's data** ([S] Def. 2.3 b)). Let `∂D_m` and
`∂Ω` lie in `B̄_R` and be within `a_m` of each other, `∂Ω ⊆ {x_n ≥ 0}`, `0 ∈ ∂Ω`, and let
`0 ≤ a_m ≤ η_m → 0`, `j_m ≥ 1`, `1/j_m → 0`. Then `approxData j_m η_m → savinData`. -/
theorem dataTendsto_savin {e : E} (he : ‖e‖ = 1) {D : ℕ → Set E} {Ω : Set E} {R : ℝ}
    {a η j : ℕ → ℝ} (hΩb : Bornology.IsBounded Ω) (hpos : ∀ x ∈ frontier Ω, 0 ≤ ⟪x, e⟫_ℝ)
    (h0 : (0 : E) ∈ frontier Ω) (hDR : ∀ m, frontier (D m) ⊆ closedBall 0 R)
    (hΩR : frontier Ω ⊆ closedBall 0 R)
    (h1 : ∀ m, ∀ z ∈ frontier (D m), ∃ w ∈ frontier Ω, ‖z - w‖ ≤ a m)
    (h2 : ∀ m, ∀ w ∈ frontier Ω, ∃ z ∈ frontier (D m), ‖w - z‖ ≤ a m)
    (hη : ∀ m, 0 < η m) (haη : ∀ m, a m ≤ η m) (hj : ∀ m, 1 ≤ j m)
    (hηt : Tendsto η atTop (𝓝 0)) (hjt : Tendsto (fun m => 1 / j m) atTop (𝓝 0)) :
    DataTendsto D (fun m x => (approxData (j m) (η m) e x : EReal)) Ω
      (fun x => (savinData e x : EReal)) := by
  have hR : 0 ≤ R := by
    have := hΩR h0; rw [mem_closedBall, dist_self] at this; exact this
  refine tendsto_zero_of_forall_ofReal fun ε hε => ?_
  set L : ℝ := 2 * R + 1 with hL
  have hL1 : 1 ≤ L := by linarith
  set ε' : ℝ := ε / (2 * L) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hε'L : 2 * ε' * L = ε := by rw [hε']; field_simp
  have hε'e : 2 * ε' ≤ ε := by nlinarith
  obtain ⟨σ, hσ, hσF⟩ := exists_face_near hΩb hpos h0 hε'0
  have hmin : 0 < min (σ / 3) ε' := lt_min (by positivity) hε'0
  filter_upwards [hηt.eventually (gt_mem_nhds hmin), hjt.eventually (gt_mem_nhds (half_pos hε))]
    with m hm hjm
  have hjpos : 0 < j m := by linarith [hj m]
  have hησ : η m < σ / 3 := hm.trans_le (min_le_left _ _)
  have hηε : η m < ε' := hm.trans_le (min_le_right _ _)
  have hao : a m < ε' := (haη m).trans_lt hηε
  -- Lipschitz bound of `q` on `B̄_R`
  have hlip : ∀ z ∈ frontier (D m), ∀ w ∈ frontier Ω,
      |faceQuad e z - faceQuad e w| ≤ ‖z - w‖ * L := by
    intro z hz w hw
    have hz' := hDR m hz; have hw' := hΩR hw
    rw [mem_closedBall, dist_zero_right] at hz' hw'
    refine (abs_faceQuad_sub_le he z w).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    linarith
  have hinner : ∀ x y : E, ⟪x, e⟫_ℝ ≤ ⟪y, e⟫_ℝ + ‖x - y‖ := by
    intro x y
    have h := abs_real_inner_le_norm (x - y) e
    rw [he, mul_one, inner_sub_left] at h
    linarith [le_abs_self (⟪x, e⟫_ℝ - ⟪y, e⟫_ℝ)]
  refine hausdorffEDist_le_of_mem_edist ?_ ?_
  · refine exists_dataGraph_near' (fun z hz => ?_) hε.le
    obtain ⟨w₁, hw₁, hzw₁⟩ := h1 m z hz
    by_cases hz2 : 2 * η m ≤ ⟪z, e⟫_ℝ
    · refine ⟨w₁, hw₁, by linarith, ?_⟩
      rw [approxData_eq_one (hη m) hz2]
      linarith [savinData_le_one e w₁]
    · push Not at hz2
      have hw₁σ : ⟪w₁, e⟫_ℝ < σ := by
        have := hinner w₁ z
        rw [norm_sub_rev] at this
        linarith [haη m]
      obtain ⟨w', hw', hw'0, hw'd⟩ := hσF w₁ hw₁ hw₁σ
      have hzw' : ‖z - w'‖ ≤ 2 * ε' := by
        calc ‖z - w'‖ = ‖(z - w₁) + (w₁ - w')‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖z - w₁‖ + ‖w₁ - w'‖ := norm_add_le _ _
          _ ≤ 2 * ε' := by linarith
      refine ⟨w', hw', hzw'.trans hε'e, ?_⟩
      rw [savinData_of_eq_zero hw'0]
      have hl := hlip z hz w' hw'
      have hm1 := min_one_le_add (faceQuad e w') (faceQuad e z)
      have hm2 := min_le_approxData hjpos (η m) e z
      rw [abs_sub_comm] at hm1
      have : ‖z - w'‖ * L ≤ 2 * ε' * L := mul_le_mul_of_nonneg_right hzw' (by linarith)
      linarith
  · refine exists_dataGraph_near' (fun w hw => ?_) hε.le
    obtain ⟨z, hz, hwz⟩ := h2 m w hw
    refine ⟨z, hz, by linarith, ?_⟩
    by_cases hw0 : ⟪w, e⟫_ℝ = 0
    · have hzη : ⟪z, e⟫_ℝ ≤ η m := by
        have := hinner z w
        rw [norm_sub_rev] at this
        linarith [haη m]
      rw [savinData_of_eq_zero hw0]
      have hle := approxData_le_of_le hjpos (hη m) hzη
      have hl := hlip z hz w hw
      have hm1 := min_one_le_add (faceQuad e z) (faceQuad e w)
      have : ‖z - w‖ * L ≤ ε' * L := by
        rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have : ε' * L = ε / 2 := by rw [hε']; field_simp
      linarith
    · rw [savinData_of_ne_zero hw0]
      have := approxData_le hjpos (η m) e z
      linarith

end MongeAmpere.HalfDomainViscosity

end
