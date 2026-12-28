/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Compactness.GraphConvergence
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Convergence of frontiers and of boundary data

The geometric input for passing to the limit in the approximating Dirichlet problems with Savin's
compactness theorem (`BoundaryViscosity.exists_subseq_tendsto_of_detHessian_bounds`, [S] = O. Savin,
JAMS 26 (2013), §2).

* `exists_frontier_segment`: a segment from a point of an open set `K` to a point outside meets
  `∂K`.
* `exists_frontier_near`: if the open sets `K` and `L` (`L` convex) are within `a` and `b` of each
  other, every point of `∂L` is within `a + b` of `∂K` (supporting hyperplane of `L` plus the
  segment argument).
* `dataTendsto_of_frontier`: if `∂D_m → ∂Ω` pointwise-uniformly and `g_m → G` uniformly on a ball
  containing the frontiers, with `G` continuous, then the data `g_m|_{∂D_m}` converge to
  `G|_{∂Ω}` in the sense of [S] Def. 2.3 b) (`BoundaryViscosity.DataTendsto`).
-/

public section

open Set Metric Filter Topology EMetric
open scoped InnerProductSpace ENNReal

namespace MongeAmpere.SmoothApproximation

open MongeAmpere.BoundaryViscosity

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- A segment from `y ∈ K` (`K` open) to `z ∉ K` meets `∂K` at a point `w` that is no farther from
either endpoint than the other endpoint. -/
theorem exists_frontier_segment {K : Set E} (hK : IsOpen K) {y z : E} (hy : y ∈ K)
    (hz : z ∉ K) : ∃ w ∈ frontier K, ‖z - w‖ ≤ ‖z - y‖ ∧ ‖w - y‖ ≤ ‖z - y‖ := by
  set γ : ℝ → E := fun t => y + t • (z - y) with hγ
  have hγc : Continuous γ := by fun_prop
  set T : Set ℝ := Icc 0 1 ∩ γ ⁻¹' Kᶜ with hT
  have hTc : IsCompact T :=
    isCompact_Icc.inter_right (hK.isClosed_compl.preimage hγc)
  have h1 : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, by simpa [hγ] using hz⟩
  obtain ⟨t, ⟨⟨ht0, ht1⟩, htK⟩, htmin⟩ := hTc.exists_isLeast ⟨1, h1⟩
  have htpos : 0 < t := by
    rcases ht0.eq_or_lt with h | h
    · exfalso; apply htK; rw [← h]; simpa [hγ] using hy
    · exact h
  have hcl : γ t ∈ closure K := by
    refine mem_closure_of_tendsto ((hγc.tendsto t).mono_left (nhdsWithin_le_nhds (s := Iio t))) ?_
    filter_upwards [Ioo_mem_nhdsLT htpos] with s hs
    by_contra hsK
    have := htmin ⟨⟨hs.1.le, (hs.2.trans_le ht1).le⟩, hsK⟩
    linarith [hs.2]
  refine ⟨γ t, ⟨hcl, by rw [hK.interior_eq]; exact htK⟩, ?_, ?_⟩
  · have : z - γ t = (1 - t) • (z - y) := by simp only [hγ, sub_smul, one_smul]; abel
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  · have : γ t - y = t • (z - y) := by simp only [hγ]; abel
    rw [this, norm_smul, Real.norm_of_nonneg ht0]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1

/-- **Frontiers of nearby convex sets are near.** Let `K` be open and `L` open and convex, with
every point of `L` within `a` of `K` and every point of `K` within `b > 0` of `L`. Then every
point of `∂L` is within `a + b` of `∂K`. -/
theorem exists_frontier_near {K L : Set E} (hKo : IsOpen K) (hLo : IsOpen L) (hLc : Convex ℝ L)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hLK : ∀ x ∈ L, ∃ y ∈ K, ‖x - y‖ < a)
    (hKL : ∀ x ∈ K, ∃ y ∈ L, ‖x - y‖ < b) :
    ∀ z ∈ frontier L, ∃ w ∈ frontier K, ‖z - w‖ ≤ a + b := by
  intro z hz
  have hzL : z ∉ L := by
    have := hz.2; rwa [hLo.interior_eq] at this
  by_cases hzK : z ∈ K
  · -- supporting hyperplane of `L` at `z`
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hLc hLo hzL
    set v : E := (InnerProductSpace.toDual ℝ E).symm f with hv
    have hfv : ∀ x, f x = ⟪v, x⟫_ℝ := fun x => by
      rw [hv, InnerProductSpace.toDual_symm_apply]
    obtain ⟨x₀, hx₀⟩ : L.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      have := hz.1; rw [h, closure_empty] at this; exact this
    have hv0 : v ≠ 0 := by
      intro h0
      have := hf x₀ hx₀
      rw [hfv, hfv, h0, inner_zero_left, inner_zero_left] at this
      exact lt_irrefl _ this
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    set q : E := z + (b / ‖v‖) • v with hq
    have hfq : f q = f z + b * ‖v‖ := by
      rw [hfv, hfv, hq, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    have hqK : q ∉ K := by
      intro hqK
      obtain ⟨y, hyL, hqy⟩ := hKL q hqK
      have h1 := hf y hyL
      have h2 : f q - f y ≤ ‖v‖ * ‖q - y‖ := by
        rw [hfv, hfv, ← inner_sub_right]; exact real_inner_le_norm _ _
      have h3 : ‖v‖ * ‖q - y‖ < ‖v‖ * b := mul_lt_mul_of_pos_left hqy hvn
      linarith
    obtain ⟨w, hw, -, hwz⟩ := exists_frontier_segment hKo hzK hqK
    refine ⟨w, hw, ?_⟩
    have hqz : ‖q - z‖ = b := by
      rw [hq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hvn.ne']
    rw [norm_sub_rev]; linarith
  · obtain ⟨x, hxL, hzx⟩ := Metric.mem_closure_iff.1 hz.1 b hb
    obtain ⟨y, hyK, hxy⟩ := hLK x hxL
    obtain ⟨w, hw, hzw, -⟩ := exists_frontier_segment hKo hyK hzK
    refine ⟨w, hw, hzw.trans ?_⟩
    calc ‖z - y‖ = ‖(z - x) + (x - y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z - x‖ + ‖x - y‖ := norm_add_le _ _
      _ ≤ a + b := by rw [← dist_eq_norm]; linarith

/-- The Hausdorff edistance of two sets that are pointwise within `r` of each other is at most
`r`. -/
theorem hausdorffEDist_le_ofReal {A B : Set E} {r : ℝ} (h1 : ∀ x ∈ A, ∃ y ∈ B, ‖x - y‖ ≤ r)
    (h2 : ∀ y ∈ B, ∃ x ∈ A, ‖y - x‖ ≤ r) : hausdorffEDist A B ≤ ENNReal.ofReal r := by
  refine hausdorffEDist_le_of_mem_edist (fun x hx => ?_) (fun y hy => ?_)
  · obtain ⟨y, hy, hxy⟩ := h1 x hx
    exact ⟨y, hy, by rw [edist_dist, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal hxy⟩
  · obtain ⟨x, hx, hyx⟩ := h2 y hy
    exact ⟨x, hx, by rw [edist_dist, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal hyx⟩

/-- `Tendsto f (𝓝 0)` in `ℝ≥0∞` from real bounds: if for every real `ε > 0`, eventually
`f m ≤ ofReal ε`. -/
theorem tendsto_zero_of_forall_ofReal {f : ℕ → ℝ≥0∞}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, f m ≤ ENNReal.ofReal ε) :
    Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Eventually.of_forall fun _ => le_top
  · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    filter_upwards [h _ hpos] with m hm
    rwa [ENNReal.ofReal_toReal hεt] at hm

private theorem edist_pair_le {z w : E} {s t r : ℝ} (hzw : ‖z - w‖ ≤ r) (hst : |s - t| ≤ r) :
    edist ((z, s) : E × ℝ) (w, t) ≤ ENNReal.ofReal r := by
  rw [Prod.edist_eq]
  refine max_le ?_ ?_
  · rw [edist_dist, dist_eq_norm]; exact ENNReal.ofReal_le_ofReal hzw
  · rw [edist_dist, Real.dist_eq]; exact ENNReal.ofReal_le_ofReal hst

/-- One side of the data estimate: a point `(z, s)` of the data graph of `g` over `∂A` is close
to a point of the data graph of `h` over `∂B` when `z` is close to `w ∈ ∂B` and `h w ≤ g z + c`. -/
private theorem exists_dataGraph_near {A B : Set E} {g h : E → ℝ} {r : ℝ}
    (hr : ∀ z ∈ frontier A, ∃ w ∈ frontier B, ‖z - w‖ ≤ r ∧ h w - g z ≤ r) (hr0 : 0 ≤ r) :
    ∀ p ∈ dataGraph A (fun z => (g z : EReal)), ∃ q ∈ dataGraph B (fun z => (h z : EReal)),
      edist p q ≤ ENNReal.ofReal r := by
  rintro ⟨z, s⟩ ⟨hz, hzs⟩
  have hzs' : g z ≤ s := by simpa using hzs
  obtain ⟨w, hw, hzw, hgw⟩ := hr z hz
  refine ⟨(w, max s (h w)), ⟨hw, by simp⟩, edist_pair_le hzw ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (by linarith [le_max_left s (h w)])]
  rcases le_total s (h w) with hsw | hsw
  · rw [max_eq_right hsw]; linarith
  · rw [max_eq_left hsw]; linarith

/-- **Convergence of boundary data** ([S] Def. 2.3 b)). Let the frontiers of `D_m` and `Ω` lie in
`B̄_R`, each point of one be within `a_m` of the other, `|g_m - G| ≤ c_m` on `B̄_R`, `G`
continuous on `B̄_R`, and `a_m, c_m → 0`. Then `g_m|_{∂D_m} → G|_{∂Ω}`. -/
theorem dataTendsto_of_frontier {D : ℕ → Set E} {Ω : Set E} {g : ℕ → E → ℝ} {G : E → ℝ}
    {R : ℝ} {a c : ℕ → ℝ} (hG : ContinuousOn G (closedBall 0 R))
    (hDR : ∀ m, frontier (D m) ⊆ closedBall 0 R) (hΩR : frontier Ω ⊆ closedBall 0 R)
    (h1 : ∀ m, ∀ z ∈ frontier (D m), ∃ w ∈ frontier Ω, ‖z - w‖ ≤ a m)
    (h2 : ∀ m, ∀ w ∈ frontier Ω, ∃ z ∈ frontier (D m), ‖w - z‖ ≤ a m)
    (hg : ∀ m, ∀ z ∈ closedBall (0 : E) R, |g m z - G z| ≤ c m)
    (ha : Tendsto a atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 0)) :
    DataTendsto D (fun m z => (g m z : EReal)) Ω (fun z => (G z : EReal)) := by
  refine tendsto_zero_of_forall_ofReal fun ε hε => ?_
  obtain ⟨δ, hδ, hδG⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous hG) (ε / 2) (by positivity)
  have hae : ∀ᶠ m in atTop, a m < min δ ε := ha.eventually (gt_mem_nhds (lt_min hδ hε))
  have hce : ∀ᶠ m in atTop, c m < ε / 2 := hc.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hae, hce] with m ham hcm
  have ham1 : a m < δ := ham.trans_le (min_le_left _ _)
  have ham2 : a m < ε := ham.trans_le (min_le_right _ _)
  have hG' : ∀ z ∈ frontier (D m), ∀ w ∈ frontier Ω, ‖z - w‖ ≤ a m →
      |G w - G z| < ε / 2 := by
    intro z hz w hw hzw
    have := hδG w (hΩR hw) z (hDR m hz) (by rw [dist_eq_norm, norm_sub_rev]; linarith)
    rwa [Real.dist_eq] at this
  refine hausdorffEDist_le_of_mem_edist ?_ ?_
  · refine exists_dataGraph_near (fun z hz => ?_) hε.le
    obtain ⟨w, hw, hzw⟩ := h1 m z hz
    refine ⟨w, hw, hzw.trans ham2.le, ?_⟩
    have := hG' z hz w hw hzw
    have := hg m z (hDR m hz)
    have := abs_le.1 this; have := abs_lt.1 ‹|G w - G z| < ε / 2›
    linarith
  · refine exists_dataGraph_near (fun w hw => ?_) hε.le
    obtain ⟨z, hz, hwz⟩ := h2 m w hw
    refine ⟨z, hz, hwz.trans ham2.le, ?_⟩
    have := hG' z hz w hw (by rwa [norm_sub_rev])
    have := hg m z (hDR m hz)
    have := abs_le.1 this; have := abs_lt.1 ‹|G w - G z| < ε / 2›
    linarith

end MongeAmpere.SmoothApproximation

end
