/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import MongeAmpere.Basic.DerivativeLimit
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Compactness in `C^{2,α}` (closedness step of the continuity method)

Generic limit lemmas for sequences with a common `C^{2,α}(U)` bound, used for the closedness of
the continuity set (`Dirichlet/Smooth/Continuity/Closedness.lean`) and for the Newton iteration of
the openness step.

* `exists_subseq_tendstoUniformlyOn`: Arzelà–Ascoli for uniformly bounded, uniformly Lipschitz
  real functions on a compact subset of a metric space (from
  `BoundedContinuousFunction.arzela_ascoli`).
* `abs_sub_le_of_hasC2AlphaBound`: a `C^{2,α}(U)` bound on convex `U` gives sup and Lipschitz
  bounds on `closure U`.
* `tendsto_fderiv_of_hasC2AlphaBound`: local uniform convergence of first and second derivatives
  (two applications of `tendstoUniformlyOn_fderiv_of_equicontinuous`).
* `exists_limit_of_hasC2AlphaBound`: a subsequence converges uniformly on `closure U`, with
  pointwise convergence of `Du_k`, `D²u_k` in `U`; the limit keeps the `C^{2,α}(U)` bound.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology BoundedContinuousFunction

theorem exists_subseq_tendstoUniformlyOn_of_isCompact {X : Type*} [MetricSpace X] {s : Set X}
    (hs : IsCompact s) {f : ℕ → X → ℝ} {M L : ℝ} (hc : ∀ k, ContinuousOn (f k) s)
    (hM : ∀ k, ∀ x ∈ s, |f k x| ≤ M)
    (hL : ∀ k, ∀ x ∈ s, ∀ y ∈ s, |f k x - f k y| ≤ L * dist x y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : X → ℝ,
      TendstoUniformlyOn (fun k => f (φ k)) v atTop s := by
  have : CompactSpace s := isCompact_iff_compactSpace.1 hs
  let F : ℕ → s →ᵇ ℝ := fun k =>
    BoundedContinuousFunction.mkOfCompact ⟨s.domRestrict (f k), (hc k).domRestrict⟩
  have hF : ∀ k (x : s), F k x = f k x := fun _ _ => rfl
  have hcpt : IsCompact (closure (range F)) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc (range F)
      ?_ ?_
    · rintro _ x ⟨k, rfl⟩
      rw [hF]
      exact abs_le.1 (hM k x x.2)
    · refine Metric.equicontinuous_of_continuity_modulus (fun r => |L| * r) ?_ _ ?_
      · have : Tendsto (fun r : ℝ => |L| * r) (𝓝 0) (𝓝 (|L| * 0)) :=
          tendsto_const_nhds.mul tendsto_id
        simpa using this
      · rintro x y ⟨_, k, rfl⟩
        change dist (F k x) (F k y) ≤ |L| * dist x y
        rw [hF, hF, Real.dist_eq]
        refine (hL k x x.2 y y.2).trans ?_
        exact mul_le_mul_of_nonneg_right (le_abs_self L) dist_nonneg
  obtain ⟨G, -, φ, hφ, hlim⟩ := hcpt.tendsto_subseq (x := F)
    (fun k => subset_closure (mem_range_self k))
  classical
  refine ⟨φ, hφ, fun x => if h : x ∈ s then G ⟨x, h⟩ else 0, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.1 hlim) ε hε] with k hk x hx
  simp only [hx, dite_true]
  rw [dist_comm]
  have := BoundedContinuousFunction.dist_coe_le_dist (f := F (φ k)) (g := G) ⟨x, hx⟩
  rw [hF] at this
  exact lt_of_le_of_lt this hk


/-- `Tendsto.norm` for second derivatives on Euclidean space (explicit type: instance search
for the norm topology of the iterated operator space otherwise times out). -/
theorem tendsto_norm_bilin {n : ℕ} {ι : Type*} {l : Filter ι}
    {f : ι → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {a : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (h : Tendsto f l (𝓝 a)) : Tendsto (fun k => ‖f k‖) l (𝓝 ‖a‖) :=
  Filter.Tendsto.norm (E := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) h

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- A `C^{2,α}(U)` bound on a convex `U` gives a Lipschitz bound and a sup bound on `closure U`. -/
theorem abs_sub_le_of_hasC2AlphaBound {U : Set E} (hUc : Convex ℝ U) {w : E → ℝ} {α K : ℝ}
    (hw : MongeAmpere.HasC2AlphaBound U w α K) (hwc : ContinuousOn w (closure U)) :
    ∀ x ∈ closure U, ∀ y ∈ closure U, |w x| ≤ K ∧ |w x - w y| ≤ K * dist x y := by
  obtain ⟨hUo, hw2, hb⟩ := hw
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ w x := fun x hx =>
    (hw2.contDiffAt (hUo.mem_nhds hx)).differentiableAt (by norm_num)
  have hin : ∀ x ∈ U, ∀ y ∈ U, |w x| ≤ K ∧ |w x - w y| ≤ K * dist x y := by
    intro x hx y hy
    refine ⟨(hb x hx y hy).1, ?_⟩
    have h := hUc.norm_image_sub_le_of_norm_fderiv_le hdiff (fun z hz => (hb z hz z hz).2.1)
      hy hx
    rw [Real.norm_eq_abs, ← dist_eq_norm] at h
    exact h
  -- pass to the closure
  set T : Set (E × E) := (closure U ×ˢ closure U) ∩
    (fun p : E × E => (K - |w p.1|, K * dist p.1 p.2 - |w p.1 - w p.2|)) ⁻¹' (Ici 0 ×ˢ Ici 0)
    with hT
  have hTc : IsClosed T := by
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_
      (isClosed_closure.prod isClosed_closure) (isClosed_Ici.prod isClosed_Ici)
    have h1 : ContinuousOn (fun p : E × E => w p.1) (closure U ×ˢ closure U) :=
      hwc.comp continuousOn_fst fun p hp => hp.1
    have h2 : ContinuousOn (fun p : E × E => w p.2) (closure U ×ˢ closure U) :=
      hwc.comp continuousOn_snd fun p hp => hp.2
    refine ContinuousOn.prodMk (continuousOn_const.sub h1.abs) ?_
    exact (continuousOn_const.mul (continuous_dist.continuousOn)).sub (h1.sub h2).abs
  have hUT : U ×ˢ U ⊆ T := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨⟨subset_closure hx, subset_closure hy⟩, ?_, ?_⟩
    · simp only [mem_Ici, sub_nonneg]; exact (hin x hx y hy).1
    · simp only [mem_Ici, sub_nonneg]; exact (hin x hx y hy).2
  intro x hx y hy
  have hmem : (x, y) ∈ T := by
    have : closure (U ×ˢ U) ⊆ T := hTc.closure_subset_iff.2 hUT
    exact this (by rw [closure_prod_eq]; exact ⟨hx, hy⟩)
  obtain ⟨-, h1, h2⟩ := hmem
  simp only [mem_Ici, sub_nonneg] at h1 h2
  exact ⟨h1, h2⟩


/-- Local `C²` convergence: if `u_k → v` uniformly on `U` and the `u_k` have a common
`C^{2,α}(U)` bound, then near each `x ∈ U` the first and second derivatives converge
uniformly. -/
theorem tendsto_fderiv_of_hasC2AlphaBound {U : Set E} {α K : ℝ} (hα : 0 < α) {u : ℕ → E → ℝ}
    {v : E → ℝ} (hu : ∀ k, MongeAmpere.HasC2AlphaBound U (u k) α K)
    (huv : TendstoUniformlyOn u v atTop U) {x : E} (hx : x ∈ U) :
    ∃ δ > 0, ball x δ ⊆ U ∧ (∀ y ∈ ball x δ, DifferentiableAt ℝ v y ∧
        DifferentiableAt ℝ (fderiv ℝ v) y) ∧
      TendstoUniformlyOn (fun k => fderiv ℝ (u k)) (fderiv ℝ v) atTop (ball x δ) ∧
      TendstoUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u k))) (fderiv ℝ (fderiv ℝ v)) atTop
        (ball x δ) := by
  have hUo : IsOpen U := (hu 0).1
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo x hx
  set δ : ℝ := r / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  have hball2 : ball x (2 * δ) ⊆ U := (ball_subset_ball (by rw [hδ]; linarith)).trans hrU
  have hC2 : ∀ k, ∀ y ∈ U, ContDiffAt ℝ 2 (u k) y := fun k y hy =>
    (hu k).2.1.contDiffAt (hUo.mem_nhds hy)
  have hd1 : ∀ k, ∀ y ∈ U, DifferentiableAt ℝ (u k) y := fun k y hy =>
    (hC2 k y hy).differentiableAt (by norm_num)
  have hd2 : ∀ k, ∀ y ∈ U, DifferentiableAt ℝ (fderiv ℝ (u k)) y := fun k y hy =>
    ((hC2 k y hy).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  -- first derivatives
  have hm1 : ∀ y ∈ ball x (2 * δ), ball y δ ⊆ U := fun y hy =>
    (ball_subset_ball' (by have := mem_ball.1 hy; linarith)).trans hrU
  have heq1 := equicontinuous_of_norm_fderiv_le (U := ball x (2 * δ)) (V := U) hδ0 hm1
    (f := fun k => fderiv ℝ (u k)) (K := K)
    (Eventually.of_forall fun k y hy => ⟨hd2 k y hy, ((hu k).2.2 y hy y hy).2.2.1⟩)
  obtain ⟨hv1, hlim1⟩ := tendstoUniformlyOn_fderiv_of_equicontinuous isOpen_ball hδ0 hm1 huv
    (Eventually.of_forall fun k y hy => hd1 k y hy) heq1
  -- second derivatives
  have hm2 : ∀ y ∈ ball x δ, ball y δ ⊆ ball x (2 * δ) := fun y hy =>
    ball_subset_ball' (by have := mem_ball.1 hy; linarith)
  have heq2 : ∀ ε > 0, ∃ t > 0, ∀ᶠ k in atTop, ∀ z ∈ ball x δ, ∀ y ∈ ball z t,
      ‖fderiv ℝ (fderiv ℝ (u k)) y - fderiv ℝ (fderiv ℝ (u k)) z‖ ≤ ε := by
    have hh : ∀ᶠ k in atTop, ∀ z ∈ ball x δ, ∀ y ∈ ball z δ,
        ‖fderiv ℝ (fderiv ℝ (u k)) y - fderiv ℝ (fderiv ℝ (u k)) z‖ ≤ K * dist y z ^ α := by
      refine Eventually.of_forall fun k z hz y hy => ?_
      have hzU : z ∈ U := hball2 (ball_subset_ball (by linarith) hz)
      have hyU : y ∈ U := hball2 (hm2 z hz hy)
      exact ((hu k).2.2 y hyU z hzU).2.2.2
    exact equicontinuous_of_holder (f := fun k => fderiv ℝ (fderiv ℝ (u k))) hδ0 hα hh
  obtain ⟨hv2, hlim2⟩ := tendstoUniformlyOn_fderiv_of_equicontinuous isOpen_ball hδ0 hm2 hlim1
    (Eventually.of_forall fun k y hy => hd2 k y (hball2 hy)) heq2
  refine ⟨δ, hδ0, (ball_subset_ball (by linarith)).trans hball2,
    fun y hy => ⟨hv1 y (ball_subset_ball (by linarith) hy), hv2 y hy⟩,
    hlim1.mono (ball_subset_ball (by linarith)), hlim2⟩

/-- **Compactness in `C^{2,α}`.** A sequence with a common `C^{2,α}(U)` bound, continuous on
`closure U` (`U` bounded, convex), has a subsequence converging uniformly on `closure U`, with
first and second derivatives converging at every point of `U`; the limit has the same
`C^{2,α}(U)` bound. -/
theorem exists_limit_of_hasC2AlphaBound {U : Set E} (hUb : Bornology.IsBounded U)
    (hUc : Convex ℝ U) {α K : ℝ} (hα : 0 < α) {w : ℕ → E → ℝ}
    (hwc : ∀ k, ContinuousOn (w k) (closure U))
    (hw : ∀ k, MongeAmpere.HasC2AlphaBound U (w k) α K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : E → ℝ, ContinuousOn v (closure U) ∧
      MongeAmpere.HasC2AlphaBound U v α K ∧
      TendstoUniformlyOn (fun k => w (φ k)) v atTop (closure U) ∧
      ∀ x ∈ U, Tendsto (fun k => fderiv ℝ (w (φ k)) x) atTop (𝓝 (fderiv ℝ v x)) ∧
        Tendsto (fun k => fderiv ℝ (fderiv ℝ (w (φ k))) x) atTop
          (𝓝 (fderiv ℝ (fderiv ℝ v) x)) := by
  have hUo : IsOpen U := (hw 0).1
  have hL := fun k => abs_sub_le_of_hasC2AlphaBound hUc (hw k) (hwc k)
  obtain ⟨φ, hφ, v, hv⟩ := exists_subseq_tendstoUniformlyOn_of_isCompact hUb.isCompact_closure hwc
    (M := K) (L := K) (fun k x hx => (hL k x hx x hx).1) (fun k x hx y hy => (hL k x hx y hy).2)
  set u : ℕ → E → ℝ := fun k => w (φ k) with hu_def
  have hu : ∀ k, MongeAmpere.HasC2AlphaBound U (u k) α K := fun k => hw (φ k)
  have hvU : TendstoUniformlyOn u v atTop U := hv.mono subset_closure
  have hloc := fun x (hx : x ∈ U) => tendsto_fderiv_of_hasC2AlphaBound hα hu hvU hx
  choose δ hδ hδU hdv hl1 hl2 using hloc
  have hpt0 : ∀ x ∈ U, Tendsto (fun k => u k x) atTop (𝓝 (v x)) := fun x hx =>
    hvU.tendsto_at hx
  have hpt1 : ∀ x ∈ U, Tendsto (fun k => fderiv ℝ (u k) x) atTop (𝓝 (fderiv ℝ v x)) :=
    fun x hx => (hl1 x hx).tendsto_at (mem_ball_self (hδ x hx))
  have hpt2 : ∀ x ∈ U, Tendsto (fun k => fderiv ℝ (fderiv ℝ (u k)) x) atTop
      (𝓝 (fderiv ℝ (fderiv ℝ v) x)) :=
    fun x hx => (hl2 x hx).tendsto_at (mem_ball_self (hδ x hx))
  have hcont2 : ∀ x ∈ U, ContinuousAt (fderiv ℝ (fderiv ℝ v)) x := by
    intro x hx
    have hc : ContinuousOn (fderiv ℝ (fderiv ℝ v)) (ball x (δ x hx)) := by
      refine (hl2 x hx).continuousOn (Frequently.of_forall fun k => ?_)
      have := ((hu k).2.1.fderiv_of_isOpen hUo (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
        hUo le_rfl
      exact this.mono (hδU x hx)
    exact hc.continuousAt (ball_mem_nhds x (hδ x hx))
  refine ⟨φ, hφ, v, hv.continuousOn (Frequently.of_forall fun k => hwc (φ k)), ⟨hUo, ?_, ?_⟩,
    hv, fun x hx => ⟨hpt1 x hx, hpt2 x hx⟩⟩
  · -- `C²` on `U`
    have hdiff1 : DifferentiableOn ℝ v U := fun x hx =>
      ((hdv x hx x (mem_ball_self (hδ x hx))).1).differentiableWithinAt
    have hdiff2 : DifferentiableOn ℝ (fderiv ℝ v) U := fun x hx =>
      ((hdv x hx x (mem_ball_self (hδ x hx))).2).differentiableWithinAt
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hUo]
    refine ⟨hdiff1, by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hUo]
    refine ⟨hdiff2, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact fun x hx => (hcont2 x hx).continuousWithinAt
  · intro x hx y hy
    have hb := fun k => (hu k).2.2 x hx y hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact le_of_tendsto' (hpt0 x hx).abs fun k => (hb k).1
    · exact le_of_tendsto' (hpt1 x hx).norm fun k => (hb k).2.1
    · have h2 := tendsto_norm_bilin (hpt2 x hx)
      exact le_of_tendsto' h2 fun k => (hb k).2.2.1
    · have h3 : Tendsto (fun k => fderiv ℝ (fderiv ℝ (u k)) x - fderiv ℝ (fderiv ℝ (u k)) y)
          atTop (𝓝 (fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y)) :=
        (hpt2 x hx).sub (hpt2 y hy)
      have h4 := tendsto_norm_bilin h3
      exact le_of_tendsto' h4 fun k => (hb k).2.2.2

end MongeAmpere

end
