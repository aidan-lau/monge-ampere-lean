/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Viscosity.Basic
public import MongeAmpere.Convex.ConvexGeometry
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Perfect

/-!
# Stability of viscosity Monge–Ampère inequalities and Hausdorff limits

Lemma C (`lem:C`) and Lemma D (`lem:D`).

## Lemma C

Lemma C concerns the gradient-dependent inequalities
`det D²φ(x₀) ≥ lam * g (∇φ(x₀))` at local maxima of `v - φ` and
`det D²φ(x₀) ≤ Lam * g (∇φ(x₀))` at local minima of `v - φ` (`φ` convex near `x₀`), which are
recorded here as `DetHessianGEWith g U v lam` and `DetHessianLEWith g U v Lam`. For `g = 1`
they are the public predicates `DetHessianGE` and `DetHessianLE` (`detHessianGEWith_one`,
`detHessianLEWith_one`).

* `DetHessianGEWith.of_tendstoUniformlyOn`, `DetHessianLEWith.of_tendstoUniformlyOn`: the two
  halves of the lemma under the hypotheses each proof uses (continuity of the `v k` on compact
  subsets in place of convexity; domains `Dk k` that eventually contain every compact subset of
  `D`).
* `detHessianWith_of_tendstoUniformlyOn`: Lemma C as stated.
* `detHessian_of_tendstoUniformlyOn`: the case `g ≡ 1`.
* `detHessianWith_of_tendstoUniformlyOn_of_eventually_subset`,
  `detHessian_of_tendstoUniformlyOn_of_eventually_subset`: the last form of the lemma, with
  `v k` convex on an open convex set `Dk k`.

"Uniformly on compact subsets of `D`" is `∀ F ⊆ D, IsCompact F → TendstoUniformlyOn v vlim atTop F`;
for open `D` this is `TendstoLocallyUniformlyOn v vlim atTop D`
(`tendstoLocallyUniformlyOn_iff_forall_isCompact`).

## Lemma D

Convergence in the Hausdorff metric is `Tendsto (fun k => hausdorffDist (K k) L) atTop (𝓝 0)`,
as in `MongeAmpere.blaschke_selection`.

* `mem_of_tendsto_hausdorffDist`: Lemma D (a).
* `eventually_subset_interior_of_tendsto_hausdorffDist`: Lemma D (b).
* `ball_subset_of_tendsto_hausdorffDist`: Lemma D (c).
* `limsup_infDist_frontier_le_of_tendsto_hausdorffDist`: the consequence in Lemma D (c);
  `eventually_infDist_frontier_lt_of_tendsto_hausdorffDist` is its `ε` form.
-/

@[expose] public section

namespace MongeAmpere

open Topology Set Filter Metric InnerProductSpace
open scoped RealInnerProductSpace

variable {n : ℕ}

/-! ### Lemma D: Hausdorff limits -/

section HausdorffLimits

/-- If `K k → L` in Hausdorff distance, `x k → y`, and `x k ∈ K k` for infinitely many `k`, then
`y ∈ L` (`lem:D#a`, in the form used for `lem:D#c`). -/
theorem mem_of_frequently_mem_of_tendsto_hausdorffDist {E : Type*} [PseudoMetricSpace E]
    {K : ℕ → Set E} {L : Set E} (hb : ∀ k, Bornology.IsBounded (K k)) (hLne : L.Nonempty)
    (hLb : Bornology.IsBounded L) (hLc : IsClosed L)
    (h : Tendsto (fun k => hausdorffDist (K k) L) atTop (𝓝 0)) {x : ℕ → E} {y : E}
    (hx : Tendsto x atTop (𝓝 y)) (hmem : ∃ᶠ k in atTop, x k ∈ K k) : y ∈ L := by
  rw [hLc.mem_iff_infDist_zero hLne]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) infDist_nonneg
  have h1 : ∀ᶠ k in atTop, dist (x k) y < ε / 2 := Metric.tendsto_nhds.1 hx _ (half_pos hε)
  have h2 : ∀ᶠ k in atTop, hausdorffDist (K k) L < ε / 2 := (tendsto_order.1 h).2 _ (half_pos hε)
  obtain ⟨k, hk, hk1, hk2⟩ := (hmem.and_eventually (h1.and h2)).exists
  have fin : hausdorffEDist (K k) L ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨x k, hk⟩ hLne (hb k) hLb
  have h3 : infDist y L ≤ infDist (x k) L + dist y (x k) := infDist_le_infDist_add_dist
  have h4 : infDist (x k) L ≤ hausdorffDist (K k) L := infDist_le_hausdorffDist_of_mem hk fin
  rw [dist_comm] at h3
  linarith

variable {K : ℕ → Set (EuclideanSpace ℝ (Fin n))} {L : Set (EuclideanSpace ℝ (Fin n))}

/-- **Lemma D (a)** (`lem:D#a`). Let `K k` and `L` be nonempty compact convex sets with
`d_H(K k, L) → 0`. If `x k ∈ K k` and `x k → y`, then `y ∈ L`. -/
theorem mem_of_tendsto_hausdorffDist (_hne : ∀ k, (K k).Nonempty) (hK : ∀ k, IsCompact (K k))
    (_hc : ∀ k, Convex ℝ (K k)) (hLne : L.Nonempty) (hL : IsCompact L) (_hLc : Convex ℝ L)
    (h : Tendsto (fun k => hausdorffDist (K k) L) atTop (𝓝 0))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)} (hmem : ∀ k, x k ∈ K k)
    (hx : Tendsto x atTop (𝓝 y)) : y ∈ L :=
  mem_of_frequently_mem_of_tendsto_hausdorffDist (fun k => (hK k).isBounded) hLne hL.isBounded
    hL.isClosed h hx (Frequently.of_forall hmem)

/-- A point outside a closed convex set `C` can be pushed a distance `t` further away: there is
`z` with `dist z x' = t` and `t ≤ dist z y` for all `y ∈ C` (`lem:D#b`, the role of `F:sep`). -/
private theorem exists_dist_eq_forall_le_dist {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : Convex ℝ C) (hCc : IsClosed C) {x' : EuclideanSpace ℝ (Fin n)} (hx' : x' ∉ C) {t : ℝ}
    (ht : 0 ≤ t) (hne : C.Nonempty) :
    ∃ z, dist z x' = t ∧ ∀ y ∈ C, t ≤ dist z y := by
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_point_closed hC hCc hx'
  set w : EuclideanSpace ℝ (Fin n) := (toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f with hw
  have hf : ∀ y, f y = ⟪w, y⟫ := fun y => (toDual_symm_apply (x := y) (y := f)).symm
  have hw0 : w ≠ 0 := by
    intro h0
    obtain ⟨b, hb⟩ := hne
    have h1 := hu b hb
    rw [hf, h0, inner_zero_left] at h1
    rw [hf, h0, inner_zero_left] at hfu
    linarith
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  refine ⟨x' - t • (‖w‖⁻¹ • w), ?_, fun y hy => ?_⟩
  · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hwpos.ne', mul_one, Real.norm_of_nonneg ht]
  · have h1 : ⟪w, y - (x' - t • (‖w‖⁻¹ • w))⟫ = f y - f x' + t * ‖w‖ := by
      rw [hf, hf, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
      field_simp
      ring
    have h2 : ⟪w, y - (x' - t • (‖w‖⁻¹ • w))⟫ ≤ ‖w‖ * ‖y - (x' - t • (‖w‖⁻¹ • w))‖ :=
      real_inner_le_norm _ _
    have h3 : t * ‖w‖ ≤ ‖w‖ * ‖y - (x' - t • (‖w‖⁻¹ • w))‖ := by
      have := hu y hy
      linarith
    rw [dist_comm, dist_eq_norm]
    by_contra hlt
    rw [not_le] at hlt
    nlinarith

/-- **Lemma D (b)** (`lem:D#b`). Let `K k` and `L` be nonempty compact convex sets with
`d_H(K k, L) → 0`. If `F ⊆ interior L` is compact, then `F ⊆ interior (K k)` for all large
`k`. -/
theorem eventually_subset_interior_of_tendsto_hausdorffDist (hne : ∀ k, (K k).Nonempty)
    (hK : ∀ k, IsCompact (K k)) (hc : ∀ k, Convex ℝ (K k)) (hLne : L.Nonempty)
    (hL : IsCompact L) (_hLc : Convex ℝ L)
    (h : Tendsto (fun k => hausdorffDist (K k) L) atTop (𝓝 0))
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsCompact F) (hFL : F ⊆ interior L) :
    ∀ᶠ k in atTop, F ⊆ interior (K k) := by
  obtain ⟨δ, hδ, hsub⟩ := hF.exists_cthickening_subset_open isOpen_interior hFL
  have ht : 0 < δ / 2 := half_pos hδ
  filter_upwards [(tendsto_order.1 h).2 _ ht] with k hk
  intro x hxF
  by_contra hxi
  have hcl : x ∈ closure (K k)ᶜ := by rwa [closure_compl]
  obtain ⟨x', hx', hd⟩ := Metric.mem_closure_iff.1 hcl _ ht
  obtain ⟨z, hz, hzK⟩ :=
    exists_dist_eq_forall_le_dist (hc k) (hK k).isClosed hx' ht.le (hne k)
  have hzL : z ∈ L := by
    refine interior_subset (hsub (mem_cthickening_of_dist_le z x δ F hxF ?_))
    have := dist_triangle z x' x
    rw [dist_comm x' x] at this
    linarith
  have fin : hausdorffEDist L (K k) ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hLne (hne k) hL.isBounded (hK k).isBounded
  have h1 : infDist z (K k) ≤ hausdorffDist L (K k) := infDist_le_hausdorffDist_of_mem hzL fin
  have h2 : δ / 2 ≤ infDist z (K k) := (le_infDist (hne k)).2 fun y hy => hzK y hy
  rw [hausdorffDist_comm] at h1
  linarith

/-- If `K k → L` in Hausdorff distance and `ball z ρ ⊆ K k` for infinitely many `k`, then
`ball z ρ ⊆ L`. -/
private theorem ball_subset_of_frequently_ball_subset {E : Type*} [PseudoMetricSpace E]
    {K : ℕ → Set E} {L : Set E} (hb : ∀ k, Bornology.IsBounded (K k)) (hLne : L.Nonempty)
    (hLb : Bornology.IsBounded L) (hLc : IsClosed L)
    (h : Tendsto (fun k => hausdorffDist (K k) L) atTop (𝓝 0)) {z : E} {ρ : ℝ}
    (hball : ∃ᶠ k in atTop, ball z ρ ⊆ K k) : ball z ρ ⊆ L := fun p hp =>
  mem_of_frequently_mem_of_tendsto_hausdorffDist hb hLne hLb hLc h
    (tendsto_const_nhds (x := p)) (hball.mono fun _ hk => hk hp)

/-- **Lemma D (c)** (`lem:D#c`), first assertion. Let `K k` and `L` be nonempty compact convex
sets with `d_H(K k, L) → 0`. If `ball (x k) r ⊆ K k` and `x k → y`, then `ball y r ⊆ L`. -/
theorem ball_subset_of_tendsto_hausdorffDist (_hne : ∀ k, (K k).Nonempty)
    (hK : ∀ k, IsCompact (K k)) (_hc : ∀ k, Convex ℝ (K k)) (hLne : L.Nonempty)
    (hL : IsCompact L) (_hLc : Convex ℝ L)
    (h : Tendsto (fun k => hausdorffDist (K k) L) atTop (𝓝 0))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hball : ∀ k, ball (x k) r ⊆ K k) (hx : Tendsto x atTop (𝓝 y)) : ball y r ⊆ L := by
  intro p hp
  refine mem_of_frequently_mem_of_tendsto_hausdorffDist (fun k => (hK k).isBounded) hLne
    hL.isBounded hL.isClosed h (tendsto_const_nhds (x := p)) (Eventually.frequently ?_)
  have h1 : Tendsto (fun k => dist p (x k)) atTop (𝓝 (dist p y)) := tendsto_const_nhds.dist hx
  filter_upwards [(tendsto_order.1 h1).2 r (mem_ball.1 hp)] with k hk
  exact hball k (mem_ball.2 hk)

/-- In a subsingleton space every distance to a set vanishes. -/
private theorem infDist_eq_zero_of_subsingleton {E : Type*} [PseudoMetricSpace E]
    [Subsingleton E] (z : E) (s : Set E) : infDist z s = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact infDist_empty
  · exact infDist_zero_of_mem (Subsingleton.elim y z ▸ hy)

/-- A ball about an interior point of a compact set whose radius is at most the distance to the
frontier lies in the set (`F:body`). -/
private theorem ball_subset_of_le_infDist_frontier
    [Nontrivial (EuclideanSpace ℝ (Fin n))] {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsCompact S) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ interior S) {ρ : ℝ}
    (hρ : ρ ≤ infDist z (frontier S)) : ball z ρ ⊆ S := by
  have hne : interior S ≠ univ := interior_ne_univ_of_isCompact hS
  have h1 : infDist z (frontier S) ≤ infDist z (frontier (interior S)) :=
    infDist_le_infDist_of_subset frontier_interior_subset (frontier_nonempty_of_ne_univ hne hz)
  exact ((ball_subset_ball (hρ.trans h1)).trans
    (ball_infDist_frontier_subset isOpen_interior hne hz)).trans interior_subset

/-- The consequence in **Lemma D (c)** (`lem:D#c`), `ε` form: for `z ∈ interior L` with
`z ∈ interior (K k)` for large `k`, eventually
`dist (z, ∂(K k)) < dist (z, ∂L) + ε`. -/
theorem eventually_infDist_frontier_lt_of_tendsto_hausdorffDist (_hne : ∀ k, (K k).Nonempty)
    (hK : ∀ k, IsCompact (K k)) (_hc : ∀ k, Convex ℝ (K k)) (hLne : L.Nonempty)
    (hL : IsCompact L) (_hLc : Convex ℝ L)
    (h : Tendsto (fun k => hausdorffDist (K k) L) atTop (𝓝 0))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ interior L)
    (hzk : ∀ᶠ k in atTop, z ∈ interior (K k)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, infDist z (frontier (K k)) < infDist z (frontier L) + ε := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hsub | hnt
  · refine Eventually.of_forall fun k => ?_
    rw [infDist_eq_zero_of_subsingleton, infDist_eq_zero_of_subsingleton]
    linarith
  by_contra hcon
  rw [not_eventually] at hcon
  have hfreq : ∃ᶠ k in atTop, ball z (infDist z (frontier L) + ε) ⊆ K k := by
    refine (hcon.and_eventually hzk).mono fun k hk => ?_
    exact ball_subset_of_le_infDist_frontier (hK k) hk.2 (not_lt.1 hk.1)
  have hsubL : ball z (infDist z (frontier L) + ε) ⊆ interior L :=
    interior_maximal (ball_subset_of_frequently_ball_subset (fun k => (hK k).isBounded) hLne
      hL.isBounded hL.isClosed h hfreq) isOpen_ball
  have hfr : (frontier L).Nonempty :=
    frontier_nonempty_of_ne_univ (ne_univ_of_isCompact hL) (interior_subset hz)
  have hle : infDist z (frontier L) + ε ≤ infDist z (frontier L) := by
    refine (le_infDist hfr).2 fun p hp => ?_
    by_contra hlt
    rw [not_le] at hlt
    exact hp.2 (hsubL (mem_ball'.2 hlt))
  linarith

/-- **Lemma D (c)** (`lem:D#c`), second assertion. Let `K k` and `L` be nonempty compact convex
sets with `d_H(K k, L) → 0`. For `z ∈ interior L` with `z ∈ interior (K k)` for large `k`,
`limsup_k dist (z, ∂(K k)) ≤ dist (z, ∂L)`. -/
theorem limsup_infDist_frontier_le_of_tendsto_hausdorffDist (hne : ∀ k, (K k).Nonempty)
    (hK : ∀ k, IsCompact (K k)) (hc : ∀ k, Convex ℝ (K k)) (hLne : L.Nonempty)
    (hL : IsCompact L) (hLc : Convex ℝ L)
    (h : Tendsto (fun k => hausdorffDist (K k) L) atTop (𝓝 0))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ interior L)
    (hzk : ∀ᶠ k in atTop, z ∈ interior (K k)) :
    limsup (fun k => infDist z (frontier (K k))) atTop ≤ infDist z (frontier L) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := 0) fun k => infDist_nonneg) ?_
  exact (eventually_infDist_frontier_lt_of_tendsto_hausdorffDist hne hK hc hLne hL hLc h hz hzk
    hε).mono fun k hk => hk.le

end HausdorffLimits

/-! ### Lemma C: the gradient-dependent inequalities -/

section Stability

/-- The lower inequality of Lemma C (`lem:C`) for `u` on `U`: whenever `φ` is `C²` near
`x₀ ∈ U` and `u - φ` has a local maximum on `U` at `x₀`, then
`det D²φ(x₀) ≥ lam * g (∇φ(x₀))`. For `g = 1` this is `DetHessianGE U u lam`. -/
def DetHessianGEWith (g : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (lam : ℝ) : Prop :=
  ∀ x₀ ∈ U, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffAt ℝ 2 φ x₀ →
    IsLocalMaxOn (u - φ) U x₀ → lam * g (gradient φ x₀) ≤ (fderiv ℝ (gradient φ) x₀).det

/-- The upper inequality of Lemma C (`lem:C`) for `u` on `U`: whenever `φ` is `C²` and convex
on a neighbourhood of `x₀ ∈ U` and `u - φ` has a local minimum on `U` at `x₀`, then
`det D²φ(x₀) ≤ Lam * g (∇φ(x₀))`. For `g = 1` this is `DetHessianLE U u Lam`. -/
def DetHessianLEWith (g : EuclideanSpace ℝ (Fin n) → ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (Lam : ℝ) : Prop :=
  ∀ x₀ ∈ U, ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffAt ℝ 2 φ x₀ →
    (∃ s ∈ 𝓝 x₀, ConvexOn ℝ s φ) → IsLocalMinOn (u - φ) U x₀ →
      (fderiv ℝ (gradient φ) x₀).det ≤ Lam * g (gradient φ x₀)

/-- With `g ≡ 1` the lower inequality of Lemma C is (V1) of Definition 0.1
(`def:viscosity`). -/
theorem detHessianGEWith_one {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ} :
    DetHessianGEWith (fun _ => 1) U u lam ↔ DetHessianGE U u lam := by
  simp only [DetHessianGEWith, DetHessianGE, mul_one]

/-- With `g ≡ 1` the upper inequality of Lemma C is (V2) of Definition 0.1
(`def:viscosity`). -/
theorem detHessianLEWith_one {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {Lam : ℝ} :
    DetHessianLEWith (fun _ => 1) U u Lam ↔ DetHessianLE U u Lam := by
  simp only [DetHessianLEWith, DetHessianLE, mul_one]

/-! #### The quartic perturbation `φ ± |x - x₀|⁴` -/

/-- The perturbed test function `φ + c |x - x₀|⁴` of the proof of `lem:C`. -/
private noncomputable def pert (c : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => φ x + c * (‖x - x₀‖ ^ 2) ^ 2

private theorem pert_self (c : ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : pert c φ x₀ x₀ = φ x₀ := by
  simp [pert]

private theorem contDiffAt_pert {c : ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin n)} (h : ContDiffAt ℝ 2 φ y) :
    ContDiffAt ℝ 2 (pert c φ x₀) y :=
  h.add (contDiffAt_const.mul
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).pow 2).contDiffAt)

private theorem hasFDerivAt_quartic (c : ℝ) (x₀ y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => c * (‖x - x₀‖ ^ 2) ^ 2)
      ((c * (4 * ‖y - x₀‖ ^ 2)) • innerSL ℝ (y - x₀)) y := by
  have h1 := ((((hasFDerivAt_id y).sub_const x₀).norm_sq).pow 2).const_mul c
  refine h1.congr_fderiv ?_
  ext w
  simp
  ring

private theorem gradient_pert {c : ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin n)} (h : DifferentiableAt ℝ φ y) :
    gradient (pert c φ x₀) y = gradient φ y + (c * (4 * ‖y - x₀‖ ^ 2)) • (y - x₀) := by
  have h1 : HasFDerivAt (pert c φ x₀)
      (fderiv ℝ φ y + (c * (4 * ‖y - x₀‖ ^ 2)) • innerSL ℝ (y - x₀)) y :=
    h.hasFDerivAt.add (hasFDerivAt_quartic c x₀ y)
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_gradient_left, h1.fderiv, inner_add_left, inner_gradient_left, real_inner_smul_left]
  simp [inner_sub_left]

private theorem gradient_pert_self {c : ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : DifferentiableAt ℝ φ x₀) :
    gradient (pert c φ x₀) x₀ = gradient φ x₀ := by
  rw [gradient_pert h]
  simp

private theorem hessian_pert_self {c : ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (h : ContDiffAt ℝ 2 φ x₀) :
    hessian (pert c φ x₀) x₀ = hessian φ x₀ := by
  have hev : gradient (pert c φ x₀) =ᶠ[𝓝 x₀]
      fun y => gradient φ y + (c * (4 * ‖y - x₀‖ ^ 2)) • (y - x₀) :=
    (eventually_differentiableAt h).mono fun y hy => gradient_pert hy
  have hc := ((((hasFDerivAt_id x₀).sub_const x₀).norm_sq).const_mul 4).const_mul c
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) => y - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x₀ := (hasFDerivAt_id x₀).sub_const x₀
  have h2 : HasFDerivAt (fun y => gradient φ y + (c * (4 * ‖y - x₀‖ ^ 2)) • (y - x₀)) _ x₀ :=
    (differentiableAt_gradient h).hasFDerivAt.add (hc.smul hf)
  rw [hessian_def, hev.fderiv_eq, h2.fderiv]
  simp

/-! #### Calculus facts for `C²` test functions -/

private theorem continuousAt_hessian {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hψ : ContDiffAt ℝ 2 ψ x₀) :
    ContinuousAt (fun y => hessian ψ y) x₀ :=
  ((contDiffAt_gradient hψ).fderiv_right (m := 0) (by simp)).continuousAt

private theorem tendsto_gradient_det {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hψ : ContDiffAt ℝ 2 ψ x₀)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun k => gradient ψ (x k)) atTop (𝓝 (gradient ψ x₀)) ∧
      Tendsto (fun k => (hessian ψ (x k)).det) atTop (𝓝 (hessian ψ x₀).det) :=
  ⟨(contDiffAt_gradient hψ).continuousAt.tendsto.comp hx,
    (ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp
      (continuousAt_hessian hψ).tendsto).comp hx⟩

/-- The Hessian of a `C²` function that is convex near `x₀` is positive semidefinite at `x₀`
(`lem:C#min`). -/
theorem hessian_inner_nonneg_of_convexOn {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x₀)
    (hc : ∃ s ∈ 𝓝 x₀, ConvexOn ℝ s φ) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪hessian φ x₀ v, v⟫ := by
  obtain ⟨s, hs, hconv⟩ := hc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((hφ.eventually (by simp)).and hs)
  set γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => x₀ + t • v with hγdef
  have hγ : ∀ t, HasDerivAt γ v t := fun t => by
    have h := ((hasDerivAt_id t).smul_const v).const_add x₀
    simp only [id, one_smul] at h
    exact h
  have hγc : Continuous γ := by fun_prop
  have hγ0 : γ 0 = x₀ := by simp [hγdef]
  set I : Set ℝ := γ ⁻¹' ball x₀ ε with hI
  have hIo : IsOpen I := isOpen_ball.preimage hγc
  have h0 : (0 : ℝ) ∈ I := by
    rw [hI, mem_preimage, hγ0]
    exact mem_ball_self hε
  have hconvI : ConvexOn ℝ I (φ ∘ γ) := by
    have h1 : ConvexOn ℝ (ball x₀ ε) φ :=
      hconv.subset (fun y hy => (hball y hy).2) (convex_ball _ _)
    have h2 : γ = AffineMap.lineMap x₀ (x₀ + v) := by
      funext t; simp [hγdef, AffineMap.lineMap_apply, add_comm]
    rw [hI, h2]
    exact h1.comp_affineMap _
  have hC : ∀ t ∈ I, ContDiffAt ℝ 2 φ (γ t) := fun t ht => (hball _ ht).1
  have hd1 : ∀ t ∈ I, HasDerivAt (φ ∘ γ) (fderiv ℝ φ (γ t) v) t := fun t ht =>
    ((hC t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hd2 : HasDerivAt (fun t => fderiv ℝ φ (γ t) v) (fderiv ℝ (fderiv ℝ φ) (γ 0) v v) 0 := by
    have h1 := (differentiableAt_fderiv (hC 0 h0)).hasFDerivAt.comp_hasDerivAt 0 (hγ 0)
    simpa using h1.clm_apply (hasDerivAt_const 0 v)
  have hev : deriv (φ ∘ γ) =ᶠ[𝓝 0] fun t => fderiv ℝ φ (γ t) v := by
    filter_upwards [hIo.mem_nhds h0] with r hr using (hd1 r hr).deriv
  have hmono : MonotoneOn (deriv (φ ∘ γ)) I :=
    hconvI.monotoneOn_deriv fun t ht => (hd1 t ht).differentiableAt
  have hacc : AccPt (0 : ℝ) (𝓟 I) :=
    ((PerfectSpace.univ_preperfect (0 : ℝ) (mem_univ _)).nhds_inter (hIo.mem_nhds h0)).mono
      (principal_mono.2 inter_subset_left)
  have key := (hd2.congr_of_eventuallyEq hev).hasDerivWithinAt.nonneg_of_monotoneOn hacc hmono
  rwa [hγ0, ← hessian_inner] at key

/-- A symmetric positive semidefinite endomorphism with nonzero determinant is uniformly
positive definite (`lem:C#min`). -/
private theorem exists_pos_forall_mul_le_inner
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hsymm : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hpsd : ∀ v, 0 ≤ ⟪A v, v⟫) (hdet : A.det ≠ 0) :
    ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪A v, v⟫ := by
  have hinj : ∀ v, A v = 0 → v = 0 := by
    intro v hv
    have h1 : (LinearMap.equivOfDetNeZero (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) hdet) v = 0 := hv
    exact (LinearMap.equivOfDetNeZero _ hdet).injective (h1.trans (map_zero _).symm)
  have hker : ∀ v, ⟪A v, v⟫ = 0 → A v = 0 := by
    intro v hv
    by_contra hne
    have hw : 0 < ‖A v‖ ^ 2 := by positivity
    have hq : 0 ≤ ⟪A (A v), A v⟫ := hpsd _
    have key : ∀ s : ℝ, 0 ≤ -2 * s * ‖A v‖ ^ 2 + s ^ 2 * ⟪A (A v), A v⟫ := by
      intro s
      have h1 := hpsd (v - s • A v)
      rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        hv, hsymm (A v) v, real_inner_self_eq_norm_sq] at h1
      linarith
    set q := ⟪A (A v), A v⟫ with hqdef
    obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ ‖A v‖ ^ 2 = s * (q + 1) :=
      ⟨‖A v‖ ^ 2 / (q + 1), by positivity, by field_simp⟩
    have h2 := key s
    rw [hs] at h2
    nlinarith [mul_pos hs0 hs0, mul_nonneg (mul_pos hs0 hs0).le hq]
  by_cases hE : ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0
  · obtain ⟨v₁, hv₁⟩ := hE
    have hne : (sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
      ⟨‖v₁‖⁻¹ • v₁, by simp [norm_smul, hv₁]⟩
    have hcont : Continuous fun v : EuclideanSpace ℝ (Fin n) => ⟪A v, v⟫ :=
      A.continuous.inner continuous_id
    obtain ⟨v₀, hv₀, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
      hne hcont.continuousOn
    have hm : 0 < ⟪A v₀, v₀⟫ := by
      refine lt_of_le_of_ne (hpsd v₀) fun h0 => ?_
      have := hinj v₀ (hker v₀ h0.symm)
      rw [this] at hv₀
      simp at hv₀
    refine ⟨⟪A v₀, v₀⟫, hm, fun v => ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hpos : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hmem : ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        simp [norm_smul, hv]
      have h1 := isMinOn_iff.1 hmin _ hmem
      rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h1
      calc ⟪A v₀, v₀⟫ * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ * (‖v‖⁻¹ * ⟪A v, v⟫) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = ⟪A v, v⟫ := by field_simp
  · simp only [ne_eq, not_exists, not_not] at hE
    exact ⟨1, one_pos, fun v => by simp [hE v]⟩

/-- A `C²` function whose Hessian at `x₀` is uniformly positive definite is convex on a ball
about `x₀` (`lem:C#min`). -/
private theorem exists_convexOn_ball_of_pos {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hψ : ContDiffAt ℝ 2 ψ x₀) {c : ℝ} (hc : 0 < c)
    (hpd : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪hessian ψ x₀ v, v⟫) : ∃ ρ > 0, ConvexOn ℝ (ball x₀ ρ) ψ := by
  have h1 : ∀ᶠ y in 𝓝 x₀, dist (hessian ψ y) (hessian ψ x₀) < c :=
    Metric.tendsto_nhds.1 (continuousAt_hessian hψ).tendsto c hc
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and (hψ.eventually (by simp)))
  refine ⟨ρ, hρ, convexOn_of_hessian_nonneg isOpen_ball (convex_ball _ _)
    (fun y hy => (hball y hy).2.contDiffWithinAt) fun y hy v => ?_⟩
  have h2 : ‖hessian ψ y - hessian ψ x₀‖ ≤ c := by
    rw [← dist_eq_norm]
    exact (hball y hy).1.le
  have h3 : |⟪(hessian ψ y - hessian ψ x₀) v, v⟫| ≤ c * ‖v‖ ^ 2 := by
    calc |⟪(hessian ψ y - hessian ψ x₀) v, v⟫|
        ≤ ‖(hessian ψ y - hessian ψ x₀) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖hessian ψ y - hessian ψ x₀‖ * ‖v‖ * ‖v‖ := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ c * ‖v‖ * ‖v‖ := by gcongr
      _ = c * ‖v‖ ^ 2 := by ring
  have h4 : ⟪hessian ψ y v, v⟫ =
      ⟪hessian ψ x₀ v, v⟫ + ⟪(hessian ψ y - hessian ψ x₀) v, v⟫ := by
    rw [sub_apply, inner_sub_left]
    ring
  rw [h4]
  linarith [hpd v, neg_abs_le ⟪(hessian ψ y - hessian ψ x₀) v, v⟫]

/-! #### Maximizers of a uniformly convergent sequence -/

/-- If `w k → wlim` uniformly on `closedBall x₀ r`, the `w k` are eventually continuous there,
and `wlim` has the strict maximum `wlim y + |y - x₀|⁴ ≤ wlim x₀` at `x₀`, then there are points
`x k → x₀` which are eventually local maxima of `w k` (`lem:C#max`). -/
private theorem exists_tendsto_isLocalMax {w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {wlim : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    (hcont : ∀ᶠ k in atTop, ContinuousOn (w k) (closedBall x₀ r))
    (hunif : ∀ ε > 0, ∀ᶠ k in atTop, ∀ y ∈ closedBall x₀ r, |w k y - wlim y| < ε)
    (hstrict : ∀ y ∈ closedBall x₀ r, wlim y + (‖y - x₀‖ ^ 2) ^ 2 ≤ wlim x₀) :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin n),
      Tendsto x atTop (𝓝 x₀) ∧ ∀ᶠ k in atTop, IsLocalMax (w k) (x k) := by
  have hx₀ : x₀ ∈ closedBall x₀ r := mem_closedBall_self hr.le
  have hex : ∀ k, ∃ xk ∈ closedBall x₀ r,
      ContinuousOn (w k) (closedBall x₀ r) → IsMaxOn (w k) (closedBall x₀ r) xk := by
    intro k
    by_cases hc : ContinuousOn (w k) (closedBall x₀ r)
    · obtain ⟨xk, hxk, hmax⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn ⟨x₀, hx₀⟩ hc
      exact ⟨xk, hxk, fun _ => hmax⟩
    · exact ⟨x₀, hx₀, fun h => absurd h hc⟩
  choose x hxmem hxmax using hex
  have hdist : ∀ ε > 0, ∀ᶠ k in atTop, dist (x k) x₀ < ε := by
    intro ε hε
    have hδ : 0 < ε ^ 4 / 2 := by positivity
    filter_upwards [hcont, hunif _ hδ] with k hk1 hk2
    have h1 := isMaxOn_iff.1 (hxmax k hk1) x₀ hx₀
    have h2 := abs_lt.1 (hk2 (x k) (hxmem k))
    have h3 := abs_lt.1 (hk2 x₀ hx₀)
    have h4 := hstrict (x k) (hxmem k)
    have h5 : ‖x k - x₀‖ ^ 4 < ε ^ 4 := by
      have : (‖x k - x₀‖ ^ 2) ^ 2 = ‖x k - x₀‖ ^ 4 := by ring
      linarith
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 4 hε.le h5
  refine ⟨x, Metric.tendsto_nhds.2 hdist, ?_⟩
  filter_upwards [hcont, hdist r hr] with k hk1 hk2
  exact (hxmax k hk1).isLocalMax
    (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.2 hk2)) ball_subset_closedBall)

/-! #### Lemma C -/

/-- **Lemma C** (`lem:C`), maximum case, in the generality of its proof. Let `D` be open and
`g` continuous. Suppose every compact `F ⊆ D` lies in `Dk k` for all large `k`, with `v k`
continuous on `F`, and `v k → vlim` uniformly on compact subsets of `D`. If each `v k` satisfies
the lower inequality `det D²φ ≥ lam * g (∇φ)` on `Dk k`, then so does `vlim` on `D`. -/
theorem DetHessianGEWith.of_tendstoUniformlyOn {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {Dk : ℕ → Set (EuclideanSpace ℝ (Fin n))} {v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {vlim : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ}
    (hsub : ∀ F ⊆ D, IsCompact F → ∀ᶠ k in atTop, F ⊆ Dk k ∧ ContinuousOn (v k) F)
    (hconv : ∀ F ⊆ D, IsCompact F → TendstoUniformlyOn v vlim atTop F)
    (hGE : ∀ k, DetHessianGEWith g (Dk k) (v k) lam) : DetHessianGEWith g D vlim lam := by
  intro x₀ hx₀ φ hφ hmax
  have hmax' : ∀ᶠ y in 𝓝 x₀, (vlim - φ) y ≤ (vlim - φ) x₀ := by
    have h := hmax
    rwa [IsLocalMaxOn, nhdsWithin_eq_nhds.2 (hD.mem_nhds hx₀)] at h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hmax'.and (hφ.eventually (by simp))).and (hD.mem_nhds hx₀))
  have hr : 0 < ε / 2 := half_pos hε
  have hcb : closedBall x₀ (ε / 2) ⊆ ball x₀ ε := closedBall_subset_ball (half_lt_self hε)
  set ψ := pert 1 φ x₀ with hψdef
  have hψC : ∀ y ∈ closedBall x₀ (ε / 2), ContDiffAt ℝ 2 ψ y := fun y hy =>
    contDiffAt_pert (hball y (hcb hy)).1.2
  have hFD : closedBall x₀ (ε / 2) ⊆ D := fun y hy => (hball y (hcb hy)).2
  have hFc : IsCompact (closedBall x₀ (ε / 2)) := isCompact_closedBall x₀ _
  obtain ⟨x, hx, hloc⟩ := exists_tendsto_isLocalMax (w := fun k => v k - ψ) (wlim := vlim - ψ) hr
    ((hsub _ hFD hFc).mono fun k hk =>
      hk.2.sub fun y hy => (hψC y hy).continuousAt.continuousWithinAt)
    (fun δ hδ => (Metric.tendstoUniformlyOn_iff.1 (hconv _ hFD hFc) δ hδ).mono fun k hk y hy => by
      have h := hk y hy
      rw [Real.dist_eq, abs_sub_comm] at h
      simpa using h)
    (fun y hy => by
      have h := (hball y (hcb hy)).1.1
      have e0 : ψ x₀ = φ x₀ := pert_self 1 φ x₀
      have ey : ψ y = φ y + 1 * (‖y - x₀‖ ^ 2) ^ 2 := rfl
      simp only [Pi.sub_apply] at h ⊢
      rw [e0, ey]
      linarith)
  have hineq : ∀ᶠ k in atTop, lam * g (gradient ψ (x k)) ≤ (hessian ψ (x k)).det := by
    filter_upwards [hx.eventually (ball_mem_nhds x₀ hr), hloc, hsub _ hFD hFc] with k hk1 hk2 hk3
    have hmem := ball_subset_closedBall hk1
    exact hGE k (x k) (hk3.1 hmem) ψ (hψC _ hmem) (hk2.isLocalMaxOn _)
  obtain ⟨hg1, hd1⟩ := tendsto_gradient_det (hψC x₀ (mem_closedBall_self hr.le)) hx
  have hlim : Tendsto (fun k => lam * g (gradient ψ (x k))) atTop
      (𝓝 (lam * g (gradient ψ x₀))) := (hg.continuousAt.tendsto.comp hg1).const_mul lam
  have key := le_of_tendsto_of_tendsto hlim hd1 hineq
  rwa [hψdef, gradient_pert_self (hφ.differentiableAt (by simp)), hessian_pert_self hφ] at key

/-- **Lemma C** (`lem:C`), minimum case, in the generality of its proof. Let `D` be open, `g`
continuous and positive, and `0 ≤ Lam`. Suppose every compact `F ⊆ D` lies in `Dk k` for all
large `k`, with `v k` continuous on `F`, and `v k → vlim` uniformly on compact subsets of `D`.
If each `v k` satisfies the upper inequality `det D²φ ≤ Lam * g (∇φ)` on `Dk k`, then so does
`vlim` on `D`. -/
theorem DetHessianLEWith.of_tendstoUniformlyOn {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgpos : ∀ p, 0 < g p) {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsOpen D) {Dk : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {vlim : EuclideanSpace ℝ (Fin n) → ℝ} {Lam : ℝ}
    (hLam : 0 ≤ Lam)
    (hsub : ∀ F ⊆ D, IsCompact F → ∀ᶠ k in atTop, F ⊆ Dk k ∧ ContinuousOn (v k) F)
    (hconv : ∀ F ⊆ D, IsCompact F → TendstoUniformlyOn v vlim atTop F)
    (hLE : ∀ k, DetHessianLEWith g (Dk k) (v k) Lam) : DetHessianLEWith g D vlim Lam := by
  intro x₀ hx₀ φ hφ hconvex hmin
  by_cases hdet : (hessian φ x₀).det = 0
  · rw [hdet]
    exact mul_nonneg hLam (hgpos _).le
  obtain ⟨c, hc, hpd⟩ := exists_pos_forall_mul_le_inner (hessian_inner_symm hφ)
    (hessian_inner_nonneg_of_convexOn hφ hconvex) hdet
  set ψ := pert (-1) φ x₀ with hψdef
  have hψ0 : ContDiffAt ℝ 2 ψ x₀ := contDiffAt_pert hφ
  have hpd' : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪hessian ψ x₀ v, v⟫ := by
    rw [hψdef, hessian_pert_self hφ]
    exact hpd
  obtain ⟨ρ, hρ, hψconv⟩ := exists_convexOn_ball_of_pos hψ0 hc hpd'
  have hmin' : ∀ᶠ y in 𝓝 x₀, (vlim - φ) x₀ ≤ (vlim - φ) y := by
    have h := hmin
    rwa [IsLocalMinOn, nhdsWithin_eq_nhds.2 (hD.mem_nhds hx₀)] at h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (((hmin'.and (hφ.eventually (by simp))).and (hD.mem_nhds hx₀)).and (ball_mem_nhds x₀ hρ))
  have hr : 0 < ε / 2 := half_pos hε
  have hcb : closedBall x₀ (ε / 2) ⊆ ball x₀ ε := closedBall_subset_ball (half_lt_self hε)
  have hψC : ∀ y ∈ closedBall x₀ (ε / 2), ContDiffAt ℝ 2 ψ y := fun y hy =>
    contDiffAt_pert (hball y (hcb hy)).1.1.2
  have hFD : closedBall x₀ (ε / 2) ⊆ D := fun y hy => (hball y (hcb hy)).1.2
  have hFc : IsCompact (closedBall x₀ (ε / 2)) := isCompact_closedBall x₀ _
  obtain ⟨x, hx, hloc⟩ := exists_tendsto_isLocalMax (w := fun k => ψ - v k) (wlim := ψ - vlim) hr
    ((hsub _ hFD hFc).mono fun k hk =>
      ContinuousOn.sub (fun y hy => (hψC y hy).continuousAt.continuousWithinAt) hk.2)
    (fun δ hδ => (Metric.tendstoUniformlyOn_iff.1 (hconv _ hFD hFc) δ hδ).mono fun k hk y hy => by
      have h := hk y hy
      rw [Real.dist_eq] at h
      simpa using h)
    (fun y hy => by
      have h := (hball y (hcb hy)).1.1.1
      have e0 : ψ x₀ = φ x₀ := pert_self (-1) φ x₀
      have ey : ψ y = φ y + -1 * (‖y - x₀‖ ^ 2) ^ 2 := rfl
      simp only [Pi.sub_apply] at h ⊢
      rw [e0, ey]
      linarith)
  have hineq : ∀ᶠ k in atTop, (hessian ψ (x k)).det ≤ Lam * g (gradient ψ (x k)) := by
    filter_upwards [hx.eventually (ball_mem_nhds x₀ hr), hloc, hsub _ hFD hFc] with k hk1 hk2 hk3
    have hmem := ball_subset_closedBall hk1
    have hk2' : IsLocalMin (v k - ψ) (x k) := by
      have h : ∀ᶠ y in 𝓝 (x k), (ψ - v k) y ≤ (ψ - v k) (x k) := hk2
      refine h.mono fun y hy => ?_
      simp only [Pi.sub_apply] at hy ⊢
      linarith
    exact hLE k (x k) (hk3.1 hmem) ψ (hψC _ hmem)
      ⟨ball x₀ ρ, isOpen_ball.mem_nhds (hball _ (hcb hmem)).2, hψconv⟩ (hk2'.isLocalMinOn _)
  obtain ⟨hg1, hd1⟩ := tendsto_gradient_det hψ0 hx
  have hlim : Tendsto (fun k => Lam * g (gradient ψ (x k))) atTop
      (𝓝 (Lam * g (gradient ψ x₀))) := (hg.continuousAt.tendsto.comp hg1).const_mul Lam
  have key := le_of_tendsto_of_tendsto hd1 hlim hineq
  rwa [hψdef, gradient_pert_self (hφ.differentiableAt (by simp)), hessian_pert_self hφ] at key

/-- **Lemma C** (`lem:C`), last form: stability on varying domains. Let `D` be open,
`g : ℝᵐ → (0, ∞)` continuous and `0 < lam ≤ Lam`. Let each `v k` be convex on an open convex
set `Dk k` (convexity of `Dk k` is part of `ConvexOn`), every compact subset of `D` lying in
`Dk k` for all large `k`, let `vlim` be convex on `D`, and `v k → vlim` uniformly on compact
subsets of `D`. If each `v k` satisfies both inequalities of the lemma on `Dk k`, then `vlim`
satisfies them on `D`. -/
theorem detHessianWith_of_tendstoUniformlyOn_of_eventually_subset
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : Continuous g) (hgpos : ∀ p, 0 < g p) {lam Lam : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ Lam) {Dk : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hDk : ∀ k, IsOpen (Dk k))
    (hDsub : ∀ F ⊆ D, IsCompact F → ∀ᶠ k in atTop, F ⊆ Dk k)
    {v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {vlim : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ∀ k, ConvexOn ℝ (Dk k) (v k)) (_hvlim : ConvexOn ℝ D vlim)
    (hconv : ∀ F ⊆ D, IsCompact F → TendstoUniformlyOn v vlim atTop F)
    (hGE : ∀ k, DetHessianGEWith g (Dk k) (v k) lam)
    (hLE : ∀ k, DetHessianLEWith g (Dk k) (v k) Lam) :
    DetHessianGEWith g D vlim lam ∧ DetHessianLEWith g D vlim Lam := by
  have hsub : ∀ F ⊆ D, IsCompact F → ∀ᶠ k in atTop, F ⊆ Dk k ∧ ContinuousOn (v k) F :=
    fun F hF hFc => (hDsub F hF hFc).mono fun k hk => ⟨hk, ((hv k).continuousOn (hDk k)).mono hk⟩
  exact ⟨DetHessianGEWith.of_tendstoUniformlyOn hg hD hsub hconv hGE,
    DetHessianLEWith.of_tendstoUniformlyOn hg hgpos hD (hlam.le.trans hle) hsub hconv hLE⟩

/-- **Lemma C** (`lem:C`), stability. Let `D ⊆ ℝᵐ` be open, `g : ℝᵐ → (0, ∞)` continuous and
`0 < lam ≤ Lam`. Let `v k` and `vlim` be convex on `D` with `v k → vlim` uniformly on compact
subsets of `D`, and suppose each `v k` satisfies `det D²φ(x₀) ≥ lam * g (∇φ(x₀))` whenever
`v k - φ` has a local maximum at `x₀` and `det D²φ(x₀) ≤ Lam * g (∇φ(x₀))` whenever `v k - φ`
has a local minimum at `x₀` (`φ` convex near `x₀`). Then `vlim` satisfies the same. -/
theorem detHessianWith_of_tendstoUniformlyOn {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsOpen D) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    (hgpos : ∀ p, 0 < g p) {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam)
    {v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {vlim : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ∀ k, ConvexOn ℝ D (v k)) (hvlim : ConvexOn ℝ D vlim)
    (hconv : ∀ F ⊆ D, IsCompact F → TendstoUniformlyOn v vlim atTop F)
    (hGE : ∀ k, DetHessianGEWith g D (v k) lam) (hLE : ∀ k, DetHessianLEWith g D (v k) Lam) :
    DetHessianGEWith g D vlim lam ∧ DetHessianLEWith g D vlim Lam :=
  detHessianWith_of_tendstoUniformlyOn_of_eventually_subset hD hg hgpos hlam hle (fun _ => hD)
    (fun _ hF _ => Eventually.of_forall fun _ => hF) hv hvlim hconv hGE hLE

/-- **Lemma C** (`lem:C`) with `g ≡ 1`, last form: if `v k` is convex on the open convex set
`Dk k` and solves `lam ≤ det D²v ≤ Lam` there in the viscosity sense, every compact subset of
the open set `D` lies in `Dk k` for all large `k`, and `v k → vlim` uniformly on compact subsets
of `D` with `vlim` convex on `D`, then `vlim` solves `lam ≤ det D²v ≤ Lam` in `D`. -/
theorem detHessian_of_tendstoUniformlyOn_of_eventually_subset
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D) {lam Lam : ℝ} (hlam : 0 < lam)
    (hle : lam ≤ Lam) {Dk : ℕ → Set (EuclideanSpace ℝ (Fin n))} (hDk : ∀ k, IsOpen (Dk k))
    (hDsub : ∀ F ⊆ D, IsCompact F → ∀ᶠ k in atTop, F ⊆ Dk k)
    {v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {vlim : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ∀ k, ConvexOn ℝ (Dk k) (v k)) (hvlim : ConvexOn ℝ D vlim)
    (hconv : ∀ F ⊆ D, IsCompact F → TendstoUniformlyOn v vlim atTop F)
    (hGE : ∀ k, DetHessianGE (Dk k) (v k) lam) (hLE : ∀ k, DetHessianLE (Dk k) (v k) Lam) :
    DetHessianGE D vlim lam ∧ DetHessianLE D vlim Lam := by
  have key := detHessianWith_of_tendstoUniformlyOn_of_eventually_subset hD
    (g := fun _ => 1) continuous_const (fun _ => one_pos) hlam hle hDk hDsub hv hvlim hconv
    (fun k => detHessianGEWith_one.2 (hGE k)) (fun k => detHessianLEWith_one.2 (hLE k))
  exact ⟨detHessianGEWith_one.1 key.1, detHessianLEWith_one.1 key.2⟩

/-- **Lemma C** (`lem:C`) with `g ≡ 1`: locally uniform limits of convex solutions of
`lam ≤ det D²v ≤ Lam` in the open set `D` solve `lam ≤ det D²v ≤ Lam` in `D`. -/
theorem detHessian_of_tendstoUniformlyOn {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam)
    {v : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {vlim : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : ∀ k, ConvexOn ℝ D (v k)) (hvlim : ConvexOn ℝ D vlim)
    (hconv : ∀ F ⊆ D, IsCompact F → TendstoUniformlyOn v vlim atTop F)
    (hGE : ∀ k, DetHessianGE D (v k) lam) (hLE : ∀ k, DetHessianLE D (v k) Lam) :
    DetHessianGE D vlim lam ∧ DetHessianLE D vlim Lam :=
  detHessian_of_tendstoUniformlyOn_of_eventually_subset hD hlam hle (fun _ => hD)
    (fun _ hF _ => Eventually.of_forall fun _ => hF) hv hvlim hconv hGE hLE

end Stability

end MongeAmpere

end
