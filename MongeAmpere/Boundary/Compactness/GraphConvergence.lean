/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Viscosity.BoundaryValues
public import MongeAmpere.Viscosity.Stability
public import MongeAmpere.Convex.ConvexGeometry
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Convergence of upper graphs (Savin, Def. 2.3) and its first consequences

Source: O. Savin, *Pointwise `C^{2,α}` estimates at the boundary for the Monge–Ampère equation*,
JAMS 2013 (arXiv 1101.5436), §2, Definition 2.3 and the interior part of Proposition 2.4.

## Encoding of Definition 2.3

Points of `ℝ^{n+1}` are pairs in `EuclideanSpace ℝ (Fin n) × ℝ`, with Mathlib's product
(maximum) metric. It is equivalent to the Euclidean metric of `ℝ^{n+1}` (`max ≤ eucl ≤ √2 max`),
so Hausdorff convergence is the same notion. The upper graphs are unbounded, and
`Metric.hausdorffDist` is `0` for sets at infinite extended distance, so convergence is stated
with the extended Hausdorff distance `Metric.hausdorffEDist` (no junk value):

* `GraphTendsto Ω u Ω' u'` (Def. 2.3 a): `Ū_k → Ū` in `hausdorffEDist`, where
  `Ū = closure (upperGraph Ω u)`;
* `DataTendsto Ω φ Ω' φ'` (Def. 2.3 b): `Φ_k → Φ` in `hausdorffEDist`, `Φ = dataGraph Ω φ`.

## Main results

* `tendsto_hausdorffEDist_closure_of_graphTendsto`: "In particular `Ω̄_k → Ω̄`" (Def. 2.3 a).
* `eventually_subset_of_graphTendsto`: compact subsets of the limit domain lie in `Ω_k` for
  large `k`.
* `tendstoUniformlyOn_of_graphTendsto`: the passage "graph convergence ⇒ uniform convergence on
  compact subsets of `Ω`" for uniformly bounded convex functions.
* `detHessian_of_graphTendsto`: the equation part of Proposition 2.4 (limits of solutions of
  `λ ≤ det D²u_k ≤ Λ` solve `λ ≤ det D²u ≤ Λ`), from the library's stability lemma
  `MongeAmpere.detHessian_of_tendstoUniformlyOn_of_eventually_subset`.

Generic lemmas on sequences of sets converging in `hausdorffEDist`
(`mem_of_frequently_of_tendsto_hausdorffEDist`, `exists_tendsto_of_tendsto_hausdorffEDist`) are
stated in any pseudo-emetric space.
-/

public section

open Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MongeAmpere.BoundaryViscosity

/-! ### Hausdorff convergence of sets in a pseudo-emetric space -/

section Generic

variable {α : Type*} [PseudoEMetricSpace α]

/-- If `A k → B` in the extended Hausdorff distance, `B` is closed, `p k → q` and `p k ∈ A k`
for infinitely many `k`, then `q ∈ B`. -/
theorem mem_of_frequently_of_tendsto_hausdorffEDist {A : ℕ → Set α} {B : Set α}
    (hB : IsClosed B) (h : Tendsto (fun k => hausdorffEDist (A k) B) atTop (𝓝 0))
    {p : ℕ → α} {q : α} (hp : Tendsto p atTop (𝓝 q)) (hmem : ∃ᶠ k in atTop, p k ∈ A k) :
    q ∈ B := by
  rw [mem_iff_infEDist_zero_of_closed hB]
  by_contra hne
  have hpos : 0 < infEDist q B := pos_iff_ne_zero.2 hne
  have h1 : Tendsto (fun k => edist q (p k) + hausdorffEDist (A k) B) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k => edist q (p k)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := q)).edist hp
      simpa using this
    simpa using h2.add h
  obtain ⟨k, hk, hlt⟩ := (hmem.and_eventually ((tendsto_order.1 h1).2 _ hpos)).exists
  have h3 : infEDist q B ≤ infEDist (p k) B + edist q (p k) := infEDist_le_infEDist_add_edist
  have h4 : infEDist (p k) B ≤ hausdorffEDist (A k) B := infEDist_le_hausdorffEDist_of_mem hk
  have : infEDist q B ≤ edist q (p k) + hausdorffEDist (A k) B := by
    calc infEDist q B ≤ infEDist (p k) B + edist q (p k) := h3
      _ ≤ hausdorffEDist (A k) B + edist q (p k) := by gcongr
      _ = edist q (p k) + hausdorffEDist (A k) B := add_comm _ _
  exact absurd hlt (not_lt.2 this)

/-- Constant-sequence form of `mem_of_frequently_of_tendsto_hausdorffEDist`. -/
theorem mem_of_frequently_mem_of_tendsto_hausdorffEDist {A : ℕ → Set α} {B : Set α}
    (hB : IsClosed B) (h : Tendsto (fun k => hausdorffEDist (A k) B) atTop (𝓝 0)) {q : α}
    (hmem : ∃ᶠ k in atTop, q ∈ A k) : q ∈ B :=
  mem_of_frequently_of_tendsto_hausdorffEDist hB h tendsto_const_nhds hmem

/-- If `A k → B` in the extended Hausdorff distance, every point of `B` is the limit of points
`p k ∈ A k` (for all large `k`). -/
theorem exists_tendsto_of_tendsto_hausdorffEDist {A : ℕ → Set α} {B : Set α}
    (h : Tendsto (fun k => hausdorffEDist (A k) B) atTop (𝓝 0)) {q : α} (hq : q ∈ B) :
    ∃ p : ℕ → α, (∀ᶠ k in atTop, p k ∈ A k) ∧ Tendsto p atTop (𝓝 q) := by
  set r : ℕ → ℝ≥0∞ := fun k => hausdorffEDist (A k) B + (k : ℝ≥0∞)⁻¹ with hr
  have key : ∀ k, hausdorffEDist (A k) B ≠ ⊤ → ∃ y ∈ A k, edist q y < r k := by
    intro k hk
    refine exists_edist_lt_of_hausdorffEDist_lt hq ?_
    rw [hausdorffEDist_comm]
    exact ENNReal.lt_add_right hk (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top k))
  classical
  let p : ℕ → α := fun k =>
    if hk : ∃ y ∈ A k, edist q y < r k then hk.choose else q
  have hfin : ∀ᶠ k in atTop, hausdorffEDist (A k) B ≠ ⊤ :=
    ((tendsto_order.1 h).2 1 one_pos).mono fun k hk => (hk.trans ENNReal.one_lt_top).ne
  have hp : ∀ᶠ k in atTop, p k ∈ A k ∧ edist q (p k) < r k := by
    filter_upwards [hfin] with k hk
    have hex := key k hk
    simp only [p, hex, ↓reduceDIte]
    exact hex.choose_spec
  have hr0 : Tendsto r atTop (𝓝 0) := by
    simpa using h.add ENNReal.tendsto_inv_nat_nhds_zero
  refine ⟨p, hp.mono fun k hk => hk.1, ?_⟩
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hr0
    (Eventually.of_forall fun _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) ?_
  filter_upwards [hp] with k hk
  rw [edist_comm]
  exact hk.2.le

/-- Projection to the first factor does not increase the extended Hausdorff distance. -/
theorem hausdorffEDist_image_fst_le {β : Type*} [PseudoEMetricSpace β] (A B : Set (α × β)) :
    hausdorffEDist (Prod.fst '' A) (Prod.fst '' B) ≤ hausdorffEDist A B := by
  have side : ∀ {S T : Set (α × β)}, ∀ x ∈ Prod.fst '' S,
      infEDist x (Prod.fst '' T) ≤ hausdorffEDist S T := by
    intro S T x hx
    obtain ⟨p, hp, rfl⟩ := hx
    refine le_trans ?_ (infEDist_le_hausdorffEDist_of_mem hp)
    refine le_infEDist.2 fun q hq => ?_
    refine (infEDist_le_edist_of_mem (mem_image_of_mem Prod.fst hq)).trans ?_
    rw [Prod.edist_eq]
    exact le_max_left _ _
  refine hausdorffEDist_le_of_infEDist (fun x hx => side x hx) fun x hx => ?_
  rw [hausdorffEDist_comm]
  exact side x hx

end Generic

variable {n : ℕ}

/-! ### Definition 2.3 -/

/-- **Savin, Definition 2.3 a)**: `u_k → u` (with `u_k : Ω_k → ℝ`, `u : Ω → ℝ`) if the closed
upper graphs converge, `Ū_k → Ū`, in the (extended) Hausdorff distance of
`EuclideanSpace ℝ (Fin n) × ℝ`. -/
@[expose] def GraphTendsto (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (Ω' : Set (EuclideanSpace ℝ (Fin n)))
    (u' : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Tendsto (fun k => hausdorffEDist (closure (upperGraph (Ω k) (u k)))
    (closure (upperGraph Ω' u'))) atTop (𝓝 0)

/-- **Savin, Definition 2.3 b)**: boundary data `φ_k : ∂Ω_k → ℝ ∪ {∞}` converge to
`φ : ∂Ω → ℝ ∪ {∞}` if their upper graphs `Φ_k = dataGraph Ω_k φ_k` converge to
`Φ = dataGraph Ω φ` in the (extended) Hausdorff distance. -/
@[expose] def DataTendsto (Ω : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EReal) (Ω' : Set (EuclideanSpace ℝ (Fin n)))
    (φ' : EuclideanSpace ℝ (Fin n) → EReal) : Prop :=
  Tendsto (fun k => hausdorffEDist (dataGraph (Ω k) (φ k)) (dataGraph Ω' φ')) atTop (𝓝 0)

/-! ### Upper graphs: elementary facts -/

/-- The upper graph of a convex function on a convex set is convex. -/
theorem convex_upperGraph {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ConvexOn ℝ Ω u) : Convex ℝ (upperGraph Ω u) :=
  hu.convex_epigraph

/-- The first coordinate of a point of `Ū` lies in `Ω̄`. -/
theorem fst_mem_closure_of_mem_closure_upperGraph {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : EuclideanSpace ℝ (Fin n) × ℝ}
    (hp : p ∈ closure (upperGraph Ω u)) : p.1 ∈ closure Ω := by
  have h := image_closure_subset_closure_image continuous_fst (mem_image_of_mem Prod.fst hp)
  refine closure_mono ?_ h
  rintro x ⟨q, hq, rfl⟩
  exact hq.1

/-- The projection of `Ū` to `ℝⁿ` has closure `Ω̄`. -/
theorem closure_image_fst_closure_upperGraph (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    closure (Prod.fst '' closure (upperGraph Ω u)) = closure Ω := by
  refine subset_antisymm ?_ (closure_mono ?_)
  · refine closure_minimal ?_ isClosed_closure
    rintro x ⟨p, hp, rfl⟩
    exact fst_mem_closure_of_mem_closure_upperGraph hp
  · intro x hx
    exact ⟨(x, u x), subset_closure ⟨hx, le_rfl⟩, rfl⟩

/-- At a point of an open set where `u` is continuous, the boundary value function is `u`. -/
theorem bdryValue_eq_of_mem {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω)
    (hu : ContinuousWithinAt u Ω x) : bdryValue Ω u x = (u x : EReal) := by
  have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hx)
  exact ((continuous_coe_real_ereal.tendsto (u x)).comp hu.tendsto).liminf_eq

/-- A point `(x, t)` of `Ū` over a point `x ∈ Ω` of continuity of `u` satisfies `u x ≤ t`. -/
theorem le_of_mem_closure_upperGraph {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {p : EuclideanSpace ℝ (Fin n) × ℝ}
    (hp : p ∈ closure (upperGraph Ω u)) (hx : p.1 ∈ Ω) (hu : ContinuousWithinAt u Ω p.1) :
    u p.1 ≤ p.2 := by
  obtain ⟨x, t⟩ := p
  have h := mem_closure_upperGraph_iff.1 hp
  rw [bdryValue_eq_of_mem hx hu] at h
  exact_mod_cast h

/-- A point `(x, t)` of `Ū` with `u` continuous on `Ω̄` satisfies `u x ≤ t`. -/
theorem le_of_mem_closure_upperGraph_of_continuousOn {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u (closure Ω))
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ closure (upperGraph Ω u)) : u p.1 ≤ p.2 := by
  obtain ⟨x, t⟩ := p
  have h := mem_closure_upperGraph_iff.1 hp
  rw [bdryValue_eq_of_continuousOn hu (fst_mem_closure_of_mem_closure_upperGraph hp)] at h
  exact_mod_cast h

/-! ### Convergence of the domains -/

/-- **Def. 2.3 a), "in particular `Ω̄_k → Ω̄`"**: graph convergence implies Hausdorff convergence
of the closed domains. -/
theorem tendsto_hausdorffEDist_closure_of_graphTendsto {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ} (h : GraphTendsto Ω u Ω' u') :
    Tendsto (fun k => hausdorffEDist (closure (Ω k)) (closure Ω')) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) fun k => ?_
  simp only
  rw [← closure_image_fst_closure_upperGraph (Ω k) (u k),
    ← closure_image_fst_closure_upperGraph Ω' u', hausdorffEDist_closure]
  exact hausdorffEDist_image_fst_le _ _

/-- The real Hausdorff distance between the closed domains tends to `0`. -/
theorem tendsto_hausdorffDist_closure_of_graphTendsto {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ} (h : GraphTendsto Ω u Ω' u') :
    Tendsto (fun k => hausdorffDist (closure (Ω k)) (closure Ω')) atTop (𝓝 0) := by
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_hausdorffEDist_closure_of_graphTendsto h)
  simpa [hausdorffDist, Function.comp_def] using this

/-- For an open convex set with nonempty interior, `interior Ω̄ = Ω`. -/
theorem interior_closure_eq_of_isOpen_convex {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hne : Ω.Nonempty) : interior (closure Ω) = Ω := by
  rw [hΩc.interior_closure_eq_interior_of_nonempty_interior (by rwa [hΩo.interior_eq]),
    hΩo.interior_eq]

/-- Under `Ω̄_k → Ω̄` (Hausdorff), every compact subset of the limit domain `Ω` lies in `Ω_k` for
all large `k` (the library's Lemma D (b)). -/
theorem eventually_subset_of_tendsto_hausdorffDist {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {Ω' : Set (EuclideanSpace ℝ (Fin n))} (hΩo : ∀ k, IsOpen (Ω k)) (hΩc : ∀ k, Convex ℝ (Ω k))
    (hΩne : ∀ k, (Ω k).Nonempty) (hΩb : ∀ k, Bornology.IsBounded (Ω k)) (hΩ'o : IsOpen Ω')
    (hΩ'c : Convex ℝ Ω') (hΩ'ne : Ω'.Nonempty) (hΩ'b : Bornology.IsBounded Ω')
    (h : Tendsto (fun k => hausdorffDist (closure (Ω k)) (closure Ω')) atTop (𝓝 0))
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsCompact F) (hFΩ : F ⊆ Ω') :
    ∀ᶠ k in atTop, F ⊆ Ω k := by
  have key := MongeAmpere.eventually_subset_interior_of_tendsto_hausdorffDist
    (K := fun k => closure (Ω k)) (L := closure Ω') (fun k => (hΩne k).closure)
    (fun k => (hΩb k).isCompact_closure) (fun k => (hΩc k).closure) hΩ'ne.closure
    hΩ'b.isCompact_closure hΩ'c.closure h hF
    (by rwa [interior_closure_eq_of_isOpen_convex hΩ'o hΩ'c hΩ'ne])
  refine key.mono fun k hk => ?_
  rwa [interior_closure_eq_of_isOpen_convex (hΩo k) (hΩc k) (hΩne k)] at hk

/-- Graph convergence: compact subsets of the limit domain lie in `Ω_k` for all large `k`. -/
theorem eventually_subset_of_graphTendsto {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ} (hΩo : ∀ k, IsOpen (Ω k)) (hΩc : ∀ k, Convex ℝ (Ω k))
    (hΩne : ∀ k, (Ω k).Nonempty) (hΩb : ∀ k, Bornology.IsBounded (Ω k)) (hΩ'o : IsOpen Ω')
    (hΩ'c : Convex ℝ Ω') (hΩ'ne : Ω'.Nonempty) (hΩ'b : Bornology.IsBounded Ω')
    (h : GraphTendsto Ω u Ω' u') {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsCompact F)
    (hFΩ : F ⊆ Ω') : ∀ᶠ k in atTop, F ⊆ Ω k :=
  eventually_subset_of_tendsto_hausdorffDist hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b
    (tendsto_hausdorffDist_closure_of_graphTendsto h) hF hFΩ

/-! ### Uniform convergence on compact subsets of the limit domain -/

/-- Lipschitz bound for a convex function bounded by `M` on a ball `B_r(z)`: on `B_{r/2}(z)` its
Lipschitz constant is at most `4M/r` (Mathlib's `ConvexOn.lipschitzOnWith_of_abs_le`). -/
theorem dist_le_of_convexOn_ball {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {z x y : EuclideanSpace ℝ (Fin n)} {r M : ℝ} (hr : 0 < r)
    (hf : ConvexOn ℝ U f) (hball : ball z r ⊆ U) (hM : ∀ a ∈ ball z r, |f a| ≤ M)
    (hx : x ∈ ball z (r / 2)) (hy : y ∈ ball z (r / 2)) :
    dist (f x) (f y) ≤ 4 * M / r * dist x y := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM z (mem_ball_self hr))
  have hL := (hf.subset hball (convex_ball z r)).lipschitzOnWith_of_abs_le (half_pos hr)
    (fun a ha => hM a (mem_ball.2 ha))
  have e : r - r / 2 = r / 2 := by ring
  rw [e] at hL
  have h1 := hL.dist_le_mul x hx y hy
  have hK : ((2 * M / (r / 2)).toNNReal : ℝ) = 4 * M / r := by
    rw [Real.coe_toNNReal _ (by positivity)]
    field_simp
    ring
  rwa [hK] at h1

/-- One-sided form of `dist_le_of_convexOn_ball`. -/
theorem le_add_of_convexOn_ball {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {z x y : EuclideanSpace ℝ (Fin n)} {r M : ℝ} (hr : 0 < r)
    (hf : ConvexOn ℝ U f) (hball : ball z r ⊆ U) (hM : ∀ a ∈ ball z r, |f a| ≤ M)
    (hx : x ∈ ball z (r / 2)) (hy : y ∈ ball z (r / 2)) :
    f x ≤ f y + 4 * M / r * dist x y := by
  have h := dist_le_of_convexOn_ball hr hf hball hM hx hy
  rw [Real.dist_eq] at h
  linarith [le_abs_self (f x - f y)]

/-- Under graph convergence, a point of the limit domain lies in `Ω_k` for all large `k`. -/
theorem eventually_mem_of_graphTendsto {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ} (hΩo : ∀ k, IsOpen (Ω k)) (hΩc : ∀ k, Convex ℝ (Ω k))
    (hΩne : ∀ k, (Ω k).Nonempty) (hΩb : ∀ k, Bornology.IsBounded (Ω k)) (hΩ'o : IsOpen Ω')
    (hΩ'c : Convex ℝ Ω') (hΩ'ne : Ω'.Nonempty) (hΩ'b : Bornology.IsBounded Ω')
    (h : GraphTendsto Ω u Ω' u') {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω') :
    ∀ᶠ k in atTop, x ∈ Ω k :=
  (eventually_subset_of_graphTendsto hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b h isCompact_singleton
    (singleton_subset_iff.2 hx)).mono fun _ hk => hk rfl

/-- Lower half of the pointwise convergence: `u x - ε < u_k x` for large `k`. -/
theorem eventually_sub_lt_of_graphTendsto {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ} (hΩo : ∀ k, IsOpen (Ω k)) (hΩc : ∀ k, Convex ℝ (Ω k))
    (hΩne : ∀ k, (Ω k).Nonempty) (hΩb : ∀ k, Bornology.IsBounded (Ω k)) (hΩ'o : IsOpen Ω')
    (hΩ'c : Convex ℝ Ω') (hΩ'ne : Ω'.Nonempty) (hΩ'b : Bornology.IsBounded Ω')
    (hu' : ConvexOn ℝ Ω' u') (h : GraphTendsto Ω u Ω' u') {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω') {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, u' x - ε < u k x := by
  have hxk := eventually_mem_of_graphTendsto hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b h hx
  by_contra hcon
  rw [not_eventually] at hcon
  have hfreq : ∃ᶠ k in atTop, (x, u' x - ε) ∈ closure (upperGraph (Ω k) (u k)) :=
    (hcon.and_eventually hxk).mono fun k hk => subset_closure ⟨hk.2, not_lt.1 hk.1⟩
  have hmem := mem_of_frequently_mem_of_tendsto_hausdorffEDist isClosed_closure h hfreq
  have h1 := le_of_mem_closure_upperGraph hmem hx ((hu'.continuousOn hΩ'o) x hx)
  dsimp only at h1
  linarith

/-- Upper half of the pointwise convergence: `u_k x < u x + ε` for large `k`. -/
theorem eventually_lt_add_of_graphTendsto {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hΩo : ∀ k, IsOpen (Ω k))
    (hΩc : ∀ k, Convex ℝ (Ω k)) (hΩne : ∀ k, (Ω k).Nonempty)
    (hΩb : ∀ k, Bornology.IsBounded (Ω k)) (hΩ'o : IsOpen Ω') (hΩ'c : Convex ℝ Ω')
    (hΩ'ne : Ω'.Nonempty) (hΩ'b : Bornology.IsBounded Ω') (hu : ∀ k, ConvexOn ℝ (Ω k) (u k))
    (hM : ∀ k, ∀ x ∈ Ω k, |u k x| ≤ M) (h : GraphTendsto Ω u Ω' u')
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω') {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, u k x < u' x + ε := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hΩ'o x hx
  set r := r₀ / 2 with hr
  have hr0 : 0 < r := half_pos hr₀
  have hcb : closedBall x r ⊆ Ω' := (closedBall_subset_ball (half_lt_self hr₀)).trans hball
  have hsub := eventually_subset_of_graphTendsto hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b h
    (isCompact_closedBall x r) hcb
  obtain ⟨q, hqmem, hq⟩ := exists_tendsto_of_tendsto_hausdorffEDist h
    (subset_closure (⟨hx, le_rfl⟩ : (x, u' x) ∈ upperGraph Ω' u'))
  have hq1 : Tendsto (fun k => (q k).1) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hq
  have hq2 : Tendsto (fun k => (q k).2) atTop (𝓝 (u' x)) := (continuous_snd.tendsto _).comp hq
  set L := 4 * M / r with hL
  have hg : Tendsto (fun k => (q k).2 + L * dist x (q k).1) atTop (𝓝 (u' x + L * 0)) := by
    have := (tendsto_const_nhds (x := x)).dist hq1
    rw [dist_self] at this
    exact hq2.add (this.const_mul L)
  rw [mul_zero, add_zero] at hg
  have hball2 : ∀ᶠ k in atTop, (q k).1 ∈ ball x (r / 2) :=
    hq1 (ball_mem_nhds x (half_pos hr0))
  filter_upwards [hsub, hqmem, hball2, (tendsto_order.1 hg).2 _ (lt_add_of_pos_right _ hε)]
    with k hk hqk hqb hlt
  have hbk : ball x r ⊆ Ω k := ball_subset_closedBall.trans hk
  have hqΩ : (q k).1 ∈ Ω k := hbk (ball_subset_ball (half_le_self hr0.le) hqb)
  have h1 : u k (q k).1 ≤ (q k).2 :=
    le_of_mem_closure_upperGraph hqk hqΩ (((hu k).continuousOn (hΩo k)) _ hqΩ)
  have h2 := le_add_of_convexOn_ball hr0 (hu k) hbk (fun a ha => hM k a (hbk ha))
    (mem_ball_self (half_pos hr0)) hqb
  linarith

/-- **Pointwise convergence**: `u_k x → u x` for every `x` in the limit domain. -/
theorem tendsto_apply_of_graphTendsto {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hΩo : ∀ k, IsOpen (Ω k))
    (hΩc : ∀ k, Convex ℝ (Ω k)) (hΩne : ∀ k, (Ω k).Nonempty)
    (hΩb : ∀ k, Bornology.IsBounded (Ω k)) (hΩ'o : IsOpen Ω') (hΩ'c : Convex ℝ Ω')
    (hΩ'ne : Ω'.Nonempty) (hΩ'b : Bornology.IsBounded Ω') (hu : ∀ k, ConvexOn ℝ (Ω k) (u k))
    (hu' : ConvexOn ℝ Ω' u') (hM : ∀ k, ∀ x ∈ Ω k, |u k x| ≤ M) (h : GraphTendsto Ω u Ω' u')
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω') :
    Tendsto (fun k => u k x) atTop (𝓝 (u' x)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have := eventually_sub_lt_of_graphTendsto hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b hu' h hx
      (sub_pos.2 ha)
    simpa using this
  · have := eventually_lt_add_of_graphTendsto hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b hu hM h hx
      (sub_pos.2 ha)
    simpa using this

/-- The limit of uniformly bounded functions is bounded by the same constant. -/
theorem abs_le_of_graphTendsto {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hΩo : ∀ k, IsOpen (Ω k))
    (hΩc : ∀ k, Convex ℝ (Ω k)) (hΩne : ∀ k, (Ω k).Nonempty)
    (hΩb : ∀ k, Bornology.IsBounded (Ω k)) (hΩ'o : IsOpen Ω') (hΩ'c : Convex ℝ Ω')
    (hΩ'ne : Ω'.Nonempty) (hΩ'b : Bornology.IsBounded Ω') (hu : ∀ k, ConvexOn ℝ (Ω k) (u k))
    (hu' : ConvexOn ℝ Ω' u') (hM : ∀ k, ∀ x ∈ Ω k, |u k x| ≤ M) (h : GraphTendsto Ω u Ω' u')
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω') : |u' x| ≤ M := by
  have hT := tendsto_apply_of_graphTendsto hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b hu hu' hM h hx
  refine le_of_tendsto hT.abs ?_
  filter_upwards [eventually_mem_of_graphTendsto hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b h hx]
    with k hk
  exact hM k x hk

/-- **Graph convergence implies uniform convergence on compact subsets** of the limit domain,
for uniformly bounded convex functions (the passage "graph convergence ⇒ locally uniform
convergence inside"). -/
theorem tendstoUniformlyOn_of_graphTendsto {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hΩo : ∀ k, IsOpen (Ω k))
    (hΩc : ∀ k, Convex ℝ (Ω k)) (hΩne : ∀ k, (Ω k).Nonempty)
    (hΩb : ∀ k, Bornology.IsBounded (Ω k)) (hΩ'o : IsOpen Ω') (hΩ'c : Convex ℝ Ω')
    (hΩ'ne : Ω'.Nonempty) (hΩ'b : Bornology.IsBounded Ω') (hu : ∀ k, ConvexOn ℝ (Ω k) (u k))
    (hu' : ConvexOn ℝ Ω' u') (hM : ∀ k, ∀ x ∈ Ω k, |u k x| ≤ M) (h : GraphTendsto Ω u Ω' u')
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsCompact F) (hFΩ : F ⊆ Ω') :
    TendstoUniformlyOn u u' atTop F := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨r, hr, hsub⟩ := hF.exists_cthickening_subset_open hΩ'o hFΩ
  obtain ⟨z₀, hz₀⟩ := hΩne 0
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 z₀ hz₀)
  set L := 4 * M / r with hL
  have hL0 : 0 ≤ L := by positivity
  set ρ := min (r / 2) (ε / (3 * (L + 1))) with hρ
  have hρ0 : 0 < ρ := lt_min (half_pos hr) (by positivity)
  have hLρ : L * ρ < ε / 3 := by
    have h1 : ρ ≤ ε / (3 * (L + 1)) := min_le_right _ _
    have h2 : L * ρ ≤ L * (ε / (3 * (L + 1))) := mul_le_mul_of_nonneg_left h1 hL0
    have h3 : L * (ε / (3 * (L + 1))) < ε / 3 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  obtain ⟨t, htF, htfin, hcover⟩ := hF.finite_cover_balls hρ0
  have hcb : ∀ z ∈ t, closedBall z r ⊆ Ω' := fun z hz =>
    (closedBall_subset_cthickening (htF hz) r).trans hsub
  have hall : ∀ᶠ k in atTop, ∀ z ∈ t, closedBall z r ⊆ Ω k ∧ dist (u k z) (u' z) < ε / 3 := by
    refine (eventually_all_finite htfin).2 fun z hz => ?_
    refine (eventually_subset_of_graphTendsto hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b h
      (isCompact_closedBall z r) (hcb z hz)).and ?_
    exact Metric.tendsto_nhds.1 (tendsto_apply_of_graphTendsto hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne
      hΩ'b hu hu' hM h (hcb z hz (mem_closedBall_self hr.le))) _ (by positivity)
  filter_upwards [hall] with k hk x hxF
  obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hcover hxF)
  obtain ⟨hzk, hdz⟩ := hk z hzt
  have hxz' : x ∈ ball z (r / 2) := ball_subset_ball (min_le_left _ _) hxz
  have hzz : z ∈ ball z (r / 2) := mem_ball_self (half_pos hr)
  have hdx : dist x z < ρ := hxz
  have hbk : ball z r ⊆ Ω k := ball_subset_closedBall.trans hzk
  have hb' : ball z r ⊆ Ω' := ball_subset_closedBall.trans (hcb z hzt)
  have h1 : dist (u k x) (u k z) ≤ L * dist x z :=
    dist_le_of_convexOn_ball hr (hu k) hbk (fun a ha => hM k a (hbk ha)) hxz' hzz
  have h2 : dist (u' x) (u' z) ≤ L * dist x z :=
    dist_le_of_convexOn_ball hr hu' hb' (fun a ha => abs_le_of_graphTendsto hΩo hΩc hΩne hΩb
      hΩ'o hΩ'c hΩ'ne hΩ'b hu hu' hM h (hb' ha)) hxz' hzz
  have h3 : L * dist x z ≤ L * ρ := mul_le_mul_of_nonneg_left hdx.le hL0
  calc dist (u' x) (u k x) ≤ dist (u' x) (u' z) + dist (u' z) (u k z) + dist (u k z) (u k x) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [dist_comm (u' z) (u k z), dist_comm (u k z) (u k x)]
        linarith
    _ = ε := by ring

/-! ### The equation passes to the limit (Proposition 2.4, interior part) -/

/-- **Savin, Proposition 2.4, equation part** (constant right-hand sides): if `u_k` are convex
solutions of `λ ≤ det D²u_k ≤ Λ` in `Ω_k`, uniformly bounded, and `u_k → u` in the sense of
Definition 2.3 with `u` convex on the open convex limit domain `Ω`, then `λ ≤ det D²u ≤ Λ` in
`Ω` in the viscosity sense. -/
theorem detHessian_of_graphTendsto {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {Ω' : Set (EuclideanSpace ℝ (Fin n))}
    {u' : EuclideanSpace ℝ (Fin n) → ℝ} {M lam Lam : ℝ} (hΩo : ∀ k, IsOpen (Ω k))
    (hΩc : ∀ k, Convex ℝ (Ω k)) (hΩne : ∀ k, (Ω k).Nonempty)
    (hΩb : ∀ k, Bornology.IsBounded (Ω k)) (hΩ'o : IsOpen Ω') (hΩ'c : Convex ℝ Ω')
    (hΩ'ne : Ω'.Nonempty) (hΩ'b : Bornology.IsBounded Ω') (hu : ∀ k, ConvexOn ℝ (Ω k) (u k))
    (hu' : ConvexOn ℝ Ω' u') (hM : ∀ k, ∀ x ∈ Ω k, |u k x| ≤ M) (h : GraphTendsto Ω u Ω' u')
    (hlam : 0 < lam) (hle : lam ≤ Lam) (hGE : ∀ k, MongeAmpere.DetHessianGE (Ω k) (u k) lam)
    (hLE : ∀ k, MongeAmpere.DetHessianLE (Ω k) (u k) Lam) :
    MongeAmpere.DetHessianGE Ω' u' lam ∧ MongeAmpere.DetHessianLE Ω' u' Lam :=
  MongeAmpere.detHessian_of_tendstoUniformlyOn_of_eventually_subset hΩ'o hlam hle hΩo
    (fun _ hF hFc => eventually_subset_of_graphTendsto hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b h
      hFc hF) hu hu'
    (fun _ hF hFc => tendstoUniformlyOn_of_graphTendsto hΩo hΩc hΩne hΩb hΩ'o hΩ'c hΩ'ne hΩ'b hu
      hu' hM h hFc hF) hGE hLE

end MongeAmpere.BoundaryViscosity

end
