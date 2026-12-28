/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Compactness.TruncatedUpperGraph
public import MongeAmpere.Convex.Blaschke

/-!
# Compactness of uniformly bounded convex functions with bounded boundary data

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §2, the Remark after Definition 2.3: "if `Ω_k`, `u_k`
are uniformly bounded then we can always extract a convergent subsequence `u_{k_m} → u`. Similarly,
if `Ω_k`, `φ_k` are uniformly bounded we can extract a convergent subsequence `φ_{k_m} → φ`."

## Construction

With `|u_k| ≤ M`, `-M ≤ φ_k ≤ M`, `Ω_k ⊆ B_R`, the truncations at height `M` of `Ū_k` (compact
convex) and of `Φ̄_k` (compact) lie in the box `B̄_R × [-M, M]`. One application of
`IsCompact.tendsto_subseq` in `NonemptyCompacts × NonemptyCompacts × B̄_R` (compactness of the
convex compact subsets of a compact set: the library's `MongeAmpere.isCompact_setOf_convex_subset`,
`F:blaschke`; of all compact subsets: Mathlib) extracts limits `L_G`, `L_D` of the truncations and
a limit `z` of the centres of the interior balls. The limit graph is
`upClosure L_G = closure (upperGraph Ω u)` for `Ω = interior (π L_G)` and `u = fibreInf L_G`
(`closure_upperGraph_fibreInf`; this needs `π L_G` to have interior, which comes from the uniform
interior balls `B_ϱ(z_k) ⊆ Ω_k`, an added hypothesis). The limit data graph is
`upClosure L_D = dataGraph Ω (fibreInfE L_D)` (`dataGraph_fibreInfE`), whose points lie over `∂Ω`
because compact subsets of `Ω` lie in `Ω_k` for large `k`.

## Main result

* `exists_subseq_graphTendsto`: the extraction.
-/

public section

open Set Filter Topology Metric
open scoped ENNReal NNReal

namespace MongeAmpere.BoundaryViscosity

variable {n : ℕ}

/-! ### Reconstruction of a function from a compact convex set -/

/-- The infimum of the fibre `{s : (x, s) ∈ L}`. -/
noncomputable def fibreInf (L : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  sInf {s | (x, s) ∈ L}

open Classical in
/-- The fibre infimum in `EReal`, `⊤` on empty fibres (boundary data). -/
noncomputable def fibreInfE (L : Set (EuclideanSpace ℝ (Fin n) × ℝ))
    (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  if ∃ s, (x, s) ∈ L then (fibreInf L x : EReal) else ⊤

theorem bddBelow_fibre {L : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hL : IsCompact L)
    (x : EuclideanSpace ℝ (Fin n)) : BddBelow {s | (x, s) ∈ L} :=
  (hL.image continuous_snd).bddBelow.mono fun s (hs : (x, s) ∈ L) =>
    (⟨(x, s), hs, rfl⟩ : s ∈ Prod.snd '' L)

/-- The fibre infimum is attained. -/
theorem mem_fibreInf {L : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hL : IsCompact L)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Prod.fst '' L) : (x, fibreInf L x) ∈ L := by
  obtain ⟨q, hq, rfl⟩ := hx
  have hcl : IsClosed {s | (q.1, s) ∈ L} :=
    hL.isClosed.preimage (by fun_prop : Continuous fun s : ℝ => (q.1, s))
  exact hcl.csInf_mem ⟨q.2, hq⟩ (bddBelow_fibre hL q.1)

theorem fibreInf_le {L : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hL : IsCompact L)
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ L) : fibreInf L p.1 ≤ p.2 :=
  csInf_le (bddBelow_fibre hL p.1) hp

theorem convex_image_fst {L : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hc : Convex ℝ L) :
    Convex ℝ (Prod.fst '' L) := by
  simpa using hc.linear_image (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)

/-- The fibre infimum of a compact convex set is convex on the interior of the projection. -/
theorem convexOn_fibreInf {L : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hL : IsCompact L)
    (hc : Convex ℝ L) : ConvexOn ℝ (interior (Prod.fst '' L)) (fibreInf L) := by
  refine ⟨(convex_image_fst hc).interior, fun x hx y hy α β hα hβ hαβ => ?_⟩
  have h1 := hc (mem_fibreInf hL (interior_subset hx)) (mem_fibreInf hL (interior_subset hy)) hα
    hβ hαβ
  have h2 := fibreInf_le hL h1
  simpa using h2

/-- **The limit set is a closed upper graph**: for `L` compact convex with `π L` of nonempty
interior, `closure (upperGraph (interior (π L)) (fibreInf L)) = upClosure L`. -/
theorem closure_upperGraph_fibreInf {L : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hL : IsCompact L)
    (hc : Convex ℝ L) (hint : (interior (Prod.fst '' L)).Nonempty) :
    closure (upperGraph (interior (Prod.fst '' L)) (fibreInf L)) = upClosure L := by
  ext p
  constructor
  · intro hp
    have hsub : upperGraph (interior (Prod.fst '' L)) (fibreInf L) ⊆ upClosure L :=
      fun p ⟨hx, hle⟩ => ⟨(p.1, fibreInf L p.1), mem_fibreInf hL (interior_subset hx), rfl, hle⟩
    exact closure_minimal hsub (isClosed_upClosure hL) hp
  · rintro ⟨q, hq, hq1, hq2⟩
    obtain ⟨x₀, hx₀⟩ := hint
    have hq₀ : (x₀, fibreInf L x₀) ∈ L := mem_fibreInf hL (interior_subset hx₀)
    set f : ℝ → EuclideanSpace ℝ (Fin n) × ℝ := fun θ =>
      ((1 - θ) • x₀ + θ • q.1, (1 - θ) * fibreInf L x₀ + θ * q.2 + (p.2 - q.2)) with hfdef
    have hf : Tendsto f (𝓝[<] 1) (𝓝 p) := by
      have hcont : Continuous f := by fun_prop
      have h1 : Tendsto f (𝓝[<] 1) (𝓝 (f 1)) :=
        (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      have h2 : f 1 = p := by
        simp only [hfdef, sub_self, zero_smul, one_smul, zero_add, zero_mul, one_mul,
          add_sub_cancel, hq1]
      rwa [h2] at h1
    refine mem_closure_of_tendsto hf ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with θ hθ
    have hθ0 : 0 < 1 - θ := by linarith [hθ.2]
    have hmemL := hc hq₀ hq hθ0.le hθ.1.le (by ring)
    have hx : (1 - θ) • x₀ + θ • q.1 ∈ interior (Prod.fst '' L) :=
      (convex_image_fst hc).combo_interior_closure_mem_interior hx₀
        (subset_closure ⟨q, hq, rfl⟩) hθ0 hθ.1.le (by ring)
    refine ⟨hx, ?_⟩
    have h1 := fibreInf_le hL hmemL
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h1
    simp only [hfdef]
    linarith

/-- **The limit data graph**: if the points of the compact set `L` lie over `∂Ω`, then
`dataGraph Ω (fibreInfE L) = upClosure L`. -/
theorem dataGraph_fibreInfE {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {L : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hL : IsCompact L)
    (hfr : ∀ q ∈ L, q.1 ∈ frontier Ω) : dataGraph Ω (fibreInfE L) = upClosure L := by
  ext p
  constructor
  · rintro ⟨_, hp2⟩
    by_cases hx : ∃ s, (p.1, s) ∈ L
    · simp only [fibreInfE, hx, ↓reduceIte] at hp2
      obtain ⟨s, hs⟩ := hx
      exact ⟨_, mem_fibreInf hL ⟨(p.1, s), hs, rfl⟩, rfl, EReal.coe_le_coe_iff.1 hp2⟩
    · simp only [fibreInfE, hx, ↓reduceIte] at hp2
      exact absurd hp2 (not_le.2 (EReal.coe_lt_top _))
  · rintro ⟨q, hq, hq1, hq2⟩
    refine ⟨by rw [← hq1]; exact hfr q hq, ?_⟩
    have hx : ∃ s, (p.1, s) ∈ L := ⟨q.2, by rw [← hq1]; exact hq⟩
    simp only [fibreInfE, hx, ↓reduceIte]
    have h1 := fibreInf_le hL hq
    rw [hq1] at h1
    exact_mod_cast h1.trans hq2

/-! ### Truncations lie in a fixed box -/

theorem fst_mem_frontier_of_mem_closure_dataGraph {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} {p : EuclideanSpace ℝ (Fin n) × ℝ}
    (hp : p ∈ closure (dataGraph Ω φ)) : p.1 ∈ frontier Ω :=
  closure_minimal (fun q (hq : q ∈ dataGraph Ω φ) => (hq.1 : q.1 ∈ frontier Ω))
    (isClosed_frontier.preimage continuous_fst) hp

theorem isClosed_trunc {H : ℝ} {A : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hA : IsClosed A) :
    IsClosed (trunc H A) :=
  hA.inter (isClosed_le continuous_snd continuous_const)

theorem convex_trunc {H : ℝ} {A : Set (EuclideanSpace ℝ (Fin n) × ℝ)} (hA : Convex ℝ A) :
    Convex ℝ (trunc H A) :=
  hA.inter ((convex_Iic H).linear_preimage (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ))

theorem trunc_closure_upperGraph_subset {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {R M : ℝ} (hΩR : Ω ⊆ ball 0 R)
    (hM : ∀ x ∈ Ω, -M ≤ u x) :
    trunc M (closure (upperGraph Ω u)) ⊆ closedBall 0 R ×ˢ Icc (-M) M := by
  have hsub : upperGraph Ω u ⊆ closedBall 0 R ×ˢ Ici (-M) := fun p ⟨hx, hle⟩ =>
    ⟨ball_subset_closedBall (hΩR hx), (hM p.1 hx).trans hle⟩
  have hcl := closure_minimal hsub (isClosed_closedBall.prod isClosed_Ici)
  rintro p ⟨hp, hpM⟩
  exact ⟨(hcl hp).1, (hcl hp).2, hpM⟩

theorem trunc_closure_dataGraph_subset {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → EReal} {R M : ℝ} (hΩR : Ω ⊆ ball 0 R)
    (hφ : ∀ z ∈ frontier Ω, ((-M : ℝ) : EReal) ≤ φ z) :
    trunc M (closure (dataGraph Ω φ)) ⊆ closedBall 0 R ×ˢ Icc (-M) M := by
  have hsub : dataGraph Ω φ ⊆ closedBall 0 R ×ˢ Ici (-M) := fun p ⟨hz, hle⟩ =>
    ⟨closure_ball_subset_closedBall (closure_mono hΩR (frontier_subset_closure hz)),
      EReal.coe_le_coe_iff.1 ((hφ p.1 hz).trans hle)⟩
  have hcl := closure_minimal hsub (isClosed_closedBall.prod isClosed_Ici)
  rintro p ⟨hp, hpM⟩
  exact ⟨(hcl hp).1, (hcl hp).2, hpM⟩

/-! ### The extraction -/

/-- **Savin, Remark after Definition 2.3 (compactness)**, with uniform interior balls. Let
`Ω_k ⊆ B_R` be open convex sets containing balls `B_ϱ(z_k)`, `u_k` convex on `Ω_k` with
`|u_k| ≤ M`, and `φ_k` boundary data with `-M ≤ φ_k ≤ M` on `∂Ω_k`. Then along a subsequence
`u_{ψ k} → u'` and `φ_{ψ k} → φ'` in the sense of Definition 2.3, for an open convex
`Ω' ⊆ B̄_R` containing a ball `B_ϱ(z₀)` and a convex `u'` on `Ω'`. -/
theorem exists_subseq_graphTendsto_dataTendsto [NeZero n]
    {Ω : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {u : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {φ : ℕ → EuclideanSpace ℝ (Fin n) → EReal}
    {R M ϱ : ℝ} {z : ℕ → EuclideanSpace ℝ (Fin n)} (hΩo : ∀ k, IsOpen (Ω k))
    (hΩc : ∀ k, Convex ℝ (Ω k)) (hΩR : ∀ k, Ω k ⊆ ball 0 R) (hϱ : 0 < ϱ)
    (hz : ∀ k, ball (z k) ϱ ⊆ Ω k) (hu : ∀ k, ConvexOn ℝ (Ω k) (u k))
    (hM : ∀ k, ∀ x ∈ Ω k, |u k x| ≤ M)
    (hφM : ∀ k, ∀ x ∈ frontier (Ω k), ((-M : ℝ) : EReal) ≤ φ k x ∧ φ k x ≤ M) :
    ∃ (ψ : ℕ → ℕ) (Ω' : Set (EuclideanSpace ℝ (Fin n))) (u' : EuclideanSpace ℝ (Fin n) → ℝ)
      (φ' : EuclideanSpace ℝ (Fin n) → EReal) (z₀ : EuclideanSpace ℝ (Fin n)),
      StrictMono ψ ∧ IsOpen Ω' ∧ Convex ℝ Ω' ∧ ball z₀ ϱ ⊆ Ω' ∧ Ω' ⊆ closedBall 0 R ∧
      ConvexOn ℝ Ω' u' ∧ GraphTendsto (fun k => Ω (ψ k)) (fun k => u (ψ k)) Ω' u' ∧
      DataTendsto (fun k => Ω (ψ k)) (fun k => φ (ψ k)) Ω' φ' := by
  have hΩne : ∀ k, (Ω k).Nonempty := fun k => ⟨z k, hz k (mem_ball_self hϱ)⟩
  have hΩb : ∀ k, Bornology.IsBounded (Ω k) := fun k => isBounded_ball.subset (hΩR k)
  have hup : ∀ k, ∀ x ∈ Ω k, u k x ≤ M := fun k x hx => (abs_le.1 (hM k x hx)).2
  have hlo : ∀ k, ∀ x ∈ Ω k, -M ≤ u k x := fun k x hx => (abs_le.1 (hM k x hx)).1
  have hBox : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ Icc (-M) M) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  set TG : ℕ → Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    fun k => trunc M (closure (upperGraph (Ω k) (u k))) with hTG
  set TD : ℕ → Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
    fun k => trunc M (closure (dataGraph (Ω k) (φ k))) with hTD
  have hTGB : ∀ k, TG k ⊆ closedBall 0 R ×ˢ Icc (-M) M :=
    fun k => trunc_closure_upperGraph_subset (hΩR k) (hlo k)
  have hTDB : ∀ k, TD k ⊆ closedBall 0 R ×ˢ Icc (-M) M :=
    fun k => trunc_closure_dataGraph_subset (hΩR k) fun x hx => (hφM k x hx).1
  have hTGc : ∀ k, IsCompact (TG k) :=
    fun k => hBox.of_isClosed_subset (isClosed_trunc isClosed_closure) (hTGB k)
  have hTDc : ∀ k, IsCompact (TD k) :=
    fun k => hBox.of_isClosed_subset (isClosed_trunc isClosed_closure) (hTDB k)
  have hTGne : ∀ k, (TG k).Nonempty := fun k => by
    obtain ⟨x, hx⟩ := hΩne k
    exact ⟨(x, M), subset_closure ⟨hx, hup k x hx⟩, by simp⟩
  have hTDne : ∀ k, (TD k).Nonempty := fun k => by
    obtain ⟨x, hx⟩ := hΩne k
    obtain ⟨y, hy⟩ := MongeAmpere.frontier_nonempty_of_ne_univ
      (MongeAmpere.ne_univ_of_isBounded (hΩb k)) hx
    exact ⟨(y, M), subset_closure ⟨hy, (hφM k y hy).2⟩, by simp⟩
  let KG : ℕ → TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin n) × ℝ) :=
    fun k => ⟨⟨TG k, hTGc k⟩, hTGne k⟩
  let KD : ℕ → TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin n) × ℝ) :=
    fun k => ⟨⟨TD k, hTDc k⟩, hTDne k⟩
  set S := {L : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin n) × ℝ) |
      Convex ℝ (L : Set (EuclideanSpace ℝ (Fin n) × ℝ)) ∧
        (L : Set (EuclideanSpace ℝ (Fin n) × ℝ)) ⊆ closedBall 0 R ×ˢ Icc (-M) M} ×ˢ
    ({L : TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin n) × ℝ) |
      (L : Set (EuclideanSpace ℝ (Fin n) × ℝ)) ⊆ closedBall 0 R ×ˢ Icc (-M) M} ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin n)) R) with hSdef
  have hS : IsCompact S := (MongeAmpere.isCompact_setOf_convex_subset hBox).prod
    ((TopologicalSpace.NonemptyCompacts.isCompact_subsets_of_isCompact hBox).prod
      (isCompact_closedBall _ _))
  have hmem : ∀ k, (KG k, KD k, z k) ∈ S := fun k =>
    ⟨⟨convex_trunc (convex_upperGraph (hu k)).closure, hTGB k⟩, hTDB k,
      ball_subset_closedBall (hΩR k (hz k (mem_ball_self hϱ)))⟩
  obtain ⟨⟨LG, LD, z₀⟩, ⟨⟨hLGc, hLGB⟩, hLDB, -⟩, ψ, hψ, hlim⟩ := hS.tendsto_subseq hmem
  have hG : Tendsto (fun k => hausdorffEDist (TG (ψ k)) (LG : Set _)) atTop (𝓝 0) :=
    tendsto_hausdorffEDist_of_tendsto_nonemptyCompacts
      (K := fun k => KG (ψ k)) ((continuous_fst.tendsto _).comp hlim)
  have hD : Tendsto (fun k => hausdorffEDist (TD (ψ k)) (LD : Set _)) atTop (𝓝 0) :=
    tendsto_hausdorffEDist_of_tendsto_nonemptyCompacts
      (K := fun k => KD (ψ k)) (((continuous_fst.comp continuous_snd).tendsto _).comp hlim)
  have hzlim : Tendsto (fun k => z (ψ k)) atTop (𝓝 z₀) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  -- the limit graph
  have hLGup : IsUpBelow M (LG : Set (EuclideanSpace ℝ (Fin n) × ℝ)) :=
    isUpBelow_of_tendsto (T := fun k => TG (ψ k))
      (fun k => (isUpFull_closure_upperGraph (hup (ψ k))).isUpBelow_trunc)
      LG.isCompact.isClosed (fun q hq => (hLGB hq).2.2) hG
  have hball : ball z₀ ϱ ⊆ Prod.fst '' (LG : Set (EuclideanSpace ℝ (Fin n) × ℝ)) := by
    intro x hx
    have hd : Tendsto (fun k => dist x (z (ψ k))) atTop (𝓝 (dist x z₀)) :=
      tendsto_const_nhds.dist hzlim
    have hev : ∀ᶠ k in atTop, x ∈ Ω (ψ k) := by
      filter_upwards [(tendsto_order.1 hd).2 ϱ (mem_ball.1 hx)] with k hk
      exact hz (ψ k) (mem_ball.2 hk)
    refine ⟨(x, M), mem_of_frequently_mem_of_tendsto_hausdorffEDist LG.isCompact.isClosed hG
      (hev.mono fun k hk => ?_).frequently, rfl⟩
    exact ⟨subset_closure ⟨hk, hup (ψ k) x hk⟩, by simp⟩
  set Ω' := interior (Prod.fst '' (LG : Set (EuclideanSpace ℝ (Fin n) × ℝ))) with hΩ'
  have hballΩ' : ball z₀ ϱ ⊆ Ω' := interior_maximal hball isOpen_ball
  have hΩ'ne : Ω'.Nonempty := ⟨z₀, hballΩ' (mem_ball_self hϱ)⟩
  have hΩ'c : Convex ℝ Ω' := (convex_image_fst hLGc).interior
  have hΩ'R : Ω' ⊆ closedBall 0 R :=
    interior_subset.trans (image_subset_iff.2 fun q hq => (hLGB hq).1)
  have hΩ'b : Bornology.IsBounded Ω' := isBounded_closedBall.subset hΩ'R
  have hcl := closure_upperGraph_fibreInf LG.isCompact hLGc hΩ'ne
  have hGT : GraphTendsto (fun k => Ω (ψ k)) (fun k => u (ψ k)) Ω' (fibreInf LG) := by
    unfold GraphTendsto
    rw [hcl]
    exact tendsto_hausdorffEDist_upClosure
      (A := fun k => closure (upperGraph (Ω (ψ k)) (u (ψ k))))
      (fun k => isUpFull_closure_upperGraph (hup (ψ k))) hLGup hG
  -- the limit data
  have hφup : ∀ k, ∀ x ∈ frontier (Ω k), φ k x ≤ M := fun k x hx => (hφM k x hx).2
  have hLDup : IsUpBelow M (LD : Set (EuclideanSpace ℝ (Fin n) × ℝ)) :=
    isUpBelow_of_tendsto (T := fun k => TD (ψ k))
      (fun k => (isUpFull_closure_dataGraph (hφup (ψ k))).isUpBelow_trunc)
      LD.isCompact.isClosed (fun q hq => (hLDB hq).2.2) hD
  have hfr : ∀ q ∈ (LD : Set (EuclideanSpace ℝ (Fin n) × ℝ)), q.1 ∈ frontier Ω' := by
    intro q hq
    obtain ⟨p, hpmem, hp⟩ := exists_tendsto_of_tendsto_hausdorffEDist hD hq
    have hp1 : Tendsto (fun k => (p k).1) atTop (𝓝 q.1) := (continuous_fst.tendsto _).comp hp
    have hpfr : ∀ᶠ k in atTop, (p k).1 ∈ frontier (Ω (ψ k)) :=
      hpmem.mono fun k hk => fst_mem_frontier_of_mem_closure_dataGraph hk.1
    rw [isOpen_interior.frontier_eq]
    refine ⟨mem_of_frequently_of_tendsto_hausdorffEDist isClosed_closure
      (tendsto_hausdorffEDist_closure_of_graphTendsto hGT) hp1
      (hpfr.mono fun k hk => frontier_subset_closure hk).frequently, fun hqΩ => ?_⟩
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 isOpen_interior _ hqΩ
    have hK : closedBall q.1 (r / 2) ⊆ Ω' :=
      (closedBall_subset_ball (half_lt_self hr)).trans hrΩ
    have hev := eventually_subset_of_graphTendsto (fun k => hΩo (ψ k)) (fun k => hΩc (ψ k))
      (fun k => hΩne (ψ k)) (fun k => hΩb (ψ k)) isOpen_interior hΩ'c hΩ'ne hΩ'b hGT
      (isCompact_closedBall _ _) hK
    have hnear : ∀ᶠ k in atTop, (p k).1 ∈ closedBall q.1 (r / 2) :=
      hp1 (closedBall_mem_nhds _ (half_pos hr))
    obtain ⟨k, hk1, hk2, hk3⟩ := (hev.and (hnear.and hpfr)).exists
    rw [(hΩo (ψ k)).frontier_eq] at hk3
    exact hk3.2 (hk1 hk2)
  have hDT : DataTendsto (fun k => Ω (ψ k)) (fun k => φ (ψ k)) Ω' (fibreInfE LD) := by
    unfold DataTendsto
    rw [dataGraph_fibreInfE LD.isCompact hfr]
    have := tendsto_hausdorffEDist_upClosure
      (A := fun k => closure (dataGraph (Ω (ψ k)) (φ (ψ k))))
      (fun k => isUpFull_closure_dataGraph (hφup (ψ k))) hLDup hD
    simpa only [hausdorffEDist_closure_left] using this
  exact ⟨ψ, Ω', fibreInf LG, fibreInfE LD, z₀, hψ, isOpen_interior, hΩ'c, hballΩ', hΩ'R,
    convexOn_fibreInf LG.isCompact hLGc, hGT, hDT⟩

end MongeAmpere.BoundaryViscosity

end
