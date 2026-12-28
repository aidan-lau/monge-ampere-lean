/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import MongeAmpere.Statements.StrictConvexity.ConvexEnvelope
public import MongeAmpere.Convex.ConvexGeometry

/-!
# The convex envelope of boundary data: basic API and Lemma L

Basic API for the public definition `MongeAmpere.convexEnvelope` (the convex envelope `Γ(f)` of
§1.4) and Lemma L (`lem:L`).

An affine function `L` is represented by a pair `(p, a)`, `L x = ⟪p, x⟫ + a`; it is *admissible*
for `(Ω, f)` if `L ≤ f` on `frontier Ω`.

## Main results

* `MongeAmpere.le_convexEnvelope`, `MongeAmpere.lt_convexEnvelope_iff`,
  `MongeAmpere.convexEnvelope_le_iff`: the supremum characterisation.
* `MongeAmpere.le_convexEnvelope_of_forall_le`, `MongeAmpere.convexEnvelope_le_of_forall_le`
  (`lem:L`): `min f ≤ Γ(f) ≤ max f`, in the form "every lower (upper) bound of `f` on `∂Ω` is a
  lower (upper) bound of `Γ(f)`".
* `MongeAmpere.coe_toReal_convexEnvelope`: `Γ(f)` is finite on `closure Ω`.
* `MongeAmpere.convexOn_toReal_convexEnvelope` (`lem:L`): `Γ(f)` is convex on `closure Ω`.
* `MongeAmpere.le_convexEnvelope_of_convexOn` (`lem:L`): `u ≤ Γ(f)` on `Ω`.
* `MongeAmpere.convexEnvelope_le_of_mem_frontier` (`lem:L`): `Γ(f) ≤ f` on `∂Ω`.

The hypothesis `[NeZero n]` on the upper bound and on convexity excludes the degenerate space
`ℝ⁰`, in which a nonempty bounded open set has empty frontier and `Γ(f) = ⊤`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} {f u : EuclideanSpace ℝ (Fin n) → ℝ}

/-! ### The supremum characterisation -/

/-- An admissible affine function lies below the convex envelope. -/
theorem le_convexEnvelope {p : EuclideanSpace ℝ (Fin n)} {a : ℝ}
    (h : ∀ z ∈ frontier Ω, ⟪p, z⟫_ℝ + a ≤ f z) (x : EuclideanSpace ℝ (Fin n)) :
    ((⟪p, x⟫_ℝ + a : ℝ) : EReal) ≤ convexEnvelope Ω f x :=
  le_iSup₂ (f := fun (L : EuclideanSpace ℝ (Fin n) × ℝ)
    (_ : ∀ z ∈ frontier Ω, ⟪L.1, z⟫_ℝ + L.2 ≤ f z) => ((⟪L.1, x⟫_ℝ + L.2 : ℝ) : EReal)) (p, a) h

/-- `c < Γ(f)(x)` iff some admissible affine function exceeds `c` at `x`. -/
theorem lt_convexEnvelope_iff {x : EuclideanSpace ℝ (Fin n)} {c : EReal} :
    c < convexEnvelope Ω f x ↔ ∃ (p : EuclideanSpace ℝ (Fin n)) (a : ℝ),
      (∀ z ∈ frontier Ω, ⟪p, z⟫_ℝ + a ≤ f z) ∧ c < ((⟪p, x⟫_ℝ + a : ℝ) : EReal) := by
  simp only [convexEnvelope, lt_iSup_iff, Prod.exists, exists_prop]

/-- `Γ(f)(x) ≤ c` iff every admissible affine function is at most `c` at `x`. -/
theorem convexEnvelope_le_iff {x : EuclideanSpace ℝ (Fin n)} {c : EReal} :
    convexEnvelope Ω f x ≤ c ↔ ∀ (p : EuclideanSpace ℝ (Fin n)) (a : ℝ),
      (∀ z ∈ frontier Ω, ⟪p, z⟫_ℝ + a ≤ f z) → ((⟪p, x⟫_ℝ + a : ℝ) : EReal) ≤ c := by
  simp only [convexEnvelope, iSup_le_iff, Prod.forall]

/-! ### Lemma L -/

/-- **Lemma L** (`lem:L`), lower bound `min_{∂Ω} f ≤ Γ(f)`: a lower bound of `f` on `∂Ω` is a
lower bound of `Γ(f)` everywhere (the constant is admissible). -/
theorem le_convexEnvelope_of_forall_le {m : ℝ} (hm : ∀ z ∈ frontier Ω, m ≤ f z)
    (x : EuclideanSpace ℝ (Fin n)) : (m : EReal) ≤ convexEnvelope Ω f x := by
  have h := le_convexEnvelope (Ω := Ω) (f := f) (p := 0) (a := m)
    (fun z hz => by simpa using hm z hz) x
  simpa using h

/-- A nonzero vector of `ℝⁿ`, `n ≠ 0`. -/
private theorem exists_ne_zero_vector (n : ℕ) [NeZero n] :
    ∃ v : EuclideanSpace ℝ (Fin n), v ≠ 0 := by
  refine ⟨EuclideanSpace.single 0 1, fun h => ?_⟩
  have := congrArg (fun w : EuclideanSpace ℝ (Fin n) => w 0) h
  simp at this

/-- A point of the closure of a bounded set of `ℝⁿ`, `n ≠ 0`, lies on a segment whose endpoints
`x + t₁ • v`, `x - t₂ • v` are frontier points (part of `F:body`: `closure Ω = conv ∂Ω`). -/
theorem exists_add_smul_mem_frontier_of_mem_closure [NeZero n]
    (hΩ_bdd : Bornology.IsBounded Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    ∃ (v : EuclideanSpace ℝ (Fin n)) (t₁ t₂ : ℝ), 0 ≤ t₁ ∧ 0 ≤ t₂ ∧
      x + t₁ • v ∈ frontier Ω ∧ x + t₂ • -v ∈ frontier Ω := by
  obtain ⟨v, hv⟩ := exists_ne_zero_vector n
  obtain ⟨t₁, ht₁, h₁⟩ := exists_nonneg_add_smul_mem_frontier hΩ_bdd.isCompact_closure hx hv
  obtain ⟨t₂, ht₂, h₂⟩ := exists_nonneg_add_smul_mem_frontier hΩ_bdd.isCompact_closure hx
    (neg_ne_zero.2 hv)
  exact ⟨v, t₁, t₂, ht₁, ht₂, frontier_closure_subset h₁, frontier_closure_subset h₂⟩

/-- **Lemma L** (`lem:L`), upper bound `Γ(f) ≤ max_{∂Ω} f` on `closure Ω`: an upper bound of `f`
on `∂Ω` is an upper bound of `Γ(f)` on the closure of the bounded set `Ω`. -/
theorem convexEnvelope_le_of_forall_le [NeZero n] (hΩ_bdd : Bornology.IsBounded Ω) {M : ℝ}
    (hM : ∀ z ∈ frontier Ω, f z ≤ M) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    convexEnvelope Ω f x ≤ (M : EReal) := by
  obtain ⟨v, t₁, t₂, ht₁, ht₂, h₁, h₂⟩ := exists_add_smul_mem_frontier_of_mem_closure hΩ_bdd hx
  rw [convexEnvelope_le_iff]
  intro p a hpa
  rw [EReal.coe_le_coe_iff]
  have e₁ := (hpa _ h₁).trans (hM _ h₁)
  have e₂ := (hpa _ h₂).trans (hM _ h₂)
  simp only [inner_add_right, real_inner_smul_right, inner_neg_right] at e₁ e₂
  rcases le_total 0 ⟪p, v⟫_ℝ with h | h
  · nlinarith [mul_nonneg ht₁ h]
  · nlinarith [mul_nonneg ht₂ (neg_nonneg.2 h)]

/-- Continuous boundary data on the frontier of a bounded set are bounded. -/
theorem exists_forall_mem_frontier_le_and_le (hΩ_bdd : Bornology.IsBounded Ω)
    (hf : ContinuousOn f (frontier Ω)) :
    ∃ m M : ℝ, ∀ z ∈ frontier Ω, m ≤ f z ∧ f z ≤ M := by
  have hK : IsCompact (frontier Ω) :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨m, hm⟩ := hK.bddBelow_image hf
  obtain ⟨M, hM⟩ := hK.bddAbove_image hf
  exact ⟨m, M, fun z hz => ⟨hm (mem_image_of_mem f hz), hM (mem_image_of_mem f hz)⟩⟩

/-- For a bounded set `Ω ⊆ ℝⁿ`, `n ≠ 0`, and continuous boundary data, `Γ(f)` is finite on
`closure Ω` (`lem:L`). -/
theorem coe_toReal_convexEnvelope [NeZero n] (hΩ_bdd : Bornology.IsBounded Ω)
    (hf : ContinuousOn f (frontier Ω)) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) :
    ((convexEnvelope Ω f x).toReal : EReal) = convexEnvelope Ω f x := by
  obtain ⟨m, M, hmM⟩ := exists_forall_mem_frontier_le_and_le hΩ_bdd hf
  have h₁ := le_convexEnvelope_of_forall_le (fun z hz => (hmM z hz).1) x
  have h₂ := convexEnvelope_le_of_forall_le hΩ_bdd (fun z hz => (hmM z hz).2) hx
  refine EReal.coe_toReal (fun h => ?_) (fun h => ?_)
  · rw [h] at h₂
    exact EReal.coe_ne_top M (top_le_iff.1 h₂)
  · rw [h] at h₁
    exact EReal.coe_ne_bot m (le_bot_iff.1 h₁)

/-- **Lemma L** (`lem:L`), convexity: for a bounded convex domain `Ω` and continuous boundary
data `f`, the (real-valued) convex envelope `Γ(f)` is convex on `closure Ω`. -/
theorem convexOn_toReal_convexEnvelope [NeZero n] (hΩ_conv : Convex ℝ Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hf : ContinuousOn f (frontier Ω)) :
    ConvexOn ℝ (closure Ω) fun x => (convexEnvelope Ω f x).toReal := by
  refine ⟨hΩ_conv.closure, fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a • x + b • y ∈ closure Ω := hΩ_conv.closure hx hy ha hb hab
  have ex := coe_toReal_convexEnvelope hΩ_bdd hf hx
  have ey := coe_toReal_convexEnvelope hΩ_bdd hf hy
  have exy := coe_toReal_convexEnvelope hΩ_bdd hf hxy
  have key : convexEnvelope Ω f (a • x + b • y) ≤
      ((a • (convexEnvelope Ω f x).toReal + b • (convexEnvelope Ω f y).toReal : ℝ) : EReal) := by
    rw [convexEnvelope_le_iff]
    intro p c hpc
    have h₁ := le_convexEnvelope hpc x
    have h₂ := le_convexEnvelope hpc y
    rw [← ex, EReal.coe_le_coe_iff] at h₁
    rw [← ey, EReal.coe_le_coe_iff] at h₂
    rw [EReal.coe_le_coe_iff]
    have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
  rw [← exy, EReal.coe_le_coe_iff] at key
  exact key

/-- (F1) (`F:conv`): a convex function on an open set has a supporting affine function at every
point. -/
private theorem exists_forall_add_inner_le (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Ω) :
    ∃ p : EuclideanSpace ℝ (Fin n), ∀ x ∈ Ω, u x₀ + ⟪p, x - x₀⟫_ℝ ≤ u x := by
  have hcont : ContinuousOn u Ω := hu.continuousOn hΩ
  obtain ⟨A, hA⟩ : ∃ A : Set (EuclideanSpace ℝ (Fin n) × ℝ), A = {z | z.1 ∈ Ω ∧ u z.1 < z.2} :=
    ⟨_, rfl⟩
  have hAc : Convex ℝ A := hA ▸ hu.convex_strict_epigraph
  have hAo : IsOpen A := by
    have hc : ContinuousOn (fun z : EuclideanSpace ℝ (Fin n) × ℝ => z.2 - u z.1)
        (Prod.fst ⁻¹' Ω) :=
      continuousOn_snd.sub (hcont.comp continuousOn_fst fun z hz => hz)
    have := hc.isOpen_inter_preimage (hΩ.preimage continuous_fst) (isOpen_Ioi (a := 0))
    convert this using 1
    ext z
    simp [hA, sub_pos]
  have hnot : (x₀, u x₀) ∉ A := fun h => by
    rw [hA] at h
    exact lt_irrefl _ h.2
  obtain ⟨g, hg⟩ := geometric_hahn_banach_open_point hAc hAo hnot
  obtain ⟨c, hc⟩ : ∃ c, c = g (0, 1) := ⟨_, rfl⟩
  have hsplit : ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ), g (x, t) = g (x, 0) + t * c := by
    intro x t
    have : (x, t) = (x, (0 : ℝ)) + t • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul, smul_eq_mul, hc]
  have hmem : ∀ x ∈ Ω, ∀ δ > 0, (x, u x + δ) ∈ A := fun x hx δ hδ => by
    rw [hA]
    exact ⟨hx, by simp [hδ]⟩
  have hc0 : c < 0 := by
    have := hg _ (hmem x₀ hx₀ 1 one_pos)
    rw [hsplit, hsplit x₀ (u x₀)] at this
    nlinarith
  have key : ∀ x ∈ Ω, g (x, 0) + u x * c ≤ g (x₀, 0) + u x₀ * c := by
    intro x hx
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨gap, hgap⟩ : ∃ gap, gap = g (x, 0) + u x * c - (g (x₀, 0) + u x₀ * c) := ⟨_, rfl⟩
    have hgpos : 0 < gap := by rw [hgap]; linarith
    have hδ : 0 < gap / (2 * -c) := div_pos hgpos (by linarith)
    have := hg _ (hmem x hx _ hδ)
    rw [hsplit, hsplit x₀ (u x₀)] at this
    have e : gap / (2 * -c) * c = -gap / 2 := by
      rw [div_mul_eq_mul_div, div_eq_div_iff (by linarith) two_ne_zero]
      ring
    nlinarith
  obtain ⟨φ, hφ⟩ : ∃ φ : StrongDual ℝ (EuclideanSpace ℝ (Fin n)), ∀ v, φ v = g (v, 0) :=
    ⟨g.comp (ContinuousLinearMap.inl ℝ _ ℝ), fun v => rfl⟩
  refine ⟨(-c)⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm φ, ?_⟩
  intro x hx
  have h1 : g (x - x₀, 0) = g (x, 0) - g (x₀, 0) := by
    rw [← map_sub]
    simp
  rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, hφ, h1]
  have h2 := key x hx
  have hc' : 0 < -c := by linarith
  have h3 : (-c)⁻¹ * (g (x, 0) - g (x₀, 0)) ≤ u x - u x₀ := by
    rw [inv_mul_le_iff₀ hc']
    linarith
  linarith

/-- An affine function below `u` on `Ω` is below `u` on `closure Ω`, for `u` continuous on
`closure Ω` (`lem:L`: "`L ≤ u` on `closure Ω` by continuity"). -/
theorem affine_le_of_mem_closure (hu_cont : ContinuousOn u (closure Ω))
    {p : EuclideanSpace ℝ (Fin n)} {a : ℝ} (h : ∀ x ∈ Ω, ⟪p, x⟫_ℝ + a ≤ u x)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure Ω) : ⟪p, x⟫_ℝ + a ≤ u x :=
  le_on_closure h (by fun_prop) hu_cont hx

/-- **Lemma L** (`lem:L`), `u ≤ Γ(f)` on `Ω`: if `u` is continuous on `closure Ω`, convex on the
open set `Ω`, and `u = f` on `∂Ω`, then `u ≤ Γ(f)` on `Ω`. -/
theorem le_convexEnvelope_of_convexOn (hΩ_open : IsOpen Ω)
    (hu_cont : ContinuousOn u (closure Ω)) (hu_conv : ConvexOn ℝ Ω u)
    (hu_bd : ∀ z ∈ frontier Ω, u z = f z) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    (u x : EReal) ≤ convexEnvelope Ω f x := by
  obtain ⟨p, hp⟩ := exists_forall_add_inner_le hΩ_open hu_conv hx
  have hadm : ∀ z ∈ Ω, ⟪p, z⟫_ℝ + (u x - ⟪p, x⟫_ℝ) ≤ u z := fun z hz => by
    have := hp z hz
    rw [inner_sub_right] at this
    linarith
  have h := le_convexEnvelope (Ω := Ω) (f := f) (p := p) (a := u x - ⟪p, x⟫_ℝ)
    (fun z hz => hu_bd z hz ▸ affine_le_of_mem_closure hu_cont hadm (frontier_subset_closure hz))
    x
  rwa [add_sub_cancel] at h

/-- **Lemma L** (`lem:L`), `Γ(f) ≤ f` on `∂Ω`. -/
theorem convexEnvelope_le_of_mem_frontier {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ frontier Ω) : convexEnvelope Ω f z ≤ (f z : EReal) := by
  rw [convexEnvelope_le_iff]
  exact fun p a hpa => EReal.coe_le_coe_iff.2 (hpa z hz)

end MongeAmpere

end
