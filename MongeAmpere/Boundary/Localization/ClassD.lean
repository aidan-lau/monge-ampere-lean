/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Compactness.CompactnessOfSolutions

/-!
# Savin's classes `D^σ_μ(a₁, …, a_{n-1})` and `D⁰_μ(a₁, …, a_k, ∞, …, ∞)`

Source: O. Savin, *Pointwise `C^{2,α}` estimates at the boundary for the Monge–Ampère equation*,
JAMS 2013 (arXiv 1101.5436), §5, (5.1)–(5.11), p. 16–17.

## Encoding

The space is `ℝⁿ = EuclideanSpace ℝ (Fin (m + 1))` (`n = m + 1`); `x_n = x (Fin.last m)` (`xn`)
and the tangential coordinates are `x (Fin.castSucc i)`, `i : Fin m`.

The weights `a₁, …, a_{n-1}` are elements of `EReal`; `a i = ⊤` is Savin's `a_i = ∞`. One
predicate `IsClassD μ σ lam Lam a Ω u φ G` covers both families:

* `D^σ_μ(a)` (Savin (5.1)–(5.7)) is `IsClassD μ σ … a …` with all `a i` finite, plus the graph
  condition on `G` (`IsClassDSigma`);
* `D⁰_μ(a₁, …, a_k, ∞, …, ∞)` (Savin (5.8)–(5.11)) is `IsClassD μ 0 … a …` with `a i = ⊤` exactly
  for the coordinates Savin calls `x_{k+1}, …, x_{n-1}` (`IsClassD0`). With `σ = 0` the set `G`
  lies in `{x_n = 0}`, and the condition `Flat a x` (`x_i = 0` when `a_i = ∞`) is (5.8).

With `finSq a x = ∑_{a_i < ∞} a_i² x_i²`, the conditions on `G` and on the data are, verbatim:
`G ⊆ {μ ∑ a_i² x_i² ≤ 1}`, `{μ⁻¹ ∑ a_i² x_i² ≤ 1} ⊆ π_n(G)` (inner ellipsoid, flat coordinates
`0`), `φ = 1` on `∂Ω \ G`, `μ ∑ a_i² x_i² ≤ φ ≤ min{1, μ⁻¹ ∑ a_i² x_i²}` on `G`. Boundary values
are in the sense of Definition 2.5 (`HasBdryData`).

Deviations (recorded):

* Savin orders `a₁ ≤ … ≤ a_{n-1}` and requires `a₁ ≥ μ`; we keep `μ ≤ a_i` and drop the order
  (it only fixes which coordinates are the infinite ones). Consumers may add it.
* (5.3) is required for `0 < h ≤ 1`; sections are `S_h = {x ∈ Ω : u x < h}` (`sect`).
* `B⁺_{1/μ}` is encoded by `Ω ⊆ B_{1/μ}` and `x_n ≥ 0` on `Ω`.
* The quantity `b(h) = h^{-1/2} sup_{S_h} x_n` is `bOf Ω u h` (real `sSup`).
-/

public section

open Set Filter Topology Metric MeasureTheory

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ}

/-- The ambient space `ℝⁿ`, `n = m + 1`. -/
abbrev Ep (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-- The normal coordinate `x_n`. -/
@[expose] def xn (x : Ep m) : ℝ := x (Fin.last m)

/-- The unit normal vector `e_n`. -/
@[expose] noncomputable def en (m : ℕ) : Ep m := EuclideanSpace.single (Fin.last m) 1

/-- The tangential part `x' = x - x_n e_n` (as a vector of `ℝⁿ` with last coordinate `0`). -/
@[expose] noncomputable def tanPart (x : Ep m) : Ep m := x - xn x • en m

/-- `∑_{a_i < ∞} a_i² x_i²` over the tangential coordinates. -/
@[expose] noncomputable def finSq (a : Fin m → EReal) (x : Ep m) : ℝ :=
  ∑ i, if a i = ⊤ then 0 else (a i).toReal ^ 2 * x (Fin.castSucc i) ^ 2

/-- Savin (5.8): `x_i = 0` for every coordinate with `a_i = ∞`. -/
@[expose] def Flat (a : Fin m → EReal) (x : Ep m) : Prop :=
  ∀ i, a i = ⊤ → x (Fin.castSucc i) = 0

/-- The section `S_h = {x ∈ Ω : u x < h}`. -/
@[expose] def sect (Ω : Set (Ep m)) (u : Ep m → ℝ) (h : ℝ) : Set (Ep m) := {x | x ∈ Ω ∧ u x < h}

/-- Savin's `b(h) = h^{-1/2} sup_{S_h} x_n`. -/
@[expose] noncomputable def bOf (Ω : Set (Ep m)) (u : Ep m → ℝ) (h : ℝ) : ℝ :=
  sSup (xn '' sect Ω u h) / Real.sqrt h

/-- **Savin (5.1)–(5.7) and (5.8)–(5.11)**: the class `D^σ_μ(a)` (finite weights) and its limit
classes `D⁰_μ(a₁, …, a_k, ∞, …, ∞)` (`σ = 0`, infinite weights `a_i = ⊤`). `G` is the closed subset
of `∂Ω` carrying the nonconstant boundary data `φ`. -/
structure IsClassD (μ σ lam Lam : ℝ) (a : Fin m → EReal) (Ω : Set (Ep m)) (u : Ep m → ℝ)
    (φ : Ep m → EReal) (G : Set (Ep m)) : Prop where
  μ_pos : 0 < μ
  isOpen : IsOpen Ω
  convex : Convex ℝ Ω
  convexOn : ConvexOn ℝ Ω u
  /-- (5.1) -/
  detGE : MongeAmpere.DetHessianGE Ω u lam
  /-- (5.1) -/
  detLE : MongeAmpere.DetHessianLE Ω u Lam
  /-- (5.1) -/
  nonneg : ∀ x ∈ Ω, 0 ≤ u x
  /-- (5.1) -/
  le_one : ∀ x ∈ Ω, u x ≤ 1
  /-- (5.2) -/
  zero_mem : (0 : Ep m) ∈ frontier Ω
  /-- (5.2) -/
  ball_sub : ∃ x₀, ball x₀ μ ⊆ Ω
  /-- (5.2) -/
  sub_ball : Ω ⊆ ball 0 μ⁻¹
  /-- (5.2) -/
  xn_nonneg : ∀ x ∈ Ω, 0 ≤ xn x
  /-- (5.3), lower bound -/
  vol_lower : ∀ h, 0 < h → h ≤ 1 →
    ENNReal.ofReal (μ * h ^ (((m + 1 : ℕ) : ℝ) / 2)) ≤ volume (sect Ω u h)
  /-- (5.3), upper bound -/
  vol_upper : ∀ h, 0 < h → h ≤ 1 →
    volume (sect Ω u h) ≤ ENNReal.ofReal (μ⁻¹ * h ^ (((m + 1 : ℕ) : ℝ) / 2))
  a_ge : ∀ i, (μ : EReal) ≤ a i
  /-- (5.4) -/
  G_closed : IsClosed G
  /-- (5.4) -/
  G_sub : G ⊆ frontier Ω
  /-- (5.4) -/
  G_xn : ∀ x ∈ G, xn x ≤ σ
  /-- (5.5)/(5.8)–(5.9), outer ellipsoid -/
  G_outer : ∀ x ∈ G, Flat a x ∧ μ * finSq a x ≤ 1
  /-- (5.5)/(5.9), inner ellipsoid -/
  G_inner : ∀ x : Ep m, Flat a x → μ⁻¹ * finSq a x ≤ 1 →
    ∃ g ∈ G, ∀ i, g (Fin.castSucc i) = x (Fin.castSucc i)
  /-- `u = φ` on `∂Ω` (Definition 2.5) -/
  bdry : HasBdryData Ω u φ
  /-- (5.6)/(5.10) -/
  data_off : ∀ z ∈ frontier Ω, z ∉ G → φ z = 1
  /-- (5.7)/(5.11), lower bound -/
  data_lower : ∀ z ∈ G, ((μ * finSq a z : ℝ) : EReal) ≤ φ z
  /-- (5.7)/(5.11), upper bound -/
  data_upper : ∀ z ∈ G, φ z ≤ ((min 1 (μ⁻¹ * finSq a z) : ℝ) : EReal)

/-- Savin's `D^σ_μ(a₁, …, a_{n-1})`: finite weights and `G` a graph in the `e_n` direction. -/
@[expose] def IsClassDSigma (μ σ lam Lam : ℝ) (a : Fin m → EReal) (Ω : Set (Ep m))
    (u : Ep m → ℝ) (φ : Ep m → EReal) (G : Set (Ep m)) : Prop :=
  IsClassD μ σ lam Lam a Ω u φ G ∧ (∀ i, a i ≠ ⊤) ∧
    ∀ x ∈ G, ∀ y ∈ G, (∀ i, x (Fin.castSucc i) = y (Fin.castSucc i)) → x = y

/-- Savin's limit class `D⁰_μ(a₁, …, a_k, ∞, …, ∞)`: `σ = 0`; the infinite weights are the
coordinates with `a i = ⊤`. -/
@[expose] def IsClassD0 (μ lam Lam : ℝ) (a : Fin m → EReal) (Ω : Set (Ep m)) (u : Ep m → ℝ)
    (φ : Ep m → EReal) (G : Set (Ep m)) : Prop :=
  IsClassD μ 0 lam Lam a Ω u φ G

/-! ### Elementary facts on coordinates -/

theorem xn_add (x y : Ep m) : xn (x + y) = xn x + xn y := rfl

theorem xn_smul (c : ℝ) (x : Ep m) : xn (c • x) = c * xn x := rfl

theorem xn_sub (x y : Ep m) : xn (x - y) = xn x - xn y := rfl

theorem xn_zero : xn (0 : Ep m) = 0 := rfl

theorem xn_en : xn (en m) = 1 := by simp [xn, en]

theorem en_castSucc (i : Fin m) : en m (Fin.castSucc i) = 0 := by
  simp [en]

@[simp] theorem norm_en : ‖en m‖ = 1 := by simp [en]

theorem tanPart_castSucc (x : Ep m) (i : Fin m) :
    tanPart x (Fin.castSucc i) = x (Fin.castSucc i) := by
  simp [tanPart, en_castSucc]

theorem xn_tanPart (x : Ep m) : xn (tanPart x) = 0 := by
  simp only [tanPart, xn_sub, xn_smul, xn_en]; ring

theorem continuous_xn : Continuous (xn : Ep m → ℝ) :=
  (EuclideanSpace.proj (Fin.last m)).continuous

theorem abs_xn_le_norm (x : Ep m) : |xn x| ≤ ‖x‖ := by
  simpa [xn, Real.norm_eq_abs] using PiLp.norm_apply_le x (Fin.last m)

/-- `‖x‖² = ‖x'‖² + x_n²`. -/
theorem norm_sq_eq (x : Ep m) : ‖x‖ ^ 2 = ‖tanPart x‖ ^ 2 + xn x ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc]
  simp only [Real.norm_eq_abs, sq_abs, tanPart_castSucc]
  have : tanPart x (Fin.last m) = 0 := xn_tanPart x
  rw [this, xn]; ring

theorem norm_tanPart_le (x : Ep m) : ‖tanPart x‖ ≤ ‖x‖ := by
  have h := norm_sq_eq x
  by_contra hc
  push Not at hc
  nlinarith [sq_nonneg (xn x), mul_self_lt_mul_self (norm_nonneg x) hc]

theorem continuous_tanPart : Continuous (tanPart : Ep m → Ep m) :=
  continuous_id.sub (continuous_xn.smul continuous_const)

theorem continuous_finSq (a : Fin m → EReal) : Continuous (finSq a) := by
  unfold finSq
  refine continuous_finsetSum _ fun i _ => ?_
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc i)).continuous.pow 2)

theorem finSq_nonneg (a : Fin m → EReal) (x : Ep m) : 0 ≤ finSq a x := by
  unfold finSq
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs <;> positivity

/-- For the all-infinite weights, `Flat ⊤ x` says that `x' = 0`. -/
theorem flat_top_iff (x : Ep m) : Flat (fun _ => ⊤) x ↔ tanPart x = 0 := by
  constructor
  · intro h
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact xn_tanPart x
    · rw [tanPart_castSucc]; exact h i rfl
  · intro h i _
    rw [← tanPart_castSucc, h]; rfl

theorem finSq_top (x : Ep m) : finSq (fun _ => ⊤) x = 0 := by simp [finSq]

/-- `x = x' + x_n e_n`. -/
theorem tanPart_add (x : Ep m) : tanPart x + xn x • en m = x := by
  simp [tanPart]

/-! ### Sections -/

theorem sect_subset (Ω : Set (Ep m)) (u : Ep m → ℝ) (h : ℝ) : sect Ω u h ⊆ Ω := fun _ hx => hx.1

theorem sect_mono (Ω : Set (Ep m)) (u : Ep m → ℝ) {h h' : ℝ} (hh : h ≤ h') :
    sect Ω u h ⊆ sect Ω u h' := fun _ hx => ⟨hx.1, hx.2.trans_le hh⟩

theorem convex_sect {Ω : Set (Ep m)} {u : Ep m → ℝ} (hu : ConvexOn ℝ Ω u) (h : ℝ) :
    Convex ℝ (sect Ω u h) :=
  hu.convex_lt h

theorem isOpen_sect {Ω : Set (Ep m)} {u : Ep m → ℝ} (hΩ : IsOpen Ω) (hu : ConvexOn ℝ Ω u)
    (h : ℝ) : IsOpen (sect Ω u h) :=
  (hu.continuousOn hΩ).isOpen_inter_preimage hΩ isOpen_Iio

namespace IsClassD

variable {μ σ lam Lam : ℝ} {a : Fin m → EReal} {Ω : Set (Ep m)} {u : Ep m → ℝ}
  {φ : Ep m → EReal} {G : Set (Ep m)}

theorem isBounded (hD : IsClassD μ σ lam Lam a Ω u φ G) : Bornology.IsBounded Ω :=
  isBounded_ball.subset hD.sub_ball

theorem nonempty (hD : IsClassD μ σ lam Lam a Ω u φ G) : Ω.Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hD.ball_sub
  exact ⟨x₀, hx₀ (mem_ball_self hD.μ_pos)⟩

theorem xn_nonneg_closure (hD : IsClassD μ σ lam Lam a Ω u φ G) {x : Ep m} (hx : x ∈ closure Ω) :
    0 ≤ xn x :=
  closure_minimal (s := Ω) (t := {x | 0 ≤ xn x}) (fun y hy => hD.xn_nonneg y hy)
    (isClosed_le continuous_const continuous_xn) hx

/-- Points of `Ω` have `x_n > 0`. -/
theorem xn_pos (hD : IsClassD μ σ lam Lam a Ω u φ G) {x : Ep m} (hx : x ∈ Ω) : 0 < xn x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hD.isOpen x hx
  have hmem : x - (ε / 2) • en m ∈ Ω := hball (by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      norm_en, mul_one, Real.norm_of_nonneg (by positivity)]
    linarith)
  have := hD.xn_nonneg _ hmem
  rw [xn_sub, xn_smul, xn_en] at this
  linarith

/-- Points of `Ω̄` with `x_n = 0` lie on `∂Ω`. -/
theorem mem_frontier_of_xn_eq_zero (hD : IsClassD μ σ lam Lam a Ω u φ G) {x : Ep m}
    (hx : x ∈ closure Ω) (hxn : xn x = 0) : x ∈ frontier Ω := by
  rw [hD.isOpen.frontier_eq]
  exact ⟨hx, fun h => (hD.xn_pos h).ne' hxn⟩

theorem μ_le_one (hD : IsClassD μ σ lam Lam a Ω u φ G) : μ ≤ 1 := by
  obtain ⟨x₀, hx₀⟩ := hD.ball_sub
  by_contra hcon
  push Not at hcon
  have hinv : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hcon
  -- `x₀ ± e_n` lie in `B_μ(x₀) ⊆ B_{1/μ}`, at distance `2 > 2/μ`
  have h1 : x₀ + en m ∈ ball (0 : Ep m) μ⁻¹ := hD.sub_ball (hx₀ (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_en]; exact hcon))
  have h2 : x₀ - en m ∈ ball (0 : Ep m) μ⁻¹ := hD.sub_ball (hx₀ (by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_en]; exact hcon))
  rw [mem_ball_zero_iff] at h1 h2
  have h3 : ‖(x₀ + en m) - (x₀ - en m)‖ < 2 * μ⁻¹ :=
    (norm_sub_le _ _).trans_lt (by linarith)
  rw [add_sub_sub_cancel, ← two_smul ℝ, norm_smul, norm_en, mul_one, Real.norm_two] at h3
  linarith

/-- `G` lies in `{x_n = 0}` in the limit classes. -/
theorem xn_eq_zero_of_mem_G (hD : IsClassD μ 0 lam Lam a Ω u φ G) {x : Ep m} (hx : x ∈ G) :
    xn x = 0 :=
  le_antisymm (hD.G_xn x hx) (hD.xn_nonneg_closure (frontier_subset_closure (hD.G_sub hx)))

/-- In `D⁰_μ(∞, …, ∞)`, `G = {0}`. -/
theorem G_eq_zero (hD : IsClassD μ 0 lam Lam (fun _ => ⊤) Ω u φ G) : G = {0} := by
  have hsub : G ⊆ {0} := fun x hx => by
    have h1 := (flat_top_iff x).1 (hD.G_outer x hx).1
    have h2 := hD.xn_eq_zero_of_mem_G hx
    rw [mem_singleton_iff, ← tanPart_add x, h1, h2, zero_smul, add_zero]
  obtain ⟨g, hg, -⟩ := hD.G_inner 0 (fun _ _ => rfl) (by simp [finSq_top])
  have := hsub hg
  rw [mem_singleton_iff] at this
  subst this
  exact Subset.antisymm hsub (singleton_subset_iff.2 hg)

/-- In `D⁰_μ(∞, …, ∞)`: `φ 0 = 0` and `φ = 1` on `∂Ω \ {0}`. -/
theorem data_top (hD : IsClassD μ 0 lam Lam (fun _ => ⊤) Ω u φ G) :
    φ 0 = 0 ∧ ∀ z ∈ frontier Ω, z ≠ 0 → φ z = 1 := by
  have hG := hD.G_eq_zero
  have h0 : (0 : Ep m) ∈ G := hG ▸ mem_singleton 0
  refine ⟨le_antisymm ?_ ?_, fun z hz hz0 => hD.data_off z hz (by rw [hG]; exact hz0)⟩
  · have := hD.data_upper 0 h0
    rw [finSq_top, mul_zero, min_eq_right zero_le_one] at this
    exact_mod_cast this
  · have := hD.data_lower 0 h0
    rw [finSq_top, mul_zero] at this
    exact_mod_cast this

end IsClassD

end MongeAmpere.LocalizationClass

end
