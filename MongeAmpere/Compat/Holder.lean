/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.HolderNormLE
public import MongeAmpere.Defs.IsLocallyHolderOn
public import MongeAmpere.Compat.Hessian
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound

/-!
# Bridges B2 and B3 to the `MongeAmpere` library: Hölder norms

* B3: `holderNormLE_two_iff_hasC2AlphaBound` (our `HolderNormLE 2` on an open set is the
  library's `HasC2AlphaBound`), `hasC2AlphaBound_of_holderNormLE`,
  `holderNormLE_of_hasC2AlphaBound`, the order-zero form `holderNormLE_zero_iff`, and the
  local-to-global Hölder lemma `holderOnWith_of_dist_lt` (pairs at distance `≥ δ` are handled by the
  oscillation bound).
* B2 (local bounds): `exists_hasC2AlphaBound_of_isLocallyHolderOn` (on an open `V` with compact
  closure in `Ω`), `exists_hasC2AlphaBound_ball_of_ball_subset`,
  `forall_exists_hasC2AlphaBound_ball` (the hypothesis shape of
  `contDiffOn_of_det_hessian_eq`).
-/

public section

open Set Filter Metric
open scoped Topology NNReal ENNReal

namespace MongeAmpere.Compat

/-- Hölder continuity from the `dist` form of the estimate. -/
theorem holderOnWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {s : Set X} {K α : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y ^ (α : ℝ)) :
    HolderOnWith K α f s := by
  intro x hx y hy
  rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- B3, local-to-global Hölder: an estimate for pairs at distance `< δ` and an oscillation bound
`M` give a Hölder bound on the whole set with constant `max K (M / δ^α)`. -/
theorem holderOnWith_of_dist_lt {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {s : Set X} {K α M δ : ℝ≥0} (hδ : 0 < δ)
    (hosc : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ M)
    (hloc : ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f x) (f y) ≤ K * dist x y ^ (α : ℝ)) :
    HolderOnWith (max K (M / δ ^ (α : ℝ))) α f s := by
  refine holderOnWith_of_dist_le fun x hx y hy => ?_
  have hpow0 : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
  rcases lt_or_ge (dist x y) δ with hlt | hge
  · refine (hloc x hx y hy hlt).trans (mul_le_mul_of_nonneg_right ?_ hpow0)
    exact_mod_cast le_max_left _ _
  · have hδα : (0 : ℝ) < (δ : ℝ) ^ (α : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hδ) _
    have hmono : (δ : ℝ) ^ (α : ℝ) ≤ dist x y ^ (α : ℝ) :=
      Real.rpow_le_rpow δ.coe_nonneg hge α.coe_nonneg
    have h1 : (M : ℝ) ≤ (M : ℝ) / (δ : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδα]
      exact mul_le_mul_of_nonneg_left hmono M.coe_nonneg
    refine (hosc x hx y hy).trans (h1.trans (mul_le_mul_of_nonneg_right ?_ hpow0))
    have : ((M / δ ^ (α : ℝ) : ℝ≥0) : ℝ) = (M : ℝ) / (δ : ℝ) ^ (α : ℝ) := by
      push_cast; rfl
    rw [← this]
    exact_mod_cast le_max_right _ _

variable {d : ℕ}

/-- B3: `‖u‖_{C^{2,α}(V)} ≤ K` in our sense gives the library's `HasC2AlphaBound V u α K` on an
open set `V`. -/
theorem hasC2AlphaBound_of_holderNormLE {V : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {α K : ℝ≥0} (hV : IsOpen V)
    (h : HolderNormLE 2 α V u K) : MongeAmpere.HasC2AlphaBound V u α K := by
  obtain ⟨hC2, hbd, hhol⟩ := h
  refine ⟨hV, by exact_mod_cast hC2, fun x hx y hy => ⟨?_, ?_, ?_, ?_⟩⟩
  · have := hbd 0 (by norm_num) x hx
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  · have := hbd 1 (by norm_num) x hx
    rwa [norm_iteratedFDeriv_one] at this
  · have := hbd 2 le_rfl x hx
    rwa [norm_iteratedFDeriv_two] at this
  · have := hhol.dist_le hx hy
    rwa [dist_eq_norm, norm_iteratedFDeriv_two_sub] at this

/-- B3: the library's `HasC2AlphaBound V u α C` gives `‖u‖_{C^{2,α}(V)} ≤ C⁺` in our sense. -/
theorem holderNormLE_of_hasC2AlphaBound {V : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ≥0} {C : ℝ}
    (h : MongeAmpere.HasC2AlphaBound V u α C) :
    HolderNormLE 2 α V u C.toNNReal := by
  obtain ⟨-, hC2, hb⟩ := h
  have hC : ∀ x ∈ V, (C.toNNReal : ℝ) = C := fun x hx =>
    Real.coe_toNNReal _ ((abs_nonneg _).trans (hb x hx x hx).1)
  refine ⟨by exact_mod_cast hC2, fun j hj x hx => ?_, holderOnWith_of_dist_le fun x hx y hy => ?_⟩
  · rw [hC x hx]
    interval_cases j
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact (hb x hx x hx).1
    · rw [norm_iteratedFDeriv_one]; exact (hb x hx x hx).2.1
    · rw [norm_iteratedFDeriv_two]; exact (hb x hx x hx).2.2.1
  · rw [hC x hx, dist_eq_norm, norm_iteratedFDeriv_two_sub]
    exact (hb x hx y hy).2.2.2

/-- B3: on an open set, our `HolderNormLE 2 α V u K` is the library's
`HasC2AlphaBound V u α K`. -/
theorem holderNormLE_two_iff_hasC2AlphaBound {V : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {α K : ℝ≥0} (hV : IsOpen V) :
    HolderNormLE 2 α V u K ↔ MongeAmpere.HasC2AlphaBound V u α K := by
  refine ⟨hasC2AlphaBound_of_holderNormLE hV, fun h => ?_⟩
  simpa using holderNormLE_of_hasC2AlphaBound h

/-- B3, order zero: `‖F‖_{C^{0,α}(U)} ≤ K` means `F` continuous on `U`, `‖F‖ ≤ K` and `F`
`α`-Hölder with constant `K` on `U`. -/
theorem holderNormLE_zero_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → F} {α K : ℝ≥0} :
    HolderNormLE 0 α U f K ↔
      ContinuousOn f U ∧ (∀ x ∈ U, ‖f x‖ ≤ K) ∧ HolderOnWith K α f U := by
  unfold HolderNormLE
  rw [holderOnWith_iteratedFDeriv_zero_iff]
  refine and_congr (by exact_mod_cast contDiffOn_zero) (and_congr_left fun _ => ?_)
  constructor
  · intro h x hx
    simpa [norm_iteratedFDeriv_zero] using h 0 le_rfl x hx
  · intro h j hj x hx
    obtain rfl : j = 0 := Nat.le_zero.1 hj
    simpa [norm_iteratedFDeriv_zero] using h x hx

/-- B3, order zero, scalar `dist` form of the Hölder bound. -/
theorem abs_sub_le_of_holderNormLE_zero {U : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {α K : ℝ≥0} (h : HolderNormLE 0 α U f K)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (hy : y ∈ U) :
    |f x - f y| ≤ K * dist x y ^ (α : ℝ) := by
  rw [← Real.dist_eq]
  exact (holderNormLE_zero_iff.1 h).2.2.dist_le hx hy

/-- B2: a `C²` function on the open set `Ω` whose second derivative is locally `α`-Hölder has a
`C^{2,α}` bound (in the library's sense) on every open `V` with compact closure in `Ω`. -/
theorem exists_hasC2AlphaBound_of_isLocallyHolderOn {Ω V : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ≥0} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (huα : IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 u)) (hV : IsOpen V)
    (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω) :
    ∃ C : ℝ, MongeAmpere.HasC2AlphaBound V u α C := by
  obtain ⟨H, hH⟩ := huα _ hVΩ hVc
  rw [holderOnWith_iteratedFDeriv_two_iff] at hH
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  obtain ⟨C0, hC0⟩ := hVc.exists_bound_of_continuousOn (hu.continuousOn.mono hVΩ)
  obtain ⟨C1, hC1⟩ := hVc.exists_bound_of_continuousOn
    ((hu.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).mono hVΩ)
  obtain ⟨C2, hC2⟩ := hVc.exists_bound_of_continuousOn
    ((h1.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hVΩ)
  refine ⟨max (max C0 C1) (max C2 H), hV, hu.mono (subset_closure.trans hVΩ),
    fun x hx y hy => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [← Real.norm_eq_abs]
    exact (hC0 x (subset_closure hx)).trans (le_max_of_le_left (le_max_left _ _))
  · exact (hC1 x (subset_closure hx)).trans (le_max_of_le_left (le_max_right _ _))
  · exact (hC2 x (subset_closure hx)).trans (le_max_of_le_right (le_max_left _ _))
  · rw [← dist_eq_norm]
    refine (hH.dist_le (subset_closure hx) (subset_closure hy)).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg dist_nonneg _))
    exact le_max_of_le_right (le_max_right _ _)

/-- B2, ball form: if `ball x₀ R ⊆ Ω`, then for every `s < R` there is a `C^{2,α}` bound on
`ball x₀ s` (the a-priori hypothesis of `exists_hasC2AlphaBound_of_nondivergence_rhs_ball`). -/
theorem exists_hasC2AlphaBound_ball_of_ball_subset {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ≥0} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (huα : IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 u)) {x₀ : EuclideanSpace ℝ (Fin d)}
    {R s : ℝ} (hR : ball x₀ R ⊆ Ω) (hs : s < R) :
    ∃ C : ℝ, MongeAmpere.HasC2AlphaBound (ball x₀ s) u α C := by
  have hsub : closure (ball x₀ s) ⊆ closedBall x₀ s := closure_ball_subset_closedBall
  exact exists_hasC2AlphaBound_of_isLocallyHolderOn hΩ hu huα isOpen_ball
    ((isCompact_closedBall x₀ s).of_isClosed_subset isClosed_closure hsub)
    (hsub.trans ((closedBall_subset_ball hs).trans hR))

/-- B2, the hypothesis shape of `contDiffOn_of_det_hessian_eq`: around every point
of `Ω` there is a ball with a `C^{2,α}` bound. -/
theorem forall_exists_hasC2AlphaBound_ball {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ≥0} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (huα : IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 u)) :
    ∀ x ∈ Ω, ∃ r > 0, ∃ C, MongeAmpere.HasC2AlphaBound (ball x r) u α C := by
  intro x hx
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  exact ⟨ε / 2, half_pos hε,
    exists_hasC2AlphaBound_ball_of_ball_subset hΩ hu huα hεΩ (half_lt_self hε)⟩

end MongeAmpere.Compat

end
