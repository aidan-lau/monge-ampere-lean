/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Perron.WeightedInteriorEstimate
public import MongeAmpere.Elliptic.Perron.PerronSubfunction
public import MongeAmpere.Elliptic.Perron.BallDirichlet
public import MongeAmpere.Compat.Holder

/-!
# Interior estimate under the hypotheses of `existsUnique_dirichlet_of_elliptic`; premise (P2')

Part of the proof of `existsUnique_dirichlet_of_elliptic`. The hypotheses of the public statement
are bundled in `BallHyp`. On a compact `S ⊆ Ω` they give the library's coefficient form
(`BallHyp.exists_theta`): the symmetrized principal part `symA a = (a + aᵀ)/2` (same operator on
`C²` functions, `linOp_symA`) is `θ`-elliptic and `a, b, c, f` are in `C^α(S)` with constant `θ⁻¹`.

* `exists_interior_ball`: for `B̄_r(x₀) ⊆ Ω` and `h ∈ C²(B_r)` with locally `α`-Hölder `D²h`
  solving `L h = F`, `‖h‖_{C^{2,α}(B_{r/2})} ≤ D (|h|_{0;B_r} + ‖F‖_{C^α(B_r)})` ([GT, Thm 6.2];
  `exists_weighted_ball` on `B_{3r/4}`, where `h` is `C^{2,α}` up to the boundary).
* `perronInteriorLipschitz_of_hyp`: premise (P2') of Perron's method.
-/

@[expose] public section

open Set Metric Matrix
open MongeAmpere
open scoped NNReal ContDiff

namespace MongeAmpere.LinearDirichlet

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The hypotheses of `existsUnique_linear_dirichlet` used on balls (all but those on the shape of
`Ω` and `φ`). -/
structure BallHyp (α : ℝ≥0) (Ω : Set (E d)) (a : (E d) → Matrix (Fin d) (Fin d) ℝ)
    (b : (E d) → E d) (c f : (E d) → ℝ) (lam : ℝ) : Prop where
  pos : 0 < d
  hα : α ∈ Ioo (0 : ℝ≥0) 1
  isOpen : IsOpen Ω
  lam_pos : 0 < lam
  ell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ)
  c_nonpos : ∀ x ∈ Ω, c x ≤ 0
  bdd : ∃ K : ℝ, ∀ x ∈ Ω,
    (∀ i j, |a x i j| ≤ K) ∧ (∀ i, |b x i| ≤ K) ∧ |c x| ≤ K ∧ |f x| ≤ K
  ha : ∀ i j, IsLocallyHolderOn α Ω (fun x => a x i j)
  hb : ∀ i, IsLocallyHolderOn α Ω (fun x => b x i)
  hc : IsLocallyHolderOn α Ω c
  hf : IsLocallyHolderOn α Ω f

/-- The symmetrized principal coefficient `(a + aᵀ)/2`. -/
noncomputable def symA (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (x : E d) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => 1 / 2 * (a x i j + a x j i)

theorem symA_apply (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (x : E d) (i j : Fin d) :
    symA a x i j = 1 / 2 * (a x i j + a x j i) := rfl

/-- The symmetrized coefficient gives the same operator on `C²` functions. -/
theorem linOp_symA (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d) {u : (E d) → ℝ}
    {x : E d} (hu : ContDiffAt ℝ 2 u x) : linOp (symA a) b u x = linOp a b u x := by
  have hS := hu.isSymmSndFDerivAt (by simp)
  rw [linOp_eq_stdE, linOp_eq_stdE]
  congr 1
  simp only [symA_apply]
  exact sum_half_add_mul_symm (a x) (H := fun i j => fderiv ℝ (fderiv ℝ u) x (stdE i) (stdE j))
    (fun i j => hS _ _)

variable {α : ℝ≥0} {Ω : Set (E d)} {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d}
  {c f : (E d) → ℝ} {lam : ℝ}

theorem BallHyp.α_pos (H : BallHyp α Ω a b c f lam) : (0 : ℝ) < α := by
  exact_mod_cast H.hα.1

theorem BallHyp.α_lt_one (H : BallHyp α Ω a b c f lam) : (α : ℝ) < 1 := by
  exact_mod_cast H.hα.2

/-- `C^α` bounds of the coefficients on a compact subset of `Ω`. -/
theorem BallHyp.exists_coeff (H : BallHyp α Ω a b c f lam) {S : Set (E d)} (hS : IsCompact S)
    (hSΩ : S ⊆ Ω) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ (∀ i j, CAlphaBound S (fun x => a x i j) α Λ) ∧
      (∀ i, CAlphaBound S (fun x => b x i) α Λ) ∧ CAlphaBound S c α Λ ∧
      CAlphaBound S f α Λ := by
  obtain ⟨K, hK⟩ := H.bdd
  choose Ha hHa using fun i j => H.ha i j S hSΩ hS
  choose Hb hHb using fun i => H.hb i S hSΩ hS
  obtain ⟨Hc, hHc⟩ := H.hc S hSΩ hS
  obtain ⟨Hf, hHf⟩ := H.hf S hSΩ hS
  set T : ℝ≥0 := ∑ p : Fin d × Fin d, Ha p.1 p.2 + ∑ i, Hb i + Hc + Hf with hT
  set Λ : ℝ := max K 0 + T with hΛ
  have hT0 : (0 : ℝ) ≤ T := T.coe_nonneg
  have hgen : ∀ {g : (E d) → ℝ} {Hg : ℝ≥0}, HolderOnWith Hg α g S → (∀ x ∈ S, |g x| ≤ K) →
      Hg ≤ T → CAlphaBound S g α Λ := fun {g Hg} hg hgK hHT =>
    (cAlphaBound_of_holderOnWith hg hgK).mono (max_le (by
      have := le_max_left K 0; linarith) (by
      have : (Hg : ℝ) ≤ T := by exact_mod_cast hHT
      have := le_max_right K 0; linarith))
  refine ⟨Λ, by have := le_max_right K 0; linarith, fun i j => hgen (hHa i j)
    (fun x hx => (hK x (hSΩ hx)).1 i j) ?_, fun i => hgen (hHb i)
    (fun x hx => (hK x (hSΩ hx)).2.1 i) ?_, hgen hHc (fun x hx => (hK x (hSΩ hx)).2.2.1) ?_,
    hgen hHf (fun x hx => (hK x (hSΩ hx)).2.2.2) le_add_self⟩
  · have h1 : Ha i j ≤ ∑ p : Fin d × Fin d, Ha p.1 p.2 :=
      Finset.single_le_sum (f := fun p : Fin d × Fin d => Ha p.1 p.2)
        (fun _ _ => zero_le) (Finset.mem_univ (i, j))
    exact h1.trans (le_add_right (le_add_right (le_add_right le_rfl)))
  · have h1 : Hb i ≤ ∑ i, Hb i := Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)
    exact h1.trans (le_add_right (le_add_right le_add_self))
  · exact le_add_right le_add_self

/-- The library's coefficient form on a compact `S ⊆ Ω`: `symA a` symmetric, `θ`-elliptic, and
`a, b, c, f ∈ C^α(S)` with constant `θ⁻¹`. -/
theorem BallHyp.exists_theta (H : BallHyp α Ω a b c f lam) {S : Set (E d)} (hS : IsCompact S)
    (hSΩ : S ⊆ Ω) :
    ∃ θ : ℝ, 0 < θ ∧ (∀ x, (symA a x).IsSymm) ∧
      (∀ x ∈ S, ∀ ξ : E d, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, symA a x i j * ξ i * ξ j) ∧
      (∀ i j, CAlphaBound S (fun x => symA a x i j) α θ⁻¹) ∧
      (∀ i, CAlphaBound S (fun x => b x i) α θ⁻¹) ∧ CAlphaBound S c α θ⁻¹ ∧
      CAlphaBound S f α θ⁻¹ := by
  obtain ⟨Λ, hΛ0, ha, hb, hc, hf⟩ := H.exists_coeff hS hSΩ
  set θ := min lam (Λ + 1)⁻¹ with hθ
  have hθ0 : 0 < θ := lt_min H.lam_pos (by positivity)
  have hΛθ : Λ ≤ θ⁻¹ := by
    have := inv_anti₀ hθ0 (min_le_right lam (Λ + 1)⁻¹)
    rw [inv_inv] at this
    linarith
  refine ⟨θ, hθ0, fun x => Matrix.IsSymm.ext fun i j => by
    simp only [symA_apply, add_comm], fun x hx ξ => ?_, fun i j => ?_, fun i => (hb i).mono hΛθ,
    hc.mono hΛθ, hf.mono hΛθ⟩
  · simp only [symA_apply]
    rw [sum_half_add_mul]
    have h1 := sum_mul_mul_of_dotProduct (H.ell x (hSΩ hx)) ξ
    have h2 : θ * ‖ξ‖ ^ 2 ≤ lam * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
    linarith
  · have e : (fun x => symA a x i j) = fun x => 1 / 2 * (a x i j + a x j i) := rfl
    rw [e]
    refine (((ha i j).add (ha j i)).const_mul (1 / 2)).mono ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith

/-- `HasC2AlphaBound` on `V` gives local Hölder continuity of `D²u` on `V`. -/
theorem isLocallyHolderOn_of_hasC2AlphaBound {V : Set (E d)} {u : (E d) → ℝ} {A : ℝ}
    (h : MongeAmpere.HasC2AlphaBound V u α A) :
    IsLocallyHolderOn α V (iteratedFDeriv ℝ 2 u) := fun _ hK _ =>
  ⟨_, (Compat.holderNormLE_of_hasC2AlphaBound h).2.2.mono hK⟩

/-- **Interior Schauder estimate for the full operator** [GT, Thm 6.2] under the hypotheses of
`existsUnique_linear_dirichlet`: for `B̄_r(x₀) ⊆ Ω` there is `D` such that every `h ∈ C²(B_r(x₀))`
with locally
`α`-Hölder `D²h` and `L h = F` in `B_r(x₀)` satisfies
`‖h‖_{C^{2,α}(B_{r/2}(x₀))} ≤ D (|h|_{0;B_r(x₀)} + ‖F‖_{C^α(B_r(x₀))})`. -/
theorem exists_interior_ball (H : BallHyp α Ω a b c f lam) {x₀ : E d} {r : ℝ} (hr : 0 < r)
    (hB : closedBall x₀ r ⊆ Ω) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (h F : (E d) → ℝ) (M K : ℝ), ContDiffOn ℝ 2 h (ball x₀ r) →
      IsLocallyHolderOn α (ball x₀ r) (iteratedFDeriv ℝ 2 h) →
      (∀ x ∈ ball x₀ r, Perron.perronOp a b c h x = F x) → CAlphaBound (ball x₀ r) F α K →
      (∀ x ∈ ball x₀ r, |h x| ≤ M) →
      MongeAmpere.HasC2AlphaBound (ball x₀ (r / 2)) h α (D * (M + K)) := by
  have : NeZero d := ⟨H.pos.ne'⟩
  obtain ⟨θ, hθ, hsym, hell, ha, hb, hc, -⟩ := H.exists_theta (isCompact_closedBall x₀ r) hB
  have hr₁ : 0 < 3 / 4 * r := by positivity
  obtain ⟨D, hD0, hD⟩ := exists_weighted_ball (d := d) H.α_pos H.α_lt_one hθ hr₁
  refine ⟨D, hD0, fun h F M K hh hhol hL hF hM => ?_⟩
  have hsub : ball x₀ (3 / 4 * r) ⊆ closedBall x₀ r :=
    (ball_subset_ball (by linarith)).trans ball_subset_closedBall
  have hsub' : ball x₀ (3 / 4 * r) ⊆ ball x₀ r := ball_subset_ball (by linarith)
  have hA := Compat.exists_hasC2AlphaBound_ball_of_ball_subset isOpen_ball hh hhol
    (subset_refl _) (by linarith : 3 / 4 * r < r)
  have key := hD x₀ (symA a) b c h F M K (fun y _ => hsym y) (fun y hy => hell y (hsub hy))
    (fun i j => (ha i j).mono_set hsub) (fun i => (hb i).mono_set hsub) (hc.mono_set hsub) hA
    (fun y hy => by
      rw [linOp_symA a b (hh.contDiffAt (isOpen_ball.mem_nhds (hsub' hy)))]
      exact hL y (hsub' hy))
    (hF.mono_set hsub') (fun y hy => hM y (hsub' hy))
  have e : 2 * (3 / 4 * r) / 3 = r / 2 := by ring
  rwa [e] at key

/-- **(P2')** under the hypotheses of `existsUnique_linear_dirichlet`: bounded solutions on a ball
`B̄_r(x₀) ⊆ Ω` are uniformly Lipschitz on `B_{r/2}(x₀)`. -/
theorem perronInteriorLipschitz_of_hyp (H : BallHyp α Ω a b c f lam) :
    Perron.PerronInteriorLipschitz α Ω a b c f := by
  intro x₀ r hr hB M
  obtain ⟨D, hD0, hD⟩ := exists_interior_ball H hr hB
  obtain ⟨Λ, hΛ0, -, -, -, hf⟩ := H.exists_coeff (isCompact_closedBall x₀ r) hB
  refine ⟨(D * (max M 0 + Λ)).toNNReal, fun h hh hhol hL hM => ?_⟩
  have hb := hD h f (max M 0) Λ hh hhol hL (hf.mono_set ball_subset_closedBall)
    (fun x hx => (hM x hx).trans (le_max_left _ _))
  refine (convex_ball x₀ (r / 2)).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun x hx => ?_)
    (fun x hx => ?_)
  · exact (hb.2.1.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hx)
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
    exact (hb.2.2 x hx x hx).2.1

end MongeAmpere.LinearDirichlet

end
