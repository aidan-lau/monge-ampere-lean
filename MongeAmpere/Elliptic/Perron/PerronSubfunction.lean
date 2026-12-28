/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.HessianMatrix
public import MongeAmpere.Defs.IsLocallyHolderOn
public import MongeAmpere.Elliptic.Schauder.HolderGluing
public import MongeAmpere.Elliptic.LinearDirichlet.MaximumPrinciple
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Perron's method for `existsUnique_dirichlet_of_elliptic`: operator, premises, subfunctions

Part of the proof of `existsUnique_dirichlet_of_elliptic`. The operator is
`L u = a : D²u + b · Du + c u` (`perronOp`, definitionally the expression of the public statement).
The analytic inputs of Perron's method are stated as named premises, proved in other files:

* `PerronComparison` (P1): comparison principle for classical sub/supersolutions on open
  `U ⊆ Ω` ([GT, Thm 3.1, Cor 3.2], uses `c ≤ 0`).
* `PerronBallSolvable` (P2): solvability of `L h = f` on balls `B̄ ⊆ Ω` with continuous boundary
  data, `h ∈ C(B̄) ∩ C²(B)` with locally Hölder `D²h` ([GT, Thm 6.13 on balls]).
* `PerronInteriorLipschitz` (P2'): a uniform interior Lipschitz bound on the half ball for bounded
  solutions on a ball ([GT, Thm 6.2]).
* `PerronBarrier` (P3): an exterior-sphere barrier at each frontier point ([GT, §6.3]).

The subfunction class `IsPerronSub` (GT §6.3 / §2.8) consists of `σ ∈ C(Ω̄)` lying below every
classical solution on balls `B̄ ⊆ Ω` that dominates it on `∂B`, and below every classical
supersolution on `Ω` that dominates `φ` on `∂Ω`; `perronFn` is its pointwise supremum.
-/

@[expose] public section

open Set Metric Filter
open scoped NNReal ContDiff Topology

namespace MongeAmpere.LinearDirichlet.Perron

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The operator `L u = ∑ᵢⱼ aᵢⱼ ∂ᵢⱼ u + ∑ᵢ bᵢ ∂ᵢ u + c u` of `existsUnique_linear_dirichlet`. -/
noncomputable def perronOp (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d)
    (c : (E d) → ℝ) (u : (E d) → ℝ) (x : E d) : ℝ :=
  MongeAmpere.linOp a b u x + c x * u x

/-- `perronOp` is the operator of the public statement. -/
theorem perronOp_eq (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d)
    (c : (E d) → ℝ) (u : (E d) → ℝ) (x : E d) :
    perronOp a b c u x = ∑ i, ∑ j, a x i j * hessianMatrix u x i j +
      ∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) + c x * u x := rfl

/-- `L` only depends on the germ of `u`. -/
theorem perronOp_congr (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d)
    (c : (E d) → ℝ) {u v : (E d) → ℝ} {x : E d} (h : u =ᶠ[𝓝 x] v) :
    perronOp a b c u x = perronOp a b c v x := by
  have h1 : fderiv ℝ u =ᶠ[𝓝 x] fderiv ℝ v := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact hy.fderiv_eq
  simp only [perronOp, MongeAmpere.linOp, h.fderiv_eq, h1.fderiv_eq, h.eq_of_nhds]

/-- `L` of an affine image `C + k w`: `L (C + k w) = c C + k L w`. -/
theorem perronOp_affine (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d)
    (c : (E d) → ℝ) {w : (E d) → ℝ} {x : E d} (hw : ContDiffAt ℝ 2 w x) (C k : ℝ) :
    perronOp a b c (fun y => C + k * w y) x = c x * C + k * perronOp a b c w x := by
  have hC : MongeAmpere.linOp a b (fun _ => C) x = 0 := by
    simp [MongeAmpere.linOp]
  have hadd := MongeAmpere.linOp_add a b (u := fun _ => C)
    (v := fun y => k * w y) (x := x) contDiffAt_const (contDiffAt_const.mul hw)
  have hmul := MongeAmpere.linOp_const_mul a b hw k
  simp only [perronOp, hadd, hC, hmul]
  ring

/-- `L (u + C) = L u + c C`. -/
theorem perronOp_add_const (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d)
    (c : (E d) → ℝ) {u : (E d) → ℝ} {x : E d} (hu : ContDiffAt ℝ 2 u x) (C : ℝ) :
    perronOp a b c (fun y => u y + C) x = perronOp a b c u x + c x * C := by
  have e : (fun y => u y + C) = fun y => C + 1 * u y := by funext y; ring
  rw [e, perronOp_affine a b c hu]
  ring

/-! ### The premises -/

/-- **(P1) Comparison principle** on open subsets of `Ω`: if `u, v ∈ C(Ū) ∩ C²(U)`,
`L v ≤ L u` in `U` and `u ≤ v` on `∂U`, then `u ≤ v` on `Ū` ([GT, Thm 3.1, Cor 3.2]; `c ≤ 0`,
`Ω` bounded). -/
def PerronComparison (Ω : Set (E d)) (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d)
    (c : (E d) → ℝ) : Prop :=
  ∀ U : Set (E d), IsOpen U → U ⊆ Ω → ∀ u v : (E d) → ℝ,
    ContinuousOn u (closure U) → ContDiffOn ℝ 2 u U →
    ContinuousOn v (closure U) → ContDiffOn ℝ 2 v U →
    (∀ x ∈ U, perronOp a b c v x ≤ perronOp a b c u x) → (∀ x ∈ frontier U, u x ≤ v x) →
    ∀ x ∈ closure U, u x ≤ v x

/-- **(P2) Solvability on balls** `B̄_r(x₀) ⊆ Ω` with continuous boundary data `g` on the sphere:
a solution `h ∈ C(B̄) ∩ C²(B)` with locally `α`-Hölder `D²h`, `L h = f` in `B`, `h = g` on `∂B`. -/
def PerronBallSolvable (α : ℝ≥0) (Ω : Set (E d)) (a : (E d) → Matrix (Fin d) (Fin d) ℝ)
    (b : (E d) → E d) (c f : (E d) → ℝ) : Prop :=
  ∀ (x₀ : E d) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω → ∀ g : (E d) → ℝ,
    ContinuousOn g (sphere x₀ r) → ∃ h : (E d) → ℝ,
      ContinuousOn h (closedBall x₀ r) ∧ ContDiffOn ℝ 2 h (ball x₀ r) ∧
      IsLocallyHolderOn α (ball x₀ r) (iteratedFDeriv ℝ 2 h) ∧
      (∀ x ∈ ball x₀ r, perronOp a b c h x = f x) ∧ ∀ x ∈ sphere x₀ r, h x = g x

/-- **(P2') Interior Lipschitz bound**: on a ball `B̄_r(x₀) ⊆ Ω`, solutions of `L h = f` in
`B_r(x₀)` (`C²`, locally Hölder `D²h`) with `|h| ≤ M` are uniformly Lipschitz on `B_{r/2}(x₀)`
(a consequence of the interior Schauder estimate [GT, Thm 6.2]). -/
def PerronInteriorLipschitz (α : ℝ≥0) (Ω : Set (E d)) (a : (E d) → Matrix (Fin d) (Fin d) ℝ)
    (b : (E d) → E d) (c f : (E d) → ℝ) : Prop :=
  ∀ (x₀ : E d) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω → ∀ M : ℝ, ∃ C : ℝ≥0,
    ∀ h : (E d) → ℝ, ContDiffOn ℝ 2 h (ball x₀ r) →
      IsLocallyHolderOn α (ball x₀ r) (iteratedFDeriv ℝ 2 h) →
      (∀ x ∈ ball x₀ r, perronOp a b c h x = f x) → (∀ x ∈ ball x₀ r, |h x| ≤ M) →
      LipschitzOnWith C h (ball x₀ (r / 2))

/-- **(P3) Barrier** at every frontier point `y` ([GT, §6.3], exterior sphere):
`w ∈ C(Ω̄) ∩ C²(Ω)`, `w(y) = 0`, `w > 0` on `Ω̄ \ {y}`, `L w ≤ -1` in `Ω`. -/
def PerronBarrier (Ω : Set (E d)) (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d)
    (c : (E d) → ℝ) : Prop :=
  ∀ y ∈ frontier Ω, ∃ w : (E d) → ℝ, ContinuousOn w (closure Ω) ∧ ContDiffOn ℝ 2 w Ω ∧
    w y = 0 ∧ (∀ x ∈ closure Ω, x ≠ y → 0 < w x) ∧ ∀ x ∈ Ω, perronOp a b c w x ≤ -1

/-- The standing hypotheses of Perron's method. -/
structure PerronHyp (α : ℝ≥0) (Ω : Set (E d)) (a : (E d) → Matrix (Fin d) (Fin d) ℝ)
    (b : (E d) → E d) (c f φ : (E d) → ℝ) : Prop where
  pos : 0 < d
  isOpen : IsOpen Ω
  nonempty : Ω.Nonempty
  isBounded : Bornology.IsBounded Ω
  c_nonpos : ∀ x ∈ Ω, c x ≤ 0
  bound : ∃ K : ℝ, ∀ x ∈ Ω, |c x| ≤ K ∧ |f x| ≤ K
  contφ : ContinuousOn φ (frontier Ω)
  comparison : PerronComparison Ω a b c
  ballSolvable : PerronBallSolvable α Ω a b c f
  lipschitz : PerronInteriorLipschitz α Ω a b c f
  barrier : PerronBarrier Ω a b c

/-! ### Subfunctions and the Perron function -/

/-- **Subfunctions**: `σ ∈ C(Ω̄)` below every classical solution on a ball `B̄ ⊆ Ω` dominating it
on `∂B`, and below every classical supersolution on `Ω` dominating `φ` on `∂Ω`. -/
def IsPerronSub (Ω : Set (E d)) (a : (E d) → Matrix (Fin d) (Fin d) ℝ) (b : (E d) → E d)
    (c f φ : (E d) → ℝ) (σ : (E d) → ℝ) : Prop :=
  ContinuousOn σ (closure Ω) ∧
  (∀ (x₀ : E d) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω → ∀ h : (E d) → ℝ,
    ContinuousOn h (closedBall x₀ r) → ContDiffOn ℝ 2 h (ball x₀ r) →
    (∀ x ∈ ball x₀ r, perronOp a b c h x = f x) → (∀ x ∈ sphere x₀ r, σ x ≤ h x) →
    ∀ x ∈ ball x₀ r, σ x ≤ h x) ∧
  (∀ S : (E d) → ℝ, ContinuousOn S (closure Ω) → ContDiffOn ℝ 2 S Ω →
    (∀ x ∈ Ω, perronOp a b c S x ≤ f x) → (∀ x ∈ frontier Ω, φ x ≤ S x) →
    ∀ x ∈ closure Ω, σ x ≤ S x)

/-- The Perron function: the pointwise supremum of the subfunctions. -/
noncomputable def perronFn (Ω : Set (E d)) (a : (E d) → Matrix (Fin d) (Fin d) ℝ)
    (b : (E d) → E d) (c f φ : (E d) → ℝ) (x : E d) : ℝ :=
  sSup {t | ∃ σ, IsPerronSub Ω a b c f φ σ ∧ σ x = t}

/-! ### Gluing local Hölder bounds -/

/-- A function `α`-Hölder (`α > 0`) on a ball around every point of a compact set `S` is
`α`-Hölder on `S` (Lebesgue number lemma; vector-valued version of
`HolderGluing.exists_holderOnWith_of_isCompact_of_locally'`). -/
theorem exists_holderOnWith_of_locally {F : Type*} [NormedAddCommGroup F] {S : Set (E d)}
    (hS : IsCompact S) {f : (E d) → F} {α : ℝ≥0} (hα : 0 < α)
    (h : ∀ x ∈ S, ∃ r > (0 : ℝ), ∃ C : ℝ≥0, HolderOnWith C α f (ball x r)) :
    ∃ C, HolderOnWith C α f S := by
  classical
  have hf : ContinuousOn f S := by
    intro x hx
    obtain ⟨r, hr, C, hC⟩ := h x hx
    exact ((hC.continuousOn hα).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr)))
      |>.continuousWithinAt
  have h' (i : S) := h i i.property
  choose r hr K hK using h'
  have hCover : S ⊆ ⋃ i : S, ball (i : E d) (r i) := fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun i : S => ball (i : E d) (r i))
    (fun _ => isOpen_ball) hCover
  let I := {i : S // i ∈ t}
  have hCover' : S ⊆ ⋃ i : I, ball (i.val : E d) (r i.val) := by
    intro x hx
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hix⟩
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric hS (fun _ : I => isOpen_ball) hCover'
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hf
  let B' := max 0 B
  let K' : ℝ≥0 := ∑ i ∈ t, K i
  let L := Real.toNNReal (2 * B' / δ ^ (α : ℝ))
  let C := max K' L
  have hB' : 0 ≤ B' := le_max_left _ _
  have hL : (L : ℝ) = 2 * B' / δ ^ (α : ℝ) :=
    Real.coe_toNNReal _ (div_nonneg (by positivity) (Real.rpow_nonneg hδ.le _))
  refine ⟨C, HolderGluing.holderOnWith_of_forall_dist_le' fun x hx y hy => ?_⟩
  by_cases hxy : dist x y < δ
  · obtain ⟨i, hi⟩ := hLeb x hx
    have hx' : x ∈ ball (i.val : E d) (r i.val) := hi (mem_ball_self hδ)
    have hy' : y ∈ ball (i.val : E d) (r i.val) := hi (mem_ball.mpr (by rwa [dist_comm]))
    have hKi : K i.val ≤ C :=
      (Finset.single_le_sum (fun _ _ => zero_le) i.property).trans (le_max_left K' L)
    exact ((hK i.val).mono_const hKi).dist_le hx' hy'
  · have hδ' := Real.rpow_pos_of_pos hδ (α : ℝ)
    have hLC : (L : ℝ) ≤ (C : ℝ) := by exact_mod_cast le_max_right K' L
    rw [dist_eq_norm]
    calc
      _ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ B' + B' := add_le_add ((hB x hx).trans (le_max_right _ _))
        ((hB y hy).trans (le_max_right _ _))
      _ = (L : ℝ) * δ ^ (α : ℝ) := by rw [hL, div_mul_cancel₀ _ hδ'.ne']; ring
      _ ≤ _ := mul_le_mul hLC (Real.rpow_le_rpow hδ.le (le_of_not_gt hxy) α.coe_nonneg)
        hδ'.le C.coe_nonneg

end MongeAmpere.LinearDirichlet.Perron

end
