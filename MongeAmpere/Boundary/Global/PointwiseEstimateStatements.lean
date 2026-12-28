/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Defs.HessianMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Premises of the global boundary estimate

The folder `Boundary/Global` derives Savin's global `C^{2,α}(Ω̄)` estimate ([S] Thm 7.3, p. 28) from
two results that are proved elsewhere in the library (`Global/PointwiseBoundaryEstimate.lean`, in
the form `PointwiseC2AlphaSep`, and `Global/PerturbativeInteriorEstimate.lean`). They enter as
explicit named premises:

* `PointwiseC2Alpha d α`: Savin's pointwise boundary estimate, [S] Thm 7.1 (p. 27–28), with
  hypotheses (7.1)–(7.4) at the origin, the inner normal a unit vector `e` (Savin: `e_n`). It is
  assembled in `Pointwise/Assembly*.lean`.
* `InteriorPerturbativeC2Alpha d α`: the perturbative interior `C^{2,α}` estimate (Caffarelli
  [C2] 1990; [S] Rem 7.7, p. 36, used in [S] Cor 7.2 and the proof of Thm 7.3, p. 37): a
  classical convex solution `ε`-close (at scale `t`) to a uniformly convex quadratic polynomial
  `Q`, with right-hand side `ε`-close to `det D²Q` and of small Hölder seminorm, is
  `C^{2,α}`-close to `Q` on the half ball, with a bound LINEAR in `ε`. The non-perturbative
  interior estimate (MA Thm 2, `exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure`) does not
  suffice here: at a point at distance `t` from `∂Ω` it gives `[D²u]_α ≲ t^{-α}` only.

Source: O. Savin, *Pointwise `C^{2,α}` estimates at the boundary for the Monge–Ampère
equation*, JAMS 26 (2013), arXiv:1101.5436.

Both premises are stated with classical (`C²`) solutions, which is all the consumers supply;
a version for viscosity solutions implies them.
-/

public section

open Set Metric
open scoped RealInnerProductSpace

namespace MongeAmpere.GlobalRegularity

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- The tangential part `x' = x - ⟪x, e⟫ e` of `x` (for a unit vector `e`). -/
@[expose] noncomputable def tang (e x : E d) : E d := x - ⟪x, e⟫ • e

/-- The bilinear form `(v, w) ↦ ⟪A v, w⟫` of an operator `A`. -/
@[expose] noncomputable def opForm (A : (E d) →L[ℝ] E d) : (E d) →L[ℝ] (E d) →L[ℝ] ℝ :=
  (innerSL ℝ : (E d) →L[ℝ] (E d) →L[ℝ] ℝ).comp A

theorem opForm_apply (A : (E d) →L[ℝ] E d) (v w : E d) : opForm A v w = ⟪A v, w⟫ := by
  simp [opForm]

/-- The conclusion of [S] Thm 7.1 for fixed data `ρ, λ, Λ, M` and constant `C` (see
`PointwiseC2Alpha`). -/
@[expose] def PointwiseC2AlphaBound (d : ℕ) (α ρ lam Λ M C : ℝ) : Prop :=
  ∀ (e : E d) (Ω : Set (E d)) (u f : (E d) → ℝ) (f₀ : ℝ) (q p : (E d) →L[ℝ] (E d) →L[ℝ] ℝ),
      ‖e‖ = 1 → IsOpen Ω → Convex ℝ Ω →
      ball (ρ • e) ρ ⊆ Ω → Ω ⊆ {x | 0 < ⟪x, e⟫} ∩ ball 0 ρ⁻¹ →
      ConvexOn ℝ (closure Ω) u → ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, (hessianMatrix u x).det = f x) → (∀ x ∈ Ω, lam ≤ f x ∧ f x ≤ Λ) →
      (∀ x ∈ closure Ω, 0 ≤ u x) → u 0 = 0 →
      (∀ ε : ℝ, 0 < ε → ∃ x ∈ closure Ω, u x < ε * ⟪x, e⟫) →
      (∀ x ∈ frontier Ω, ⟪x, e⟫ ≤ ρ → ρ * ‖x‖ ^ 2 ≤ u x ∧ u x ≤ ρ⁻¹ * ‖x‖ ^ 2) →
      lam ≤ f₀ → f₀ ≤ Λ → (∀ x ∈ Ω ∩ ball 0 ρ, |f x - f₀| ≤ M * ‖x‖ ^ α) →
      ‖q‖ ≤ M → ‖p‖ ≤ M →
      (∀ x ∈ frontier Ω ∩ ball 0 ρ,
        |⟪x, e⟫ - q (tang e x) (tang e x) / 2| ≤ M * ‖x‖ ^ (2 + α)) →
      (∀ x ∈ frontier Ω ∩ ball 0 ρ, |u x - p (tang e x) (tang e x) / 2| ≤ M * ‖x‖ ^ (2 + α)) →
      ∃ (c : ℝ) (b : E d) (A : (E d) →L[ℝ] E d), (∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) ∧
        A.det = f₀ ∧ ‖A‖ ≤ C ∧
        ∀ x ∈ Ω ∩ ball 0 ρ, |u x - (c + ⟪b, x⟫ + ⟪A x, x⟫ / 2)| ≤ C * ‖x‖ ^ (2 + α)

/-- **Savin's Theorem 7.1** ([S] p. 27–28), at the origin, inner normal `e`, for classical
solutions. Data: `ρ > 0`, `0 < λ ≤ Λ`, `M`; there is `C = C(M, ρ, λ, Λ, d, α)` such that
for every `Ω, u, f, f₀` and quadratic forms `q, p` (of norm `≤ M`) with
* (7.1) `B_ρ(ρ e) ⊆ Ω ⊆ {⟪x, e⟫ > 0} ∩ B_{1/ρ}`, `Ω` open convex;
* (7.2) `u` convex and continuous on `Ω̄`, `C²` in `Ω`, `det D²u = f`, `λ ≤ f ≤ Λ` in `Ω`;
* (7.3) `u ≥ 0` on `Ω̄`, `u(0) = 0`, and no plane `x_{d+1} = ε ⟪x, e⟫`, `ε > 0`, supports `u`;
* (7.4) `ρ |x|² ≤ u(x) ≤ ρ⁻¹ |x|²` on `∂Ω ∩ {⟪x, e⟫ ≤ ρ}`;
* `f ∈ C^α` at `0`: `|f(x) - f₀| ≤ M |x|^α` on `Ω ∩ B_ρ`, `λ ≤ f₀ ≤ Λ`;
* `∂Ω` and `u|_{∂Ω}` are `C^{2,α}` at `0`: on `∂Ω ∩ B_ρ`,
  `|⟪x, e⟫ - q(x', x')/2| ≤ M |x|^{2+α}` and `|u(x) - p(x', x')/2| ≤ M |x|^{2+α}`;

there is a quadratic polynomial `P₀(x) = c + ⟪b, x⟫ + ⟪A x, x⟫/2` (`A` symmetric) with
`det A = f₀`, `‖A‖ ≤ C` and `|u - P₀| ≤ C |x|^{2+α}` in `Ω ∩ B_ρ`.

Savin takes `p, q` general quadratic polynomials and remarks that (7.1), (7.4) force them to be
homogeneous of degree 2 in `x'`; the homogeneous form is assumed here (a weaker statement).
`c, b` are not constrained (a weaker conclusion than Savin's `P₀`, which has `c = 0`). -/
@[expose] def PointwiseC2Alpha (d : ℕ) (α : ℝ) : Prop :=
  ∀ ρ lam Λ M : ℝ, 0 < ρ → 0 < lam → lam ≤ Λ → 0 ≤ M → ∃ C : ℝ,
      PointwiseC2AlphaBound d α ρ lam Λ M C

/-- The conclusion of the perturbative interior estimate for fixed `λ, Λ`, smallness `ε₀` and
constant `C` (see `InteriorPerturbativeC2Alpha`). -/
@[expose] def PerturbBound (d : ℕ) (α lam Λ ε₀ C : ℝ) : Prop :=
  ∀ (z y : E d) (t ε c : ℝ) (b : E d) (A : (E d) →L[ℝ] E d) (u f : (E d) → ℝ),
    0 < t → 0 ≤ ε → ε ≤ ε₀ → (∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) → (∀ v, 0 ≤ ⟪A v, v⟫) →
    ‖A‖ ≤ Λ → lam ≤ A.det →
    ConvexOn ℝ (ball y t) u → ContDiffOn ℝ 2 u (ball y t) →
    (∀ x ∈ ball y t, (hessianMatrix u x).det = f x) →
    (∀ x ∈ ball y t, |f x - A.det| ≤ ε) →
    (∀ x ∈ ball y t, ∀ x' ∈ ball y t, |f x - f x'| ≤ ε * (‖x - x'‖ / t) ^ α) →
    (∀ x ∈ ball y t, |u x - (c + ⟪b, x - z⟫ + ⟪A (x - z), x - z⟫ / 2)| ≤ ε * t ^ 2) →
    ∀ x ∈ ball y (t / 2),
      ‖fderiv ℝ (fderiv ℝ u) x - opForm A‖ ≤ C * ε ∧
      ∀ x' ∈ ball y (t / 2),
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) x'‖ ≤ C * ε * (‖x - x'‖ / t) ^ α

/-- **Perturbative interior `C^{2,α}` estimate** (Caffarelli [C2]; [S] Rem 7.7, p. 36), at
an arbitrary centre `y` and scale `t`, for classical solutions. Given `0 < λ`, `Λ`, there are
`ε₀ > 0` and `C` such that: if `A` is symmetric, positive semidefinite, `‖A‖ ≤ Λ`,
`det A ≥ λ`, `u` is convex and `C²` in `B_t(y)` with `det D²u = f`, and for some `ε ≤ ε₀`
* `|f - det A| ≤ ε` and `|f(x) - f(x')| ≤ ε (|x - x'|/t)^α` in `B_t(y)`,
* `|u(x) - Q(x)| ≤ ε t²` in `B_t(y)`, `Q(x) = c + ⟪b, x - z⟫ + ⟪A (x - z), x - z⟫/2`,

then in `B_{t/2}(y)`: `‖D²u - A‖ ≤ C ε` and `‖D²u(x) - D²u(x')‖ ≤ C ε (|x - x'|/t)^α`.
(At `t = 1` this is `‖u - Q‖_{C^{2,α}(B_{1/2})} ≤ C ε`; the general case is its rescaling
`x ↦ y + t x`, `u ↦ t⁻² u`.) Here `D²u` is `fderiv ℝ (fderiv ℝ u)` and `A` is compared as the
bilinear form `(v, w) ↦ ⟪A v, w⟫`. -/
@[expose] def InteriorPerturbativeC2Alpha (d : ℕ) (α : ℝ) : Prop :=
  ∀ lam Λ : ℝ, 0 < lam → ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧ PerturbBound d α lam Λ ε₀ C

end MongeAmpere.GlobalRegularity

end
