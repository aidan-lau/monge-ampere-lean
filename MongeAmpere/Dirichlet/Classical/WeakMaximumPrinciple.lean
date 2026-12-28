/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Classical.ComparisonPrinciple
public import Mathlib.Analysis.Matrix.Order

/-!
# The weak maximum principle for `L = a^{ij} ∂_{ij}`

Gilbarg–Trudinger, Theorem 3.1, with `b = 0`, `c = 0`: let
`Ω ⊆ ℝ^d` (`d > 0`) be bounded and open, `a(x)` positive definite at every `x ∈ Ω`, and
`w ∈ C²(Ω) ∩ C(Ω̄)` with `Lw = ∑ᵢⱼ a^{ij} ∂ᵢⱼ w ≥ 0` in `Ω`. Then `sup_Ω w = sup_∂Ω w`.

No bound on the coefficients and no uniform ellipticity is needed when there is no first-order
term: the perturbation `w + ε (‖x‖² - R²)` has `L(ε‖x‖²) = 2ε tr a > 0`.

* `sum_sum_mul_nonneg_of_posSemidef`: `∑ᵢⱼ aᵢⱼ Pᵢⱼ ≥ 0` for `a, P ≥ 0` (Schur product theorem);
* `hessianMatrix_neg`: `D²(-w) = -D²w`;
* `le_of_forall_frontier_le_of_ellipticOp`: `w ≤ M` on `∂Ω` implies `w ≤ M` on `Ω̄`;
* `exists_isMaxOn_frontier_of_ellipticOp`: the maximum of `w` over `Ω̄` is attained on `∂Ω`;
* `sSup_image_eq_sSup_image_frontier_of_ellipticOp`: `sup_Ω w = sup_∂Ω w`;
* `le_of_frontier_le_of_ellipticOp_nonpos`: the minimum principle for `Lw ≤ 0`.
-/

@[expose] public section

open Matrix Set Filter
open scoped Topology

namespace MongeAmpere

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `∑ᵢⱼ Aᵢⱼ Bᵢⱼ ≥ 0` for positive semidefinite real matrices `A, B` (Schur product theorem). -/
theorem sum_sum_mul_nonneg_of_posSemidef {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ ∑ i, ∑ j, A i j * B i j := by
  have h := (hA.hadamard hB).dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))
  simpa [dotProduct, mulVec, hadamard] using h

/-- The Hessian matrix of `-w` is `-D²w`. -/
theorem hessianMatrix_neg (w : (E d) → ℝ) (x : E d) :
    hessianMatrix (fun y => -w y) x = -hessianMatrix w x := by
  ext i j
  have h1 : fderiv ℝ (fun y => -w y) = fun y => -fderiv ℝ w y := funext fun y => fderiv_neg
  simp [hessianMatrix, h1]

/-- **Weak maximum principle** (Gilbarg–Trudinger, Theorem 3.1): let `Ω ⊆ ℝ^d` (`d > 0`) be bounded
and open, `a(x)` positive definite for `x ∈ Ω`, and `w` continuous on `Ω̄` and `C²` in `Ω` with
`∑ᵢⱼ aᵢⱼ ∂ᵢⱼ w ≥ 0` in `Ω`. If `w ≤ M` on `∂Ω`, then `w ≤ M` on `Ω̄`. -/
theorem le_of_forall_frontier_le_of_ellipticOp (hd : 0 < d) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {a : (E d) → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ x ∈ Ω, (a x).PosDef) {w : (E d) → ℝ} (hwc : ContinuousOn w (closure Ω))
    (hw2 : ContDiffOn ℝ 2 w Ω) (hLw : ∀ x ∈ Ω, 0 ≤ ∑ i, ∑ j, a x i j * hessianMatrix w x i j)
    {M : ℝ} (hbd : ∀ x ∈ frontier Ω, w x ≤ M) :
    ∀ x ∈ closure Ω, w x ≤ M := by
  intro x₀ hx₀
  by_contra hlt
  push Not at hlt
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hΩb.closure
  set K : ℝ := R ^ 2 with hK
  have hRnn : 0 ≤ R := (norm_nonneg x₀).trans (hR x₀ hx₀)
  have hK0 : 0 ≤ K := sq_nonneg R
  have hnK : ∀ x ∈ closure Ω, ‖x‖ ^ 2 ≤ K := fun x hx =>
    pow_le_pow_left₀ (norm_nonneg x) (hR x hx) 2
  set δ := w x₀ - M with hδ
  have hδ0 : 0 < δ := sub_pos.2 hlt
  set ε := δ / (2 * (K + 1)) with hε
  have hε0 : 0 < ε := div_pos hδ0 (by linarith)
  have hεK : ε * K ≤ δ / 2 := by
    have : ε * (2 * (K + 1)) = δ := div_mul_cancel₀ δ (by linarith)
    nlinarith
  set g : (E d) → ℝ := fun y => w y + ε * (‖y‖ ^ 2 - K) - (fun _ => M) y with hg
  have hg0 : 0 < g x₀ := by
    have : 0 ≤ ε * ‖x₀‖ ^ 2 := mul_nonneg hε0.le (sq_nonneg _)
    simp only [g]
    nlinarith
  have hgc : ContinuousOn g (closure Ω) :=
    (hwc.add (continuousOn_const.mul ((continuous_norm.pow 2).continuousOn.sub
      continuousOn_const))).sub continuousOn_const
  obtain ⟨xb, hxb, hmax⟩ := hΩb.isCompact_closure.exists_isMaxOn ⟨x₀, hx₀⟩ hgc
  have hxbΩ : xb ∈ Ω := by
    by_contra hn
    have hfr : xb ∈ frontier Ω := ⟨hxb, by rwa [hΩo.interior_eq]⟩
    have h1 := hbd xb hfr
    have h2 : ε * (‖xb‖ ^ 2 - K) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε0.le (sub_nonpos.2 (hnK xb hxb))
    have h3 : g x₀ ≤ g xb := hmax hx₀
    simp only [g] at h3 hg0
    linarith
  have hloc : IsLocalMax g xb :=
    hmax.isLocalMax (Filter.mem_of_superset (hΩo.mem_nhds hxbΩ) subset_closure)
  have hP := posSemidef_hessianMatrix_sub_of_isLocalMax hΩo (contDiffOn_const (c := M)) hw2
    hxbΩ hloc
  have h0 : hessianMatrix (fun _ : E d => M) xb = 0 := by
    ext i j
    simp [hessianMatrix]
  rw [h0] at hP
  have hS := sum_sum_mul_nonneg_of_posSemidef (ha xb hxbΩ).posSemidef hP
  have htr : 0 < ∑ i, a xb i i :=
    Finset.sum_pos (fun i _ => (ha xb hxbΩ).diag_pos) Finset.univ_nonempty
  have hexp : ∑ i, ∑ j, a xb i j * (0 - (hessianMatrix w xb + (2 * ε) • 1)) i j =
      -(∑ i, ∑ j, a xb i j * hessianMatrix w xb i j) - 2 * ε * ∑ i, a xb i i := by
    have hent : ∀ i j, a xb i j * (0 - (hessianMatrix w xb + (2 * ε) • 1)) i j =
        -(a xb i j * hessianMatrix w xb i j) - 2 * ε * (if i = j then a xb i j else 0) := by
      intro i j
      by_cases h : i = j
      · subst h; simp; ring
      · simp [Matrix.one_apply_ne h, h]
    simp only [hent, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hexp] at hS
  have := hLw xb hxbΩ
  nlinarith

/-- **Weak maximum principle**, attained form: under the hypotheses of
`le_of_forall_frontier_le_of_ellipticOp` and `Ω ≠ ∅`, the maximum of `w` over `Ω̄` is attained
at a point of `∂Ω`. -/
theorem exists_isMaxOn_frontier_of_ellipticOp (hd : 0 < d) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty) {a : (E d) → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ x ∈ Ω, (a x).PosDef) {w : (E d) → ℝ} (hwc : ContinuousOn w (closure Ω))
    (hw2 : ContDiffOn ℝ 2 w Ω) (hLw : ∀ x ∈ Ω, 0 ≤ ∑ i, ∑ j, a x i j * hessianMatrix w x i j) :
    ∃ x₁ ∈ frontier Ω, IsMaxOn w (closure Ω) x₁ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hne : Ω ≠ univ := fun h => NormedSpace.unbounded_univ ℝ (E d) (h ▸ hΩb)
  have hfne : (frontier Ω).Nonempty := nonempty_frontier_iff.2 ⟨hΩne, hne⟩
  have hfc : IsCompact (frontier Ω) :=
    hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨x₁, hx₁, hmax⟩ :=
    hfc.exists_isMaxOn hfne (hwc.mono frontier_subset_closure)
  exact ⟨x₁, hx₁, fun x hx =>
    le_of_forall_frontier_le_of_ellipticOp hd hΩo hΩb ha hwc hw2 hLw (fun y hy => hmax hy) x hx⟩

/-- **Weak maximum principle**, `sup_Ω w = sup_∂Ω w` (Gilbarg–Trudinger, Theorem 3.1), for `Ω ≠ ∅`.
-/
theorem sSup_image_eq_sSup_image_frontier_of_ellipticOp (hd : 0 < d) {Ω : Set (E d)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    {a : (E d) → Matrix (Fin d) (Fin d) ℝ} (ha : ∀ x ∈ Ω, (a x).PosDef) {w : (E d) → ℝ}
    (hwc : ContinuousOn w (closure Ω)) (hw2 : ContDiffOn ℝ 2 w Ω)
    (hLw : ∀ x ∈ Ω, 0 ≤ ∑ i, ∑ j, a x i j * hessianMatrix w x i j) :
    sSup (w '' Ω) = sSup (w '' frontier Ω) := by
  obtain ⟨x₁, hx₁, hmax⟩ := exists_isMaxOn_frontier_of_ellipticOp hd hΩo hΩb hΩne ha hwc hw2 hLw
  have hfr : sSup (w '' frontier Ω) = w x₁ :=
    IsGreatest.csSup_eq ⟨mem_image_of_mem w hx₁, by
      rintro _ ⟨y, hy, rfl⟩
      exact hmax (frontier_subset_closure hy)⟩
  rw [hfr]
  have hcl : w x₁ ∈ closure (w '' Ω) :=
    ((hwc x₁ (frontier_subset_closure hx₁)).mono subset_closure).mem_closure_image
      (frontier_subset_closure hx₁)
  exact (isLUB_of_mem_closure (by
    rintro _ ⟨y, hy, rfl⟩
    exact hmax (subset_closure hy)) hcl).sSup_eq

/-- **Weak minimum principle**: as `le_of_forall_frontier_le_of_ellipticOp` for `Lw ≤ 0`: if
`M ≤ w` on `∂Ω`, then `M ≤ w` on `Ω̄`. -/
theorem le_of_frontier_le_of_ellipticOp_nonpos (hd : 0 < d) {Ω : Set (E d)} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {a : (E d) → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ x ∈ Ω, (a x).PosDef) {w : (E d) → ℝ} (hwc : ContinuousOn w (closure Ω))
    (hw2 : ContDiffOn ℝ 2 w Ω) (hLw : ∀ x ∈ Ω, ∑ i, ∑ j, a x i j * hessianMatrix w x i j ≤ 0)
    {M : ℝ} (hbd : ∀ x ∈ frontier Ω, M ≤ w x) :
    ∀ x ∈ closure Ω, M ≤ w x := by
  intro x hx
  have h := le_of_forall_frontier_le_of_ellipticOp hd hΩo hΩb ha (w := fun y => -w y) hwc.neg
    hw2.neg (fun y hy => by
      rw [hessianMatrix_neg]
      simpa [Finset.sum_neg_distrib] using neg_nonneg.2 (hLw y hy))
    (M := -M) (fun y hy => neg_le_neg (hbd y hy)) x hx
  linarith

end MongeAmpere

end
