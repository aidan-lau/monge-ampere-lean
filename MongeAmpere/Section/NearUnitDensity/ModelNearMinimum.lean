/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.NearUnitDensity.Basic
public import MongeAmpere.Basic.SegmentTaylor
public import MongeAmpere.W2p.ContactSet.Defs
public import MongeAmpere.W2p.ContactSet.ModelUniformConvexity
public import MongeAmpere.ModelSolution.Existence
import MongeAmpere.W2p.ContactSet.ModelComparison
import MongeAmpere.Viscosity.ClassicalSolution
import MongeAmpere.Convex.ClosureConvexEnvelope
import MongeAmpere.W2p.InnerParallelSet
import MongeAmpere.Basic.Hessian
import MongeAmpere.Viscosity.Basic

/-!
# The model solution near the minimum: helpers for Lemma G and Lemma 7

Helpers for Section 3 about the model solution `w = w_Ω` of Lemma M (`IsModelSolution`,
`HasModelHessianBound` of `W2p/ContactSet/Defs.lean`):

* `IsModelSolution.eqOn`: uniqueness (the part of Lemma 4(c) used, from Lemma 4A).
* `HasModelThirdBound`: the third-derivative bound of Lemma M.
* `exists_model_bounds`: Lemma M with both bounds, valid for every model solution.
* `IsModelSolution.sectHyp`: `(Ω, w)` satisfies `(H_ε)` for every `ε ∈ (0, 1/2]`.
* `norm_gradient_sub_le`: the argument of Lemma G Step 2 (`w2p:lemG:step2`).
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The interior third-derivative bound of Lemma M (`w2p:lem:model`):
`|D³w(x)[e₁, e₂, e₃]| ≤ C_P(ρ)` for unit vectors and `x ∈ Ω_ρ`. -/
def HasModelThirdBound (CP : ℝ → ℝ) (Ω : Set (E n)) (w : (E n) → ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ x ∈ {x ∈ Ω | ρ < infDist x (frontier Ω)},
    ∀ e₁ e₂ e₃ : E n, ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖e₃‖ = 1 →
      |fderiv ℝ (fderiv ℝ (fderiv ℝ w)) x e₁ e₂ e₃| ≤ CP ρ

/-- The conclusion of Lemma M (`w2p:lem:model`) used in Section 3: `C_P(ρ) ≥ 1`, every
normalized domain carries a model solution, and every model solution satisfies both interior
bounds with the constant `C_P`. -/
def IsModelFamily (CP : ℝ → ℝ) (n : ℕ) : Prop :=
  (∀ ρ : ℝ, 0 < ρ → 1 ≤ CP ρ) ∧
    ∀ Ω : Set (E n), IsOpen Ω → Convex ℝ Ω → ball 0 1 ⊆ Ω → Ω ⊆ ball 0 n →
      (∃ w, IsModelSolution Ω w) ∧
      ∀ w, IsModelSolution Ω w → HasModelHessianBound CP Ω w ∧ HasModelThirdBound CP Ω w

/-! ### Uniqueness of the model solution -/

/-- Uniqueness of the model solution (Lemma 4(c), from Lemma 4A): two model solutions on a
bounded open convex `Ω` agree on `closure Ω`. -/
theorem IsModelSolution.eqOn [NeZero n] {Ω : Set (E n)} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hΩb : Bornology.IsBounded Ω) {w w' : (E n) → ℝ} (hw : IsModelSolution Ω w)
    (hw' : IsModelSolution Ω w') : EqOn w w' (closure Ω) := by
  have key : ∀ {v v' : (E n) → ℝ}, IsModelSolution Ω v → IsModelSolution Ω v' →
      ∀ x ∈ Ω, v' x ≤ v x := by
    intro v v' hv hv'
    obtain ⟨-, hLE⟩ := hv.detHessian hΩo hΩc
    exact le_of_detHessianLE_of_det_ge one_pos hΩo hΩb hv.1 hLE hv'.1 (hv'.2.1.of_le (by norm_num))
      (hv'.2.2.1.subset subset_closure hΩc) (fun x hx => (hv'.2.2.2.1 x hx).ge)
      (fun x hx => by rw [hv.2.2.2.2 x hx, hv'.2.2.2.2 x hx])
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · exact le_antisymm (key hw' hw x hxΩ) (key hw hw' x hxΩ)
  · have hfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩo.interior_eq]⟩
    rw [hw.2.2.2.2 x hfr, hw'.2.2.2.2 x hfr]

/-- Functions agreeing on an open set have the same derivative there. -/
theorem eqOn_fderiv_of_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (E n)} (hU : IsOpen U) {f g : (E n) → F} (h : EqOn f g U) :
    EqOn (fderiv ℝ f) (fderiv ℝ g) U := fun _ hx =>
  Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hU.mem_nhds hx) h)

theorem eqOn_gradient_of_eqOn {U : Set (E n)} (hU : IsOpen U) {f g : (E n) → ℝ}
    (h : EqOn f g U) : EqOn (gradient f) (gradient g) U := fun x hx => by
  simp only [gradient, eqOn_fderiv_of_eqOn hU h hx]

/-- The bounds of Lemma M transfer between model solutions. -/
theorem HasModelHessianBound.of_eqOn {CP : ℝ → ℝ} {Ω : Set (E n)} (hΩo : IsOpen Ω)
    {w w' : (E n) → ℝ} (h : HasModelHessianBound CP Ω w) (heq : EqOn w w' Ω) :
    HasModelHessianBound CP Ω w' := by
  intro ρ hρ x hx
  rw [← eqOn_fderiv_of_eqOn hΩo (eqOn_gradient_of_eqOn hΩo heq) hx.1]
  exact h ρ hρ x hx

theorem HasModelThirdBound.of_eqOn {CP : ℝ → ℝ} {Ω : Set (E n)} (hΩo : IsOpen Ω)
    {w w' : (E n) → ℝ} (h : HasModelThirdBound CP Ω w) (heq : EqOn w w' Ω) :
    HasModelThirdBound CP Ω w' := by
  intro ρ hρ x hx e₁ e₂ e₃ h₁ h₂ h₃
  rw [← eqOn_fderiv_of_eqOn hΩo (eqOn_fderiv_of_eqOn hΩo (eqOn_fderiv_of_eqOn hΩo heq)) hx.1]
  exact h ρ hρ x hx e₁ e₂ e₃ h₁ h₂ h₃

/-- **Lemma M** (`w2p:lem:model`) with both interior bounds, for every model solution (by
uniqueness). `hF7`, `hF8a`, `hF8b`, `hF8c`, `hF9` are the public statements of (F7), (F8a), (F8b),
(F8c), (F9), verbatim. -/
theorem exists_model_bounds
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    (hF8a : ∀ {n : ℕ} [NeZero n] {M : ℝ}, 1 ≤ M →
      ∃ C : ℝ, ∀ (U : Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n) → ℝ),
        MongeAmpere.IsSmoothUniformlyConvexDomain U → ContDiffOn ℝ 4 v (closure U) →
        ConvexOn ℝ (closure U) v → (∀ x ∈ U, (fderiv ℝ (gradient v) x).det = 1) →
        (∀ x ∈ frontier U, v x = 0) → (∀ x ∈ U, |v x| + ‖gradient v x‖ ≤ M) →
        ∀ x ∈ U, |v x| * ‖fderiv ℝ (gradient v) x‖ ≤ C)
    (hF8b : ∀ {n : ℕ} [NeZero n] {lam Lam : ℝ}, 0 < lam → lam ≤ Lam →
      ∃ αbar C : ℝ, 0 < αbar ∧ αbar < 1 ∧
        ∀ (F : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ)
          (v : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
          ConcaveOn ℝ {A | IsSelfAdjoint A} F →
          (∀ A P : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), IsSelfAdjoint A →
            P.IsPositive → lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖) →
          ContDiffOn ℝ 4 v (Metric.ball 0 1) →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            F (fderiv ℝ (gradient v) x) = 0) →
          (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, |v x| ≤ M) →
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
            ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
              ‖fderiv ℝ (gradient v) x - fderiv ℝ (gradient v) y‖ ≤
                C * (M + |F 0|) * dist x y ^ αbar)
    (hF8c : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}, IsOpen U →
      U.Nonempty → Convex ℝ U → Bornology.IsBounded U →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w (closure U) ∧ ConvexOn ℝ U w ∧
        MongeAmpere.IsAlexandrovMeasure U w (volume.restrict U) ∧
          (∀ x ∈ frontier U, w x = 0) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContinuousOn w' (closure U) → ConvexOn ℝ U w' →
          MongeAmpere.IsAlexandrovMeasure U w' (volume.restrict U) →
            (∀ x ∈ frontier U, w' x = 0) → EqOn w' w (closure U))
    (hF9 : ∀ {n : ℕ} [NeZero n] {β θ : ℝ}, 0 < β → β < 1 → 0 < θ →
      ∃ C : ℝ, ∀ (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
        (g : EuclideanSpace ℝ (Fin n) → ℝ) (M : ℝ),
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), (a x).IsSymm) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ ξ : EuclideanSpace ℝ (Fin n),
            θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
              ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) →
        (∀ i j, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
            ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
              |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹) →
        (∀ r : ℝ, r < 3 / 4 → ∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (Metric.ball 0 r) g β C') →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4),
          ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) = 0) →
        (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (3 / 4), |g x| ≤ M) →
        MongeAmpere.HasC2AlphaBound (Metric.ball 0 (1 / 2)) g β (C * M))
    (hn : 2 ≤ n) :
    ∃ CP : ℝ → ℝ, IsModelFamily CP n := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨CP, hCP, h⟩ := exists_model_solution hF7 hF8a hF8b hF8c hF9 hn
  refine ⟨CP, hCP, fun Ω hΩo hΩc hB1 hBn => ?_⟩
  obtain ⟨w₀, h1, h2, h3, h4, h5, h6⟩ := h Ω hΩo hΩc hB1 hBn
  have hw₀ : IsModelSolution Ω w₀ := ⟨h1, h2, h3, h4, h5⟩
  refine ⟨⟨w₀, hw₀⟩, fun w hw => ?_⟩
  have heq : EqOn w₀ w Ω :=
    (hw₀.eqOn hΩo hΩc (isBounded_ball.subset hBn) hw).mono subset_closure
  exact ⟨HasModelHessianBound.of_eqOn hΩo (fun ρ hρ x hx => (h6 ρ hρ x hx).1) heq,
    HasModelThirdBound.of_eqOn hΩo (fun ρ hρ x hx => (h6 ρ hρ x hx).2) heq⟩

/-! ### Elementary facts on the model solution -/

/-- `(Ω, w)` satisfies `(H_ε)` for every `ε ∈ (0, 1/2]` (Lemma A(c)). -/
theorem IsModelSolution.sectHyp {Ω : Set (E n)} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n) {w : (E n) → ℝ} (hw : IsModelSolution Ω w)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) : NearUnitSolution Ω w ε := by
  obtain ⟨hGE, hLE⟩ := hw.detHessian hΩo hΩc
  exact ⟨hΩo, hΩc, hB1, hBn, hw.1, hw.2.2.1.subset subset_closure hΩc, hw.2.2.2.2, hε, hε2,
    hGE.mono_const (by linarith), hLE.mono_const (by linarith)⟩

/-- `D²w(z, z) = ⟪D²w z, z⟫` in the form used by the Taylor lemmas. -/
theorem fderiv_fderiv_eq_inner (w : (E n) → ℝ) (x z : E n) :
    fderiv ℝ (fderiv ℝ w) x z z = ⟪fderiv ℝ (gradient w) x z, z⟫ :=
  (hessian_inner w x z z).symm

/-- `|D³w(y)(z, z, z)| ≤ C ‖z‖³` from the bound on unit vectors. -/
theorem abs_fderiv3_le {w : (E n) → ℝ} {y : E n} {C : ℝ} (_hC0 : 0 ≤ C)
    (h : ∀ e₁ e₂ e₃ : E n, ‖e₁‖ = 1 → ‖e₂‖ = 1 → ‖e₃‖ = 1 →
      |fderiv ℝ (fderiv ℝ (fderiv ℝ w)) y e₁ e₂ e₃| ≤ C) (z : E n) :
    |fderiv ℝ (fderiv ℝ (fderiv ℝ w)) y z z z| ≤ C * ‖z‖ ^ 3 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  set e := ‖z‖⁻¹ • z with he
  have hen : ‖e‖ = 1 := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hzn, inv_mul_cancel₀ hzn.ne']
  have hze : z = ‖z‖ • e := by rw [he, smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
  have := h e e e hen hen hen
  have hD : fderiv ℝ (fderiv ℝ (fderiv ℝ w)) y z z z =
      ‖z‖ ^ 3 * fderiv ℝ (fderiv ℝ (fderiv ℝ w)) y e e e := by
    conv_lhs => rw [hze]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hD, abs_mul, abs_of_pos (by positivity), mul_comm C]
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-! ### The argument of Lemma G Step 2 -/

/-- The argument of Lemma G, Step 2 (`w2p:lemG:step2`): let `u` be convex on the open set `Ω`
and differentiable at `y₁`, `|u - w| ≤ η` on `Ω` (`η > 0`), and let `w` be `C²` on an open
`V ⊆ Ω` containing `B_r(y₁)` with `D²w(v, v) ≤ C ‖v‖²` on `V`. If `2 (η/C)^{1/2} < r` then
`|∇u(y₁) - ∇w(y₁)| ≤ 2 (C η)^{1/2}`. -/
theorem norm_gradient_sub_le {Ω V : Set (E n)} {u w : (E n) → ℝ} {y₁ : E n} {η C r : ℝ}
    (huc : ConvexOn ℝ Ω u) (hy₁ : y₁ ∈ Ω) (hud : DifferentiableAt ℝ u y₁) (hVo : IsOpen V)
    (hVΩ : V ⊆ Ω) (hball : ball y₁ r ⊆ V) (hw2 : ContDiffOn ℝ 2 w V)
    (hwC : ∀ y ∈ V, ∀ v : E n, fderiv ℝ (fderiv ℝ w) y v v ≤ C * ‖v‖ ^ 2)
    (hη : ∀ x ∈ Ω, |u x - w x| ≤ η) (hη0 : 0 < η) (hC : 0 < C)
    (ht : 2 * Real.sqrt (η / C) < r) :
    ‖gradient u y₁ - gradient w y₁‖ ≤ 2 * Real.sqrt (C * η) := by
  set q := gradient u y₁ - gradient w y₁ with hq
  rcases eq_or_ne q 0 with h0 | hq0
  · rw [h0, norm_zero]; positivity
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  set a := Real.sqrt (η / C) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (div_pos hη0 hC)
  have ha2 : a ^ 2 = η / C := Real.sq_sqrt (div_pos hη0 hC).le
  set t := 2 * a with htdef
  set z := (t / ‖q‖) • q with hz
  have hzn : ‖z‖ = t := by
    rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hqn.ne']
  have hseg : ∀ τ ∈ Icc (0 : ℝ) 1, y₁ + τ • z ∈ V := by
    intro τ hτ
    refine hball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hτ.1, hzn]
    calc τ * t ≤ 1 * t := mul_le_mul_of_nonneg_right hτ.2 (by positivity)
      _ < r := by rw [one_mul]; exact ht
  have hyz : y₁ + z ∈ Ω := hVΩ (by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩)
  have hsupp := isSupportingAt_gradient_of_convexOn huc hy₁ hud (y₁ + z) hyz
  rw [add_sub_cancel_left] at hsupp
  have hy₁V : y₁ ∈ V := by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩
  have htay := taylor_two_upper hVo hw2 hseg (b := C * ‖z‖ ^ 2) fun τ hτ => hwC _ (hseg τ hτ) z
  rw [← inner_gradient_left] at htay
  have h1 := hη y₁ hy₁
  have h2 := hη (y₁ + z) hyz
  rw [abs_le] at h1 h2
  -- `⟪q, z⟫ ≤ 2η + C t²/2`
  have hqz : ⟪q, z⟫ ≤ 2 * η + C * t ^ 2 / 2 := by
    rw [hq, inner_sub_left, hzn] at *
    rw [hzn] at htay
    linarith
  have hqz' : ⟪q, z⟫ = t * ‖q‖ := by
    rw [hz, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [hqz'] at hqz
  have hCη : Real.sqrt (C * η) = C * a := by
    rw [ha, ← Real.sqrt_sq (by positivity : 0 ≤ C), ← Real.sqrt_mul (sq_nonneg C),
      Real.sqrt_sq hC.le]
    congr 1
    field_simp
  rw [hCη]
  have hη' : η = C * a ^ 2 := by rw [ha2]; field_simp
  have : t * ‖q‖ ≤ t * (2 * (C * a)) := by
    rw [htdef] at hqz ⊢
    nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

end MongeAmpere

end
