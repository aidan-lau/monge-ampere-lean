/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Evans–Krylov: supergradients of concave elliptic operators

Let `F` be concave on the self-adjoint
operators of `ℝⁿ` with `lam ‖P‖ ≤ F (A + P) - F A ≤ Lam ‖P‖` for self-adjoint `A` and positive `P`
(the hypotheses of (F8b), `w2p:F:evanskrylov`). Then at every self-adjoint `X` there is a
coefficient `a` with `lam ≤ a ≤ Lam` (`EllipticCoeff`) such that `F Y ≤ F X + tr (a (Y - X))` for
all self-adjoint `Y`.

## Proof

* `G D = F (X + sym D)` with `sym D = (D + D†) / 2` is concave on all operators.
* `N D = inf_{t > 0} (G 0 - G (t D)) / t` is finite (`F (Y + S) ≤ F Y + Lam ‖S‖`), positively
  homogeneous and subadditive (monotone difference quotients and midpoint concavity).
* Hahn–Banach (`exists_extension_of_le_sublinear`) gives a linear `g ≤ N`, so
  `G D ≤ G 0 - g D`; `-g` is represented as `D ↦ tr (a D)` by nondegeneracy of the trace form.
* Rank-one tests `P = ξ ⊗ ξ` give `lam ‖ξ‖² ≤ ⟪a ξ, ξ⟫ ≤ Lam ‖ξ‖²`.

## Main results

* `exists_traceComp_eq`: every linear functional on operators is `D ↦ tr (a D)`.
* `traceComp_rankOne`: `tr (a (ξ ⊗ ξ)) = ⟪a ξ, ξ⟫`.
* `le_add_norm_of_ellipticity`: `F (Y + S) ≤ F Y + Lam ‖S‖` for self-adjoint `Y`, `S`.
* `exists_supergradient`: the supergradient.
-/

@[expose] public section

namespace MongeAmpere

open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin n)

/-! ### The trace form -/

theorem traceComp_add_left (a b H : Eu →L[ℝ] Eu) :
    traceComp (a + b) H = traceComp a H + traceComp b H := by
  simp only [traceComp, ContinuousLinearMap.add_comp, ContinuousLinearMap.toLinearMap_add,
    map_add]

theorem traceComp_smul_left (a H : Eu →L[ℝ] Eu) (c : ℝ) :
    traceComp (c • a) H = c * traceComp a H := by
  simp only [traceComp, ContinuousLinearMap.smul_comp, ContinuousLinearMap.toLinearMap_smul,
    map_smul, smul_eq_mul]

/-- `tr (a a†) = Σ ‖a† eₖ‖²`; it vanishes only for `a = 0`. -/
theorem eq_zero_of_traceComp_star_self (a : Eu →L[ℝ] Eu) (h : traceComp a (star a) = 0) :
    a = 0 := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [traceComp_eq_sum_inner a (star a) b] at h
  have hk : ∀ k, ⟪b k, a (star a (b k))⟫ = ‖star a (b k)‖ ^ 2 := fun k => by
    rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  simp only [hk] at h
  have h0 : ∀ k, star a (b k) = 0 := fun k => by
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖star a (b i)‖)).1 h k
      (Finset.mem_univ k)
    simpa using this
  have hs : star a = 0 := by
    apply ContinuousLinearMap.coe_injective
    apply b.toBasis.ext
    intro k
    simpa using h0 k
  simpa using congrArg star hs

/-- **Trace duality**: every linear functional on the operators of `ℝⁿ` is `D ↦ tr (a D)`. -/
theorem exists_traceComp_eq (ℓ : (Eu →L[ℝ] Eu) →ₗ[ℝ] ℝ) :
    ∃ a : Eu →L[ℝ] Eu, ∀ D, traceComp a D = ℓ D := by
  let Φ : (Eu →L[ℝ] Eu) →ₗ[ℝ] Module.Dual ℝ (Eu →L[ℝ] Eu) :=
    LinearMap.mk₂ ℝ (fun a D => traceComp a D) traceComp_add_left
      (fun c a D => by rw [traceComp_smul_left, smul_eq_mul]) traceComp_add_right
      (fun c a D => by rw [traceComp_smul_right, smul_eq_mul])
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro a ha
    have h1 : Φ a (star a) = 0 := by rw [LinearMap.mem_ker.1 ha]; rfl
    exact eq_zero_of_traceComp_star_self a h1
  have hsurj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).1 hinj
  obtain ⟨a, ha⟩ := hsurj ℓ
  exact ⟨a, fun D => congrArg (fun φ => φ D) ha⟩

/-! ### Rank-one operators -/

/-- The rank-one operator `ξ ⊗ ξ : x ↦ ⟪ξ, x⟫ ξ`. -/
noncomputable def rankOneSymm (ξ : Eu) : Eu →L[ℝ] Eu := (innerSL ℝ ξ).smulRight ξ

theorem rankOneSymm_apply (ξ x : Eu) : rankOneSymm ξ x = ⟪ξ, x⟫ • ξ := rfl

theorem traceComp_rankOne (a : Eu →L[ℝ] Eu) (ξ : Eu) : traceComp a (rankOneSymm ξ) = ⟪a ξ, ξ⟫ := by
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [traceComp_eq_sum_inner a _ b]
  simp only [rankOneSymm_apply, map_smul, real_inner_smul_right]
  rw [b.sum_inner_mul_inner ξ (a ξ), real_inner_comm]

theorem isPositive_rankOne (ξ : Eu) : (rankOneSymm ξ).IsPositive := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · change ⟪rankOneSymm ξ x, y⟫ = ⟪x, rankOneSymm ξ y⟫
    simp only [rankOneSymm_apply, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm x ξ]; ring
  · simp only [ContinuousLinearMap.reApplyInnerSelf, rankOneSymm_apply, real_inner_smul_left,
      RCLike.re_to_real]
    exact mul_self_nonneg _

theorem norm_rankOne_le (ξ : Eu) : ‖rankOneSymm ξ‖ ≤ ‖ξ‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [rankOneSymm_apply, norm_smul, Real.norm_eq_abs]
  calc |⟪ξ, x⟫| * ‖ξ‖ ≤ ‖ξ‖ * ‖x‖ * ‖ξ‖ :=
        mul_le_mul_of_nonneg_right (abs_real_inner_le_norm ξ x) (norm_nonneg ξ)
    _ = ‖ξ‖ ^ 2 * ‖x‖ := by ring

theorem sq_norm_le_norm_rankOne (ξ : Eu) : ‖ξ‖ ^ 2 ≤ ‖rankOneSymm ξ‖ := by
  rcases eq_or_ne ξ 0 with h | h
  · subst h; simp
  have hξ : 0 < ‖ξ‖ := norm_pos_iff.2 h
  have h1 := (rankOneSymm ξ).le_opNorm ξ
  rw [rankOneSymm_apply, norm_smul, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at h1
  nlinarith

/-! ### Consequences of the ellipticity hypothesis -/

section Ellipticity

variable {lam Lam : ℝ} {F : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}

/-- `c • 1 - S` is positive when `S` is self-adjoint with `‖S‖ ≤ c`. -/
theorem isPositive_smul_one_sub {S : Eu →L[ℝ] Eu} (hS : IsSelfAdjoint S) {c : ℝ}
    (hc : ‖S‖ ≤ c) : (c • (1 : Eu →L[ℝ] Eu) - S).IsPositive := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · change ⟪(c • (1 : Eu →L[ℝ] Eu) - S) x, y⟫ = ⟪x, (c • (1 : Eu →L[ℝ] Eu) - S) y⟫
    simp only [sub_apply, smul_apply,
      one_apply_eq_self, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    have h := ContinuousLinearMap.adjoint_inner_right S x y
    rw [hS.adjoint_eq] at h
    rw [h]
  · simp only [ContinuousLinearMap.reApplyInnerSelf, sub_apply,
      smul_apply, one_apply_eq_self, inner_sub_left,
      real_inner_smul_left, RCLike.re_to_real, real_inner_self_eq_norm_sq]
    have h1 : ⟪S x, x⟫ ≤ ‖S‖ * ‖x‖ ^ 2 := by
      calc ⟪S x, x⟫ ≤ ‖S x‖ * ‖x‖ := real_inner_le_norm _ _
        _ ≤ ‖S‖ * ‖x‖ * ‖x‖ := mul_le_mul_of_nonneg_right (S.le_opNorm x) (norm_nonneg x)
        _ = ‖S‖ * ‖x‖ ^ 2 := by ring
    nlinarith [sq_nonneg ‖x‖]

theorem norm_one_clm_le : ‖(1 : Eu →L[ℝ] Eu)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp

/-- Upper Lipschitz bound from ellipticity: `F (Y + S) ≤ F Y + Lam ‖S‖`. -/
theorem le_add_norm_of_ellipticity (hlam : 0 ≤ lam) (hLam : 0 ≤ Lam)
    (hell : ∀ A P : Eu →L[ℝ] Eu, IsSelfAdjoint A → P.IsPositive →
      lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖)
    {Y S : Eu →L[ℝ] Eu} (hY : IsSelfAdjoint Y) (hS : IsSelfAdjoint S) :
    F (Y + S) ≤ F Y + Lam * ‖S‖ := by
  have hP := isPositive_smul_one_sub hS le_rfl
  have h1 := (hell (Y + S) _ (hY.add hS) hP).1
  have hP' : (‖S‖ • (1 : Eu →L[ℝ] Eu)).IsPositive := by
    simpa using isPositive_smul_one_sub (IsSelfAdjoint.zero (Eu →L[ℝ] Eu))
      (c := ‖S‖) (by simp)
  have h2 := (hell Y (‖S‖ • (1 : Eu →L[ℝ] Eu)) hY hP').2
  have heq : Y + S + (‖S‖ • (1 : Eu →L[ℝ] Eu) - S) = Y + ‖S‖ • (1 : Eu →L[ℝ] Eu) := by abel
  rw [heq] at h1
  have h3 : ‖‖S‖ • (1 : Eu →L[ℝ] Eu)‖ ≤ ‖S‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg S)]
    exact mul_le_of_le_one_right (norm_nonneg S) norm_one_clm_le
  have h4 : 0 ≤ lam * ‖‖S‖ • (1 : Eu →L[ℝ] Eu) - S‖ := mul_nonneg hlam (norm_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h3 hLam]

end Ellipticity

/-! ### The symmetric part -/

/-- The symmetric part `(D + D†) / 2` of an operator. -/
noncomputable def symPart (D : Eu →L[ℝ] Eu) : Eu →L[ℝ] Eu := (1 / 2 : ℝ) • (D + star D)

theorem isSelfAdjoint_symPart (D : Eu →L[ℝ] Eu) : IsSelfAdjoint (symPart D) := by
  rw [IsSelfAdjoint, symPart, star_smul, star_add, star_star, star_trivial, add_comm]

theorem symPart_of_isSelfAdjoint {D : Eu →L[ℝ] Eu} (hD : IsSelfAdjoint D) : symPart D = D := by
  rw [symPart, hD.star_eq, ← two_smul ℝ D, smul_smul]
  norm_num

theorem symPart_add (D₁ D₂ : Eu →L[ℝ] Eu) : symPart (D₁ + D₂) = symPart D₁ + symPart D₂ := by
  simp only [symPart, star_add, ← smul_add]
  congr 1
  abel

theorem symPart_smul (c : ℝ) (D : Eu →L[ℝ] Eu) : symPart (c • D) = c • symPart D := by
  simp only [symPart, star_smul, star_trivial, smul_add, smul_smul]
  rw [mul_comm c]

theorem symPart_zero : symPart (0 : Eu →L[ℝ] Eu) = 0 := by simp [symPart]

theorem traceComp_neg_right (a H : Eu →L[ℝ] Eu) : traceComp a (-H) = -traceComp a H := by
  rw [← neg_one_smul ℝ H, traceComp_smul_right]; ring

/-! ### The supergradient -/

section Supergradient

variable {lam Lam : ℝ} {F : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ}

/-- **Supergradient of a concave elliptic operator**: at every self-adjoint `X`
there is `a` with `lam ≤ a ≤ Lam` and `F Y ≤ F X + tr (a (Y - X))` for all self-adjoint `Y`. -/
theorem exists_supergradient (hlam : 0 ≤ lam) (hLam : 0 ≤ Lam)
    (hconc : ConcaveOn ℝ {A | IsSelfAdjoint A} F)
    (hell : ∀ A P : Eu →L[ℝ] Eu, IsSelfAdjoint A → P.IsPositive →
      lam * ‖P‖ ≤ F (A + P) - F A ∧ F (A + P) - F A ≤ Lam * ‖P‖)
    {X : Eu →L[ℝ] Eu} (hX : IsSelfAdjoint X) :
    ∃ a : Eu →L[ℝ] Eu, EllipticCoeff lam Lam a ∧
      ∀ Y, IsSelfAdjoint Y → F Y ≤ F X + traceComp a (Y - X) := by
  set G : (Eu →L[ℝ] Eu) → ℝ := fun D => F (X + symPart D) with hG
  have hGsa : ∀ D, IsSelfAdjoint (X + symPart D) := fun D => hX.add (isSelfAdjoint_symPart D)
  have hG0 : G 0 = F X := by simp [hG, symPart_zero]
  have hGc : ∀ (D₁ D₂ : Eu →L[ℝ] Eu) (α β : ℝ), 0 ≤ α → 0 ≤ β → α + β = 1 →
      α * G D₁ + β * G D₂ ≤ G (α • D₁ + β • D₂) := by
    intro D₁ D₂ α β hα hβ hαβ
    have h := hconc.2 (hGsa D₁) (hGsa D₂) hα hβ hαβ
    have heq : α • (X + symPart D₁) + β • (X + symPart D₂) = X + symPart (α • D₁ + β • D₂) := by
      rw [symPart_add, symPart_smul, symPart_smul]
      have hX' : X = (α + β) • X := by rw [hαβ, one_smul]
      conv_rhs => rw [hX']
      rw [add_smul, smul_add, smul_add]
      abel
    simpa only [smul_eq_mul, heq] using h
  -- difference quotients
  set q : (Eu →L[ℝ] Eu) → ℝ → ℝ := fun D t => (F X - G (t • D)) / t with hq
  have hq_lb : ∀ D, ∀ t, 0 < t → -(Lam * ‖symPart D‖) ≤ q D t := by
    intro D t ht
    have h := le_add_norm_of_ellipticity hlam hLam hell hX (isSelfAdjoint_symPart (t • D))
    rw [symPart_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h
    simp only [hq, hG, symPart_smul]
    rw [le_div_iff₀ ht]
    nlinarith
  have hq_mono : ∀ D, ∀ s t, 0 < s → s ≤ t → q D s ≤ q D t := by
    intro D s t hs hst
    have ht : 0 < t := hs.trans_le hst
    have h := hGc (t • D) 0 (s / t) (1 - s / t) (div_nonneg hs.le ht.le)
      (by rw [sub_nonneg, div_le_one ht]; exact hst) (by ring)
    rw [smul_zero, add_zero, smul_smul, div_mul_cancel₀ s ht.ne', hG0] at h
    have e1 : t * (s / t * G (t • D) + (1 - s / t) * F X) = s * G (t • D) + (t - s) * F X := by
      field_simp
    have h2 := mul_le_mul_of_nonneg_left h ht.le
    simp only [hq]
    rw [div_le_div_iff₀ hs ht]
    nlinarith
  set N : (Eu →L[ℝ] Eu) → ℝ := fun D => ⨅ t : {t : ℝ // 0 < t}, q D t with hN
  have : Nonempty {t : ℝ // 0 < t} := ⟨⟨1, one_pos⟩⟩
  have hbdd : ∀ D, BddBelow (Set.range fun t : {t : ℝ // 0 < t} => q D t) := fun D =>
    ⟨-(Lam * ‖symPart D‖), by rintro _ ⟨t, rfl⟩; exact hq_lb D t t.2⟩
  have hN_le : ∀ D, ∀ t, 0 < t → N D ≤ q D t := fun D t ht => ciInf_le (hbdd D) ⟨t, ht⟩
  have hle_N : ∀ D c, (∀ t, 0 < t → c ≤ q D t) → c ≤ N D := fun D c h =>
    le_ciInf fun t => h t t.2
  have hN0 : N 0 = 0 := by
    have : ∀ t : {t : ℝ // 0 < t}, q 0 t = 0 := fun t => by simp [hq, hG0]
    simp only [hN, this, ciInf_const]
  have hN_hom : ∀ c : ℝ, 0 < c → ∀ D, N (c • D) = c * N D := by
    intro c hc D
    have hqc : ∀ t, 0 < t → q (c • D) t = c * q D (t * c) := by
      intro t ht
      simp only [hq, smul_smul]
      field_simp
    apply le_antisymm
    · have h1 : N (c • D) / c ≤ N D := by
        refine hle_N D _ fun s hs => ?_
        have := hN_le (c • D) (s / c) (div_pos hs hc)
        rw [hqc _ (div_pos hs hc), div_mul_cancel₀ s hc.ne'] at this
        rw [div_le_iff₀ hc]; linarith
      rw [div_le_iff₀ hc] at h1; linarith
    · refine hle_N (c • D) _ fun t ht => ?_
      rw [hqc t ht]
      exact mul_le_mul_of_nonneg_left (hN_le D (t * c) (mul_pos ht hc)) hc.le
  have hN_add : ∀ D₁ D₂, N (D₁ + D₂) ≤ N D₁ + N D₂ := by
    intro D₁ D₂
    have key : ∀ t₁ t₂, 0 < t₁ → 0 < t₂ → N (D₁ + D₂) ≤ q D₁ t₁ + q D₂ t₂ := by
      intro t₁ t₂ h₁ h₂
      set t := min t₁ t₂ with ht
      have htp : 0 < t := lt_min h₁ h₂
      have hmid := hGc (t • D₁) (t • D₂) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
        (by norm_num)
      have heq : (1 / 2 : ℝ) • t • D₁ + (1 / 2 : ℝ) • t • D₂ = (t / 2) • (D₁ + D₂) := by
        rw [smul_add, smul_smul, smul_smul]; ring_nf
      rw [heq] at hmid
      have h3 : q (D₁ + D₂) (t / 2) ≤ q D₁ t + q D₂ t := by
        simp only [hq]
        rw [← add_div, div_le_div_iff₀ (by positivity) htp]
        nlinarith
      calc N (D₁ + D₂) ≤ q (D₁ + D₂) (t / 2) := hN_le (D₁ + D₂) (t / 2) (by positivity)
        _ ≤ q D₁ t + q D₂ t := h3
        _ ≤ q D₁ t₁ + q D₂ t₂ :=
          add_le_add (hq_mono D₁ t t₁ htp (min_le_left _ _))
            (hq_mono D₂ t t₂ htp (min_le_right _ _))
    have h1 : ∀ t₂, 0 < t₂ → N (D₁ + D₂) - q D₂ t₂ ≤ N D₁ := fun t₂ h₂ =>
      hle_N D₁ _ fun t₁ h₁ => by linarith [key t₁ t₂ h₁ h₂]
    have h2 : N (D₁ + D₂) - N D₁ ≤ N D₂ :=
      hle_N D₂ _ fun t₂ h₂ => by linarith [h1 t₂ h₂]
    linarith
  -- Hahn–Banach
  let f₀ : (Eu →L[ℝ] Eu) →ₗ.[ℝ] ℝ := ⟨⊥, 0⟩
  have hf₀ : ∀ x : f₀.domain, f₀ x ≤ N x := by
    intro x
    have hx : (x : Eu →L[ℝ] Eu) = 0 := (Submodule.mem_bot ℝ).1 x.2
    rw [hx, hN0]
    exact le_rfl
  obtain ⟨g, -, hg⟩ := exists_extension_of_le_sublinear f₀ N hN_hom hN_add hf₀
  have hGg : ∀ D, G D ≤ F X - g D := by
    intro D
    have h := (hg D).trans (hN_le D 1 one_pos)
    simp only [hq, one_smul, div_one] at h
    linarith
  obtain ⟨a, ha⟩ := exists_traceComp_eq (-g)
  have hsup : ∀ Y, IsSelfAdjoint Y → F Y ≤ F X + traceComp a (Y - X) := by
    intro Y hY
    have h := hGg (Y - X)
    have e : X + (Y - X) = Y := by abel
    simp only [hG] at h
    rw [symPart_of_isSelfAdjoint (hY.sub hX), e] at h
    rw [ha]
    simp only [LinearMap.neg_apply]
    linarith
  refine ⟨a, fun ξ => ⟨?_, ?_⟩, hsup⟩
  · have hP := isPositive_rankOne ξ
    have h1 := (hell X _ hX hP).1
    have h2 := hsup (X + rankOneSymm ξ) (hX.add hP.isSelfAdjoint)
    rw [add_sub_cancel_left, traceComp_rankOne] at h2
    have h3 := mul_le_mul_of_nonneg_left (sq_norm_le_norm_rankOne ξ) hlam
    linarith
  · have hP := isPositive_rankOne ξ
    have h1 := (hell (X - rankOneSymm ξ) _ (hX.sub hP.isSelfAdjoint) hP).2
    rw [sub_add_cancel] at h1
    have h2 := hsup (X - rankOneSymm ξ) (hX.sub hP.isSelfAdjoint)
    rw [sub_sub_cancel_left, traceComp_neg_right, traceComp_rankOne] at h2
    have h3 := mul_le_mul_of_nonneg_left (norm_rankOne_le ξ) hLam
    linarith

end Supergradient

end MongeAmpere

end
