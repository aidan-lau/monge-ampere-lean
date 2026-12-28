/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.InteriorC11
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Algebra.Star.BigOperators

/-!
# Evans–Krylov: finitely many directions

Following [GT, Lemma 17.13], there are finitely
many vectors `e₁, …, e_N` and `0 < lam' ≤ Lam'`, depending only on `n`, `lam`, `Lam`, such that
for every coefficient `a` with `lam ≤ a ≤ Lam` (as quadratic forms, `EllipticCoeff`) there are
`βₖ ∈ [lam', Lam']` with `tr (a H) = Σₖ βₖ ⟪H eₖ, eₖ⟫` for every self-adjoint `H`; moreover
`‖H‖ ≤ C Σₖ |⟪H eₖ, eₖ⟫|` for self-adjoint `H`.

Proof: the directions are a `δ`-net `T` of the unit sphere (each repeated `n` times) together with
`bᵢ ± bⱼ` (standard basis). For self-adjoint `a`, `B = a - ε Σₖ eₖ ⊗ eₖ - (lam/4) 1` has
eigenvalues `μᵢ ∈ [0, Lam]`; rounding the eigenvectors to the net gives
`B = Σᵢ μᵢ tᵢ ⊗ tᵢ + E` with `‖E‖ ≤ 2 δ n Lam`, and `(lam/4) 1 + E` is written exactly with
the directions `bᵢ ± bⱼ` and nonnegative coefficients (`quad_identity_pm`). Everything is checked on
quadratic forms (`LinearMap.IsSymmetric.inner_map_self_eq_zero`).

## Main results

* `traceComp_comm`, `traceComp_symPart`, `traceComp_sum_left`, `traceComp_rankOne_left`,
  `inner_rankOne_self`, `inner_symPart_self`.
* `exists_sphere_net`, `quad_identity_pm`.
* `exists_directions_selfAdjoint`: the decomposition for self-adjoint `a`.
* `exists_directions`: finitely many directions.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin n)

/-! ### Trace and quadratic-form identities -/

theorem traceComp_comm (a H : Eu →L[ℝ] Eu) : traceComp a H = traceComp H a := by
  simp only [traceComp]
  exact LinearMap.trace_comp_comm' _ _

theorem traceComp_zero_left (H : Eu →L[ℝ] Eu) : traceComp 0 H = 0 := by
  simp [traceComp]

theorem traceComp_sum_left {ι : Type*} (s : Finset ι) (f : ι → Eu →L[ℝ] Eu) (H : Eu →L[ℝ] Eu) :
    traceComp (∑ i ∈ s, f i) H = ∑ i ∈ s, traceComp (f i) H := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [traceComp_zero_left]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, traceComp_add_left, ih]

theorem traceComp_rankOne_left (ξ : Eu) (H : Eu →L[ℝ] Eu) :
    traceComp (rankOneSymm ξ) H = ⟪H ξ, ξ⟫ := by
  rw [traceComp_comm, traceComp_rankOne]

theorem inner_rankOne_self (ξ y : Eu) : ⟪rankOneSymm ξ y, y⟫ = ⟪ξ, y⟫ ^ 2 := by
  rw [rankOneSymm_apply, real_inner_smul_left]; ring

theorem inner_symPart_self (a : Eu →L[ℝ] Eu) (y : Eu) : ⟪symPart a y, y⟫ = ⟪a y, y⟫ := by
  simp only [symPart, smul_apply, add_apply,
    real_inner_smul_left, inner_add_left, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left]
  rw [real_inner_comm y (a y)]
  ring

theorem traceComp_star_left (a : Eu →L[ℝ] Eu) {H : Eu →L[ℝ] Eu} (hH : IsSelfAdjoint H) :
    traceComp (star a) H = traceComp a H := by
  have hHs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hH
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [traceComp_comm a H, traceComp_eq_sum_inner (star a) H b, traceComp_eq_sum_inner H a b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have := hHs (a (b i)) (b i)
  simp only [ContinuousLinearMap.coe_coe] at this
  rw [← this, real_inner_comm]

theorem traceComp_symPart (a : Eu →L[ℝ] Eu) {H : Eu →L[ℝ] Eu} (hH : IsSelfAdjoint H) :
    traceComp (symPart a) H = traceComp a H := by
  rw [symPart, traceComp_smul_left, traceComp_add_left, traceComp_star_left a hH]
  ring

/-! ### A net of the unit sphere -/

theorem exists_sphere_net {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Finset Eu, (∀ t ∈ T, ‖t‖ = 1) ∧ ∀ u : Eu, ‖u‖ = 1 → ∃ t ∈ T, ‖u - t‖ < δ := by
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_sphere (0 : Eu) 1) hδ
  refine ⟨htf.toFinset, fun x hx => ?_, fun u hu => ?_⟩
  · have := hts (htf.mem_toFinset.1 hx)
    simpa using this
  · have hu' : u ∈ sphere (0 : Eu) 1 := by simpa using hu
    obtain ⟨x, hx, hux⟩ := mem_iUnion₂.1 (hcov hu')
    exact ⟨x, htf.mem_toFinset.2 hx, by rwa [mem_ball, dist_eq_norm] at hux⟩

/-! ### The `bᵢ ± bⱼ` identity -/

/-- `τ |y|² + ⟪E y, y⟫ = Σᵢⱼ ((τ/4n + Eᵢⱼ/4) ⟪bᵢ + bⱼ, y⟫² + (τ/4n - Eᵢⱼ/4) ⟪bᵢ - bⱼ, y⟫²)`
with `Eᵢⱼ = ⟪E bⱼ, bᵢ⟫`. -/
theorem quad_identity_pm [NeZero n] (b : OrthonormalBasis (Fin n) ℝ Eu) (E : Eu →L[ℝ] Eu)
    (τ : ℝ) (y : Eu) :
    τ * ‖y‖ ^ 2 + ⟪E y, y⟫ = ∑ i, ∑ j,
      ((τ / (4 * n) + ⟪E (b j), b i⟫ / 4) * ⟪b i + b j, y⟫ ^ 2 +
        (τ / (4 * n) - ⟪E (b j), b i⟫ / 4) * ⟪b i - b j, y⟫ ^ 2) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set c : Fin n → ℝ := fun i => ⟪b i, y⟫ with hc
  have hy2 : ‖y‖ ^ 2 = ∑ i, c i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner y y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc, real_inner_comm (b i) y]; ring
  have hE : ⟪E y, y⟫ = ∑ i, ∑ j, ⟪E (b j), b i⟫ * c i * c j := by
    have hEy : E y = ∑ j, ⟪b j, y⟫ • E (b j) := by
      conv_lhs => rw [← b.sum_repr' y]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul E _ _
    rw [← b.sum_inner_mul_inner (E y) y]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hEy, sum_inner, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left]
    simp only [hc]; ring
  have hterm : ∀ i j, (τ / (4 * n) + ⟪E (b j), b i⟫ / 4) * ⟪b i + b j, y⟫ ^ 2 +
      (τ / (4 * n) - ⟪E (b j), b i⟫ / 4) * ⟪b i - b j, y⟫ ^ 2 =
      τ / (2 * n) * c i ^ 2 + τ / (2 * n) * c j ^ 2 + ⟪E (b j), b i⟫ * c i * c j := by
    intro i j
    rw [inner_add_left, inner_sub_left]
    simp only [hc]
    field_simp
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [hy2, hE]
  have h1 : ∑ i : Fin n, ∑ _j : Fin n, τ / (2 * n) * c i ^ 2 = τ / 2 * ∑ i, c i ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have h2 : ∑ _i : Fin n, ∑ j : Fin n, τ / (2 * n) * c j ^ 2 = τ / 2 * ∑ i, c i ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    field_simp
  rw [h1, h2]
  ring

/-! ### Decomposition of self-adjoint coefficients -/

/-- Eigen-expansion of a quadratic form. -/
theorem exists_eigen_quad {B : Eu →L[ℝ] Eu} (hB : IsSelfAdjoint B) :
    ∃ (u : Fin n → Eu) (μ : Fin n → ℝ), (∀ i, ‖u i‖ = 1) ∧
      (∀ i, ⟪B (u i), u i⟫ = μ i) ∧ ∀ y, ⟪B y, y⟫ = ∑ i, μ i * ⟪u i, y⟫ ^ 2 := by
  have hT : (B : Eu →ₗ[ℝ] Eu).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hB
  have hn : Module.finrank ℝ Eu = n := finrank_euclideanSpace_fin
  set b := hT.eigenvectorBasis hn with hb
  set μ := hT.eigenvalues hn with hμ
  have hBb : ∀ i, B (b i) = μ i • b i := fun i => by
    have := hT.apply_eigenvectorBasis hn i
    convert this using 2
  refine ⟨fun i => b i, μ, fun i => b.orthonormal.1 i, fun i => ?_, fun y => ?_⟩
  · rw [hBb i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; ring
  · rw [← b.sum_inner_mul_inner (B y) y]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ⟪B y, b i⟫ = μ i * ⟪b i, y⟫ := by
      have := hT y (b i)
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [this, hBb i, real_inner_smul_right, real_inner_comm]
    rw [h1]; ring

theorem abs_inner_apply_le_norm (A : Eu →L[ℝ] Eu) {x y : Eu} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |⟪A x, y⟫| ≤ ‖A‖ := by
  calc |⟪A x, y⟫| ≤ ‖A x‖ * ‖y‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖A‖ * ‖x‖ * ‖y‖ := by gcongr; exact A.le_opNorm x
    _ = ‖A‖ := by rw [hx, hy]; ring

theorem isSA_add {A B : Eu →L[ℝ] Eu} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (A + B) :=
  IsSelfAdjoint.add (R := Eu →L[ℝ] Eu) hA hB

theorem isSA_sub {A B : Eu →L[ℝ] Eu} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (A - B) :=
  IsSelfAdjoint.sub (R := Eu →L[ℝ] Eu) hA hB

theorem isSA_smul (c : ℝ) {A : Eu →L[ℝ] Eu} (hA : IsSelfAdjoint A) :
    IsSelfAdjoint (c • A) :=
  IsSelfAdjoint.smul (A := Eu →L[ℝ] Eu) (IsSelfAdjoint.all c) hA

theorem isSA_one : IsSelfAdjoint (1 : Eu →L[ℝ] Eu) :=
  IsSelfAdjoint.one (R := Eu →L[ℝ] Eu)

theorem isSelfAdjoint_sum' {ι : Type*} (s : Finset ι) {f : ι → Eu →L[ℝ] Eu}
    (h : ∀ i ∈ s, IsSelfAdjoint (f i)) : IsSelfAdjoint (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact IsSelfAdjoint.zero (Eu →L[ℝ] Eu)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isSA_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **Finitely many directions for self-adjoint coefficients** (indexed by a finite type). -/
theorem exists_directions_selfAdjoint [NeZero n] {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : lam ≤ Lam) :
    ∃ (ι : Type) (_ : Fintype ι) (e : ι → Eu) (lam' Lam' : ℝ), 0 < lam' ∧
      ∀ a : Eu →L[ℝ] Eu, IsSelfAdjoint a → EllipticCoeff lam Lam a →
        ∃ β : ι → ℝ, (∀ k, lam' ≤ β k ∧ β k ≤ Lam') ∧ a = ∑ k, β k • rankOneSymm (e k) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hLam0 : 0 < Lam := hlam.trans_le hLam
  set b := EuclideanSpace.basisFun (Fin n) ℝ with hb
  set τ : ℝ := lam / 4 with hτ
  have hτ0 : 0 < τ := div_pos hlam (by norm_num)
  set δ : ℝ := lam / (8 * (n : ℝ) ^ 2 * Lam) with hδ
  have hδ0 : 0 < δ := div_pos hlam (mul_pos (by positivity) hLam0)
  obtain ⟨T, hT1, hTnet⟩ := exists_sphere_net (n := n) hδ0
  let ι : Type := (Fin n × T) ⊕ (Fin n × Fin n × Bool)
  let e : ι → Eu := fun k => match k with
    | Sum.inl p => (p.2 : Eu)
    | Sum.inr q => bif q.2.2 then b q.1 + b q.2.1 else b q.1 - b q.2.1
  set NP : ℝ := ∑ k, ‖e k‖ ^ 2 with hNP
  have hNP0 : 0 ≤ NP := Finset.sum_nonneg fun k _ => sq_nonneg _
  set ε : ℝ := lam / (4 * (NP + 1)) with hε
  have hε0 : 0 < ε := div_pos hlam (by linarith)
  have hεNP : ε * NP ≤ lam / 4 := by
    rw [hε, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  refine ⟨ι, inferInstance, e, ε, ε + Lam + τ, hε0, fun a ha hell => ?_⟩
  -- the operator `B`
  set P : Eu →L[ℝ] Eu := ∑ k, rankOneSymm (e k) with hP
  have hPq : ∀ y, ⟪P y, y⟫ = ∑ k, ⟪e k, y⟫ ^ 2 := fun y => by
    rw [hP, sum_apply, sum_inner]
    exact Finset.sum_congr rfl fun k _ => inner_rankOne_self _ _
  have hPq0 : ∀ y, 0 ≤ ⟪P y, y⟫ := fun y => by
    rw [hPq]; exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hPqle : ∀ y, ⟪P y, y⟫ ≤ NP * ‖y‖ ^ 2 := fun y => by
    rw [hPq, hNP, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hsaR : ∀ ξ : Eu, IsSelfAdjoint (rankOneSymm ξ) := fun ξ =>
      (isPositive_rankOne ξ).isSelfAdjoint
  have hsaP : IsSelfAdjoint P := isSelfAdjoint_sum' _ fun k _ => hsaR _
  set B : Eu →L[ℝ] Eu := a - ε • P - τ • (1 : Eu →L[ℝ] Eu) with hB
  have hsaB : IsSelfAdjoint B :=
    isSA_sub (isSA_sub ha (isSA_smul ε hsaP)) (isSA_smul τ isSA_one)
  have hBq : ∀ y, ⟪B y, y⟫ = ⟪a y, y⟫ - ε * ⟪P y, y⟫ - τ * ‖y‖ ^ 2 := fun y => by
    simp [hB, inner_sub_left, real_inner_smul_left]
  obtain ⟨u, μ, hu1, hμ, hBe⟩ := exists_eigen_quad hsaB
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => by
    rw [← hμ i, hBq, hu1 i]
    have h1 := (hell (u i)).1
    have h2 := hPqle (u i)
    rw [hu1 i] at h1 h2
    nlinarith
  have hμL : ∀ i, μ i ≤ Lam := fun i => by
    rw [← hμ i, hBq, hu1 i]
    have h1 := (hell (u i)).2
    rw [hu1 i] at h1
    nlinarith [hPq0 (u i)]
  -- rounding the eigenvectors to the net
  choose t ht htδ using fun i => hTnet (u i) (hu1 i)
  set R : Eu →L[ℝ] Eu := ∑ i, μ i • rankOneSymm (t i) with hR
  have hRq : ∀ y, ⟪R y, y⟫ = ∑ i, μ i * ⟪t i, y⟫ ^ 2 := fun y => by
    rw [hR, sum_apply, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_apply, real_inner_smul_left, inner_rankOne_self]
  set Er : Eu →L[ℝ] Eu := B - R with hEr
  have hsaEr : IsSelfAdjoint Er :=
    isSA_sub hsaB (isSelfAdjoint_sum' _ fun i _ => isSA_smul _ (hsaR _))
  have hErq : ∀ y, |⟪Er y, y⟫| ≤ 2 * δ * n * Lam * ‖y‖ ^ 2 := fun y => by
    have h1 : ⟪Er y, y⟫ = ∑ i, μ i * (⟪u i, y⟫ ^ 2 - ⟪t i, y⟫ ^ 2) := by
      rw [hEr, sub_apply, inner_sub_left, hBe, hRq,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    calc |∑ i, μ i * (⟪u i, y⟫ ^ 2 - ⟪t i, y⟫ ^ 2)|
        ≤ ∑ i, |μ i * (⟪u i, y⟫ ^ 2 - ⟪t i, y⟫ ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, Lam * (2 * δ * ‖y‖ ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (hμ0 i)]
          have hfac : ⟪u i, y⟫ ^ 2 - ⟪t i, y⟫ ^ 2 = ⟪u i - t i, y⟫ * ⟪u i + t i, y⟫ := by
            rw [inner_sub_left, inner_add_left]; ring
          have h2 : |⟪u i - t i, y⟫| ≤ δ * ‖y‖ :=
            (abs_real_inner_le_norm _ _).trans (by gcongr; exact (htδ i).le)
          have h3 : |⟪u i + t i, y⟫| ≤ 2 * ‖y‖ := by
            refine (abs_real_inner_le_norm _ _).trans ?_
            gcongr
            calc ‖u i + t i‖ ≤ ‖u i‖ + ‖t i‖ := norm_add_le _ _
              _ = 2 := by rw [hu1 i, hT1 _ (ht i)]; norm_num
          rw [hfac, abs_mul]
          have h4 : |⟪u i - t i, y⟫| * |⟪u i + t i, y⟫| ≤ δ * ‖y‖ * (2 * ‖y‖) :=
            mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
          calc μ i * (|⟪u i - t i, y⟫| * |⟪u i + t i, y⟫|) ≤ μ i * (δ * ‖y‖ * (2 * ‖y‖)) :=
                mul_le_mul_of_nonneg_left h4 (hμ0 i)
            _ ≤ Lam * (δ * ‖y‖ * (2 * ‖y‖)) := by
                gcongr; exact hμL i
            _ = Lam * (2 * δ * ‖y‖ ^ 2) := by ring
      _ = 2 * δ * n * Lam * ‖y‖ ^ 2 := by simp; ring
  have hErn : ‖Er‖ ≤ 2 * δ * n * Lam := norm_le_of_abs_inner_le hsaEr
    (mul_pos (mul_pos (mul_pos two_pos hδ0) hn) hLam0).le hErq
  have hErτ : 2 * δ * n * Lam = τ / n := by
    rw [hδ, hτ]; field_simp; ring
  set Eij : Fin n → Fin n → ℝ := fun i j => ⟪Er (b j), b i⟫ with hEij
  have hEijb : ∀ i j, |Eij i j| ≤ τ / n := fun i j =>
    (abs_inner_apply_le_norm Er (b.orthonormal.1 j) (b.orthonormal.1 i)).trans
      (hErn.trans_eq hErτ)
  -- the coefficients
  let β₀ : ι → ℝ := fun k => match k with
    | Sum.inl p => if (p.2 : Eu) = t p.1 then μ p.1 else 0
    | Sum.inr q => τ / (4 * n) + (bif q.2.2 then Eij q.1 q.2.1 / 4 else -(Eij q.1 q.2.1 / 4))
  have hτn : τ / (4 * n) + τ / (4 * n) ≤ τ := by
    rw [← add_div, div_le_iff₀ (by positivity)]; nlinarith [hτ]
  have hβ₀ : ∀ k, 0 ≤ β₀ k ∧ β₀ k ≤ Lam + τ := by
    intro k
    rcases k with ⟨i, s⟩ | ⟨i, j, s⟩
    · simp only [β₀]
      split_ifs
      · exact ⟨hμ0 i, by linarith [hμL i]⟩
      · exact ⟨le_rfl, by linarith⟩
    · have h1 := abs_le.1 (hEijb i j)
      have h4 : τ / n / 4 = τ / (4 * n) := by field_simp
      cases s <;> simp only [β₀, Bool.cond_true, Bool.cond_false] <;> constructor <;> linarith
  refine ⟨fun k => ε + β₀ k, fun k => ⟨by linarith [(hβ₀ k).1], by linarith [(hβ₀ k).2]⟩, ?_⟩
  -- the identity, checked on quadratic forms
  set D : Eu →L[ℝ] Eu := a - ∑ k, (ε + β₀ k) • rankOneSymm (e k) with hD
  have hsaD : IsSelfAdjoint D :=
    isSA_sub ha (isSelfAdjoint_sum' _ fun k _ => isSA_smul _ (hsaR _))
  have hq : ∀ y, ⟪D y, y⟫ = 0 := by
    intro y
    have hsum : ⟪(∑ k, (ε + β₀ k) • rankOneSymm (e k)) y, y⟫ =
        ε * ⟪P y, y⟫ + ∑ k, β₀ k * ⟪e k, y⟫ ^ 2 := by
      rw [sum_apply, sum_inner, hPq, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_apply, real_inner_smul_left, inner_rankOne_self]; ring
    have hsplit : ∑ k, β₀ k * ⟪e k, y⟫ ^ 2 = ⟪R y, y⟫ + (τ * ‖y‖ ^ 2 + ⟪Er y, y⟫) := by
      rw [Fintype.sum_sum_type, hRq, quad_identity_pm b Er τ y, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [β₀, e, ite_mul, zero_mul]
        rw [Finset.sum_coe_sort T (fun s => if s = t i then μ i * ⟪s, y⟫ ^ 2 else 0)]
        rw [Finset.sum_ite_eq' T (t i) (fun s => μ i * ⟪s, y⟫ ^ 2)]
        simp [ht i]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_bool]
        simp only [β₀, e, Bool.cond_true, Bool.cond_false, hEij]
        ring
    rw [hD, sub_apply, inner_sub_left, hsum, hsplit, hEr,
      sub_apply, inner_sub_left, hBq]
    ring
  have hD0 : D = 0 := by
    have := ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hsaD).inner_map_self_eq_zero).1
      (fun y => by simpa using hq y)
    exact ContinuousLinearMap.coe_injective (by simpa using this)
  exact sub_eq_zero.1 hD0

/-- **Finitely many directions** ([GT, Lemma 17.13]): fixed vectors `e₁, …, e_N`
such that every elliptic coefficient acts on self-adjoint operators as
`tr (a H) = Σₖ βₖ ⟪H eₖ, eₖ⟫` with `βₖ ∈ [lam', Lam']`, and `‖H‖ ≤ Cd Σₖ |⟪H eₖ, eₖ⟫|`. -/
theorem exists_directions [NeZero n] {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ (N : ℕ) (e : Fin N → Eu) (lam' Lam' Cd : ℝ), 0 < lam' ∧ 0 ≤ Cd ∧
      (∀ a : Eu →L[ℝ] Eu, EllipticCoeff lam Lam a → ∃ β : Fin N → ℝ,
        (∀ k, lam' ≤ β k ∧ β k ≤ Lam') ∧
        ∀ H : Eu →L[ℝ] Eu, IsSelfAdjoint H → traceComp a H = ∑ k, β k * ⟪H (e k), e k⟫) ∧
      ∀ H : Eu →L[ℝ] Eu, IsSelfAdjoint H → ‖H‖ ≤ Cd * ∑ k, |⟪H (e k), e k⟫| := by
  obtain ⟨ι, hι, e, lam', Lam', hlam', hdec⟩ :=
    exists_directions_selfAdjoint (n := n) hlam (show lam ≤ Lam + lam by linarith)
  have key : ∀ a : Eu →L[ℝ] Eu, EllipticCoeff lam (Lam + lam) a → ∃ β : ι → ℝ,
      (∀ k, lam' ≤ β k ∧ β k ≤ Lam') ∧
      ∀ H : Eu →L[ℝ] Eu, IsSelfAdjoint H → traceComp a H = ∑ k, β k * ⟪H (e k), e k⟫ := by
    intro a ha
    have hell : EllipticCoeff lam (Lam + lam) (symPart a) := fun ξ => by
      rw [inner_symPart_self]; exact ha ξ
    obtain ⟨β, hβ, hsum⟩ := hdec _ (isSelfAdjoint_symPart a) hell
    refine ⟨β, hβ, fun H hH => ?_⟩
    rw [← traceComp_symPart a hH, hsum, traceComp_sum_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [traceComp_smul_left, traceComp_rankOne_left]
  set σ : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm with hσ
  refine ⟨Fintype.card ι, fun k => e (σ k), lam', Lam', |Lam'| / lam, hlam', by positivity,
    fun a ha => ?_, fun H hH => ?_⟩
  · have ha' : EllipticCoeff lam (Lam + lam) a := fun ξ =>
      ⟨(ha ξ).1, (ha ξ).2.trans (by nlinarith [sq_nonneg ‖ξ‖])⟩
    obtain ⟨β, hβ, hsum⟩ := key a ha'
    refine ⟨fun k => β (σ k), fun k => hβ (σ k), fun H hH => ?_⟩
    rw [hsum H hH]
    exact (Equiv.sum_comp σ (fun i => β i * ⟪H (e i), e i⟫)).symm
  · set S : ℝ := ∑ k, |⟪H (e (σ k)), e (σ k)⟫| with hS
    have hS' : S = ∑ i, |⟪H (e i), e i⟫| := Equiv.sum_comp σ (fun i => |⟪H (e i), e i⟫|)
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => abs_nonneg _
    refine norm_le_of_abs_inner_le hH (by positivity)
      (abs_inner_le_mul_norm_sq_of_unit fun ξ hξ => ?_)
    set A₀ : Eu →L[ℝ] Eu := lam • (1 : Eu →L[ℝ] Eu) with hA₀
    set A₁ : Eu →L[ℝ] Eu := A₀ + lam • rankOneSymm ξ with hA₁
    have hA₀q : ∀ y, ⟪A₀ y, y⟫ = lam * ‖y‖ ^ 2 := fun y => by
      simp [hA₀, real_inner_smul_left]
    have hA₁q : ∀ y, ⟪A₁ y, y⟫ = lam * ‖y‖ ^ 2 + lam * ⟪ξ, y⟫ ^ 2 := fun y => by
      rw [hA₁, add_apply, inner_add_left, hA₀q, smul_apply, real_inner_smul_left,
        inner_rankOne_self]
    have hξy : ∀ y, ⟪ξ, y⟫ ^ 2 ≤ ‖y‖ ^ 2 := fun y => by
      rw [← sq_abs]
      have := abs_real_inner_le_norm ξ y
      rw [hξ, one_mul] at this
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    have hE₀ : EllipticCoeff lam (Lam + lam) A₀ := fun y => by
      rw [hA₀q]; constructor <;> nlinarith [sq_nonneg ‖y‖]
    have hE₁ : EllipticCoeff lam (Lam + lam) A₁ := fun y => by
      rw [hA₁q]; constructor <;> nlinarith [sq_nonneg ‖y‖, hξy y, sq_nonneg ⟪ξ, y⟫]
    obtain ⟨β₀, hβ₀, hs₀⟩ := key A₀ hE₀
    obtain ⟨β₁, hβ₁, hs₁⟩ := key A₁ hE₁
    have hdiff : lam * ⟪H ξ, ξ⟫ = ∑ i, (β₁ i - β₀ i) * ⟪H (e i), e i⟫ := by
      have h1 : traceComp A₁ H - traceComp A₀ H = lam * ⟪H ξ, ξ⟫ := by
        rw [hA₁, traceComp_add_left, traceComp_smul_left (rankOneSymm ξ), traceComp_rankOne_left]
        ring
      rw [← h1, hs₁ H hH, hs₀ H hH, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hbd : |lam * ⟪H ξ, ξ⟫| ≤ |Lam'| * S := by
      rw [hdiff, hS', Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have := hβ₀ i; have := hβ₁ i
      rw [abs_le]; constructor <;> linarith [le_abs_self Lam', neg_abs_le Lam']
    rw [abs_mul, abs_of_pos hlam] at hbd
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
    linarith [mul_comm lam |⟪H ξ, ξ⟫|]

end MongeAmpere

end
