/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Convex.JohnEllipsoid.MaximalEllipsoid
public import MongeAmpere.Convex.JohnEllipsoid.SupportFunctionInequality
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The perturbation step of John's theorem

Part of the proof of John's theorem. Let `(c, S)` maximize `det` on `johnFeasible C`
(`C` closed convex) with `det S > 0`. If `c + S x ∈ C` with `t = |x| > d`, the competitor
`(c + S(γe), S M)`, `e = x/t`, `M = b I + (a - b) e ⊗ e` (`a = 1 + γ`, `b = √(1-δ)`,
`γ = δ(t-1)/2`) is feasible and has larger determinant: feasibility is checked by separation,
using that the support function of `γe + M(B̄₁)` is below that of `conv(B̄₁ ∪ {x})`
(`john_support_le`); the determinant is `det S · a b^{d-1}` (matrix determinant lemma) and
`a b^{d-1} > 1` (`john_exists_delta`). Hence `|x| ≤ d` (`norm_le_of_isMaxOn_det`).
-/

@[expose] public section

open Set Metric
open scoped RealInnerProductSpace

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "toE" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

/-- The competitor matrix `b I + k e ⊗ e`. -/
noncomputable def johnCompetitor (b k : ℝ) (e : E) : Mat :=
  b • 1 + k • Matrix.vecMulVec (WithLp.ofLp e) (WithLp.ofLp e)

/-- `(b I + k e ⊗ e) z = b z + k ⟨e, z⟩ e`. -/
theorem toEuclideanCLM_johnCompetitor_apply (b k : ℝ) (e z : E) :
    toE (johnCompetitor b k e) z = b • z + (k * ⟪e, z⟫) • e := by
  ext i
  simp only [johnCompetitor, Matrix.ofLp_toEuclideanCLM, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, dotProduct_comm (WithLp.ofLp z)]
  ring

/-- `det (b I + k e ⊗ e) = (b + k) b^{d-1}` for `|e| = 1`, `b ≠ 0`, `1 ≤ d`. -/
theorem det_johnCompetitor (hd : 1 ≤ d) {b : ℝ} (hb : b ≠ 0) (k : ℝ) {e : E} (he : ‖e‖ = 1) :
    (johnCompetitor b k e).det = (b + k) * b ^ (d - 1) := by
  have hee : WithLp.ofLp e ⬝ᵥ WithLp.ofLp e = 1 := by
    have h := real_inner_self_eq_norm_sq e
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, he] at h
    simpa using h
  have hM : johnCompetitor b k e = b • (1 + Matrix.replicateCol Unit ((k / b) • WithLp.ofLp e) *
      Matrix.replicateRow Unit (WithLp.ofLp e)) := by
    rw [← Matrix.vecMulVec_eq, Matrix.smul_vecMulVec, smul_add, smul_smul,
      mul_div_cancel₀ _ hb, johnCompetitor]
  rw [hM, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin,
    dotProduct_smul, hee, smul_eq_mul, mul_one]
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp

/-- `⟨v, (b I + k e ⊗ e) z⟩ = ⟨b v + k ⟨e, v⟩ e, z⟩`. -/
theorem inner_toEuclideanCLM_johnCompetitor (b k : ℝ) (e v z : E) :
    ⟪v, toE (johnCompetitor b k e) z⟫ = ⟪b • v + (k * ⟪e, v⟫) • e, z⟫ := by
  rw [toEuclideanCLM_johnCompetitor_apply, inner_add_right, inner_add_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_comm v e,
    real_inner_comm z v]
  ring

/-- `|b v + k σ e|² = b²|v|² + (2bk + k²)σ²`, `σ = ⟨e, v⟩`, `|e| = 1`. -/
theorem norm_sq_smul_add_smul (b k : ℝ) {e : E} (he : ‖e‖ = 1) (v : E) :
    ‖b • v + (k * ⟪e, v⟫) • e‖ ^ 2 = b ^ 2 * ‖v‖ ^ 2 + (2 * b * k + k ^ 2) * ⟪e, v⟫ ^ 2 := by
  rw [@norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs, he, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm e v]
  ring

/-- The preimage `{w | c + S w ∈ C}` of a convex set is convex. -/
theorem convex_affine_preimage_toEuclideanCLM {C : Set E} (hC : Convex ℝ C) (c : E) (S : Mat) :
    Convex ℝ {w : E | c + toE S w ∈ C} := by
  intro w₁ h₁ w₂ h₂ α β hα hβ hαβ
  have h := hC h₁ h₂ hα hβ hαβ
  have e : c + toE S (α • w₁ + β • w₂) = α • (c + toE S w₁) + β • (c + toE S w₂) := by
    rw [map_add, map_smul, map_smul, smul_add, smul_add, add_add_add_comm, ← add_smul, hαβ,
      one_smul]
  simpa only [mem_ofPred_eq, e] using h

/-- **The perturbation step.** Let `0 < d`, `C` closed and convex, and `(c, S)` a maximizer of
`det` on `johnFeasible C` with `det S > 0`. If `c + S x ∈ C`, then `|x| ≤ d`. -/
theorem norm_le_of_isMaxOn_det (hd : 0 < d) {C : Set E} (hCc : Convex ℝ C) (hCcl : IsClosed C)
    {c : E} {S : Mat} (hp : (c, S) ∈ johnFeasible C)
    (hmax : IsMaxOn (fun p : E × Mat => p.2.det) (johnFeasible C) (c, S)) (hS : 0 < S.det)
    {x : E} (hx : c + toE S x ∈ C) : ‖x‖ ≤ d := by
  by_contra hlt
  set t := ‖x‖ with htdef
  have ht : (d : ℝ) < t := not_le.1 hlt
  have hd1 : 1 ≤ d := hd
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have ht1 : 1 < t := by linarith
  have ht0 : t ≠ 0 := by linarith
  obtain ⟨δ, hδ0, hδ12, hgain⟩ := john_exists_delta hd1 ht
  set γ := δ * (t - 1) / 2 with hγ
  set b := √(1 - δ) with hbdef
  have hb2 : b ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith)
  set k := 1 + γ - b with hk
  set e : E := t⁻¹ • x with hedef
  have he : ‖e‖ = 1 := by
    rw [hedef, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg x)), ← htdef,
      inv_mul_cancel₀ ht0]
  have hxe : x = t • e := by rw [hedef, smul_smul, mul_inv_cancel₀ ht0, one_smul]
  set K' : Set E := {w | c + toE S w ∈ C}
  have hK'c : Convex ℝ K' := convex_affine_preimage_toEuclideanCLM hCc c S
  have hK'cl : IsClosed K' := hCcl.preimage (continuous_const.add (toE S).continuous)
  -- feasibility of the competitor
  have hfeas : (c + toE S (γ • e), S * johnCompetitor b k e) ∈ johnFeasible C := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    have hmul : toE (S * johnCompetitor b k e) z = toE S (toE (johnCompetitor b k e) z) := by
      rw [map_mul]; rfl
    change c + toE S (γ • e) + toE (S * johnCompetitor b k e) z ∈ C
    rw [hmul, add_assoc, ← map_add]
    by_contra hw
    obtain ⟨f, u, hfK, hfw⟩ := geometric_hahn_banach_closed_point hK'c hK'cl hw
    set v : E := (InnerProductSpace.toDual ℝ E).symm f
    have hfv : ∀ y, f y = ⟪v, y⟫ := fun y => InnerProductSpace.toDual_symm_apply.symm
    have hball : ∀ y : E, ‖y‖ ≤ 1 → ⟪v, y⟫ < u := fun y hy => by
      rw [← hfv]; exact hfK y (hp y (mem_closedBall_zero_iff.2 hy))
    have hρ : ‖v‖ < u := by
      by_cases hv : v = 0
      · simpa [hv] using hball 0 (by simp)
      · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
        have := hball (‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hvn.ne'])
        rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc,
          inv_mul_cancel₀ hvn.ne', one_mul] at this
    set σ := ⟪e, v⟫ with hσ
    have htσ : t * σ < u := by
      have := hfK x hx
      rwa [hfv, hxe, real_inner_smul_right, real_inner_comm] at this
    have hσρ : |σ| ≤ ‖v‖ := by
      have := abs_real_inner_le_norm e v
      rwa [he, one_mul] at this
    have hnorm : ‖b • v + (k * σ) • e‖ =
        √((1 - δ) * ‖v‖ ^ 2 + ((1 + γ) ^ 2 - (1 - δ)) * σ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_smul_add_smul b k he v, ← hσ, hb2]
      congr 1
      rw [hk, ← hb2]
      ring
    have hle : f (γ • e + toE (johnCompetitor b k e) z) ≤
        γ * σ + ‖b • v + (k * σ) • e‖ := by
      rw [hfv, inner_add_right, inner_toEuclideanCLM_johnCompetitor, real_inner_smul_right,
        ← real_inner_comm v e, ← hσ]
      have h1 := real_inner_le_norm (b • v + (k * σ) • e) z
      have h2 : ‖b • v + (k * σ) • e‖ * ‖z‖ ≤ ‖b • v + (k * σ) • e‖ :=
        mul_le_of_le_one_right (norm_nonneg _) hz1
      linarith
    have hsup := john_support_le ht1 hδ0.le (by linarith) hσρ
    rw [← hγ, hnorm.symm] at hsup
    have := max_lt hρ htσ
    linarith
  -- the competitor has a larger determinant
  have hdet : (S * johnCompetitor b k e).det ≤ S.det := hmax hfeas
  rw [Matrix.det_mul, det_johnCompetitor hd1 hb0.ne' k he] at hdet
  have hab : 1 < (b + k) * b ^ (d - 1) := by
    have hbk : b + k = 1 + γ := by rw [hk]; ring
    rw [hbk]
    have hsq : ((1 + γ) * b ^ (d - 1)) ^ 2 = (1 + γ) ^ 2 * (1 - δ) ^ (d - 1) := by
      rw [mul_pow, ← pow_mul, mul_comm (d - 1) 2, pow_mul, hb2]
    by_contra hc
    have hc' : (1 + γ) * b ^ (d - 1) ≤ 1 := not_lt.1 hc
    have h0 : 0 ≤ (1 + γ) * b ^ (d - 1) := by positivity
    have : ((1 + γ) * b ^ (d - 1)) ^ 2 ≤ 1 := pow_le_one₀ h0 hc'
    rw [hsq] at this
    linarith
  nlinarith

end MongeAmpere

end
