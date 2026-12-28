/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Taylor bounds along a segment

Elementary second- and third-order Taylor bounds for a `C²` (resp. `C³`) function along a segment
contained in an open set, used by Lemma G and Lemma 7: one-sided bounds from bounds on `D²w(z, z)`
and a two-sided bound from a bound on `D³w(z, z, z)`.

## Main results

* `taylor_two_lower`, `taylor_two_upper`: second-order bounds.
* `abs_taylor_three_le`: the third-order bound.
-/

public section

namespace MongeAmpere

open Set Filter Topology

/-- If `f 0 = 0` and `f' ≥ 0` on `[0, 1]`, then `f ≥ 0` on `[0, 1]`. -/
theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t) (h0 : f 0 = 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f' t) : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ f s := by
  have hmono : MonotoneOn f (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 1)
      (fun t ht => (hf t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · exact (hf t (interior_subset ht)).hasDerivWithinAt
    · exact h t (interior_subset ht)
  intro s hs
  rw [← h0]
  exact hmono ⟨le_rfl, zero_le_one⟩ hs hs.1

/-- If `f 0 = 0` and `f' ≤ 0` on `[0, 1]`, then `f ≤ 0` on `[0, 1]`. -/
theorem nonpos_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t) (h0 : f 0 = 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f' t ≤ 0) : ∀ s ∈ Icc (0 : ℝ) 1, f s ≤ 0 := by
  have := nonneg_of_hasDerivAt_nonneg (f := fun t => -f t) (f' := fun t => -f' t)
    (fun t ht => (hf t ht).neg) (by simp [h0]) (fun t ht => by simpa using h t ht)
  intro s hs
  simpa using this s hs

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Line

variable {w : F → ℝ} {U : Set F} {x z : F}

theorem hasDerivAt_line (x z : F) (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • z) z t := by
  simpa using ((hasDerivAt_id t).smul_const z).const_add x

theorem hasDerivAt_comp_line {m : WithTop ℕ∞} (hU : IsOpen U) (hw : ContDiffOn ℝ m w U)
    (hm : 1 ≤ m) {t : ℝ} (ht : x + t • z ∈ U) :
    HasDerivAt (fun t : ℝ => w (x + t • z)) (fderiv ℝ w (x + t • z) z) t := by
  have hd : DifferentiableAt ℝ w (x + t • z) :=
    (hw.contDiffAt (hU.mem_nhds ht)).differentiableAt (by
      rintro rfl; exact absurd hm (by norm_num))
  exact hd.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line x z t)

theorem hasDerivAt_fderiv_comp_line {m : WithTop ℕ∞} (hU : IsOpen U) (hw : ContDiffOn ℝ m w U)
    (hm : 2 ≤ m) {t : ℝ} (ht : x + t • z ∈ U) :
    HasDerivAt (fun t : ℝ => fderiv ℝ w (x + t • z) z)
      (fderiv ℝ (fderiv ℝ w) (x + t • z) z z) t := by
  have hc : ContDiffAt ℝ 1 (fderiv ℝ w) (x + t • z) :=
    (hw.contDiffAt (hU.mem_nhds ht)).fderiv_right (by
      calc ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
        _ ≤ m := hm)
  have hd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) (x + t • z)) (x + t • z) :=
    (hc.differentiableAt (by norm_num)).hasFDerivAt
  have h1 : HasFDerivAt (fun y => fderiv ℝ w y z) ((fderiv ℝ (fderiv ℝ w) (x + t • z)).flip z)
      (x + t • z) := by
    have := hd.clm_apply (hasFDerivAt_const z (x + t • z))
    simpa using this
  exact h1.comp_hasDerivAt t (hasDerivAt_line x z t)

theorem hasDerivAt_fderiv_fderiv_comp_line {m : WithTop ℕ∞} (hU : IsOpen U)
    (hw : ContDiffOn ℝ m w U) (hm : 3 ≤ m) {t : ℝ} (ht : x + t • z ∈ U) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (fderiv ℝ w) (x + t • z) z z)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (x + t • z) z z z) t := by
  have hc : ContDiffAt ℝ 2 (fderiv ℝ w) (x + t • z) :=
    (hw.contDiffAt (hU.mem_nhds ht)).fderiv_right (by
      calc ((2 : WithTop ℕ∞) + 1) = 3 := by norm_num
        _ ≤ m := hm)
  have hc' : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ w)) (x + t • z) :=
    hc.fderiv_right (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ (fderiv ℝ w)) (fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (x + t • z))
      (x + t • z) :=
    (hc'.differentiableAt (by norm_num)).hasFDerivAt
  have h1 := hd.clm_apply (hasFDerivAt_const z (x + t • z))
  have h2 := h1.clm_apply (hasFDerivAt_const z (x + t • z))
  have := h2.comp_hasDerivAt t (hasDerivAt_line x z t)
  convert this using 1 <;> (try funext s) <;> simp

end Line

variable {w : F → ℝ} {U : Set F} {x z : F}

/-- Second-order lower bound: if `w` is `C²` on the open set `U ⊇ [x, x + z]` and
`a ≤ D²w(y)(z, z)` on the segment, then `w x + Dw(x) z + a / 2 ≤ w (x + z)`. -/
theorem taylor_two_lower (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • z ∈ U) {a : ℝ}
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, a ≤ fderiv ℝ (fderiv ℝ w) (x + t • z) z z) :
    w x + fderiv ℝ w x z + a / 2 ≤ w (x + z) := by
  have h1 := nonneg_of_hasDerivAt_nonneg
    (f := fun t => fderiv ℝ w (x + t • z) z - fderiv ℝ w x z - a * t)
    (f' := fun t => fderiv ℝ (fderiv ℝ w) (x + t • z) z z - a)
    (fun t ht => by
      have := ((hasDerivAt_fderiv_comp_line hU hw le_rfl (hseg t ht)).sub_const
        (fderiv ℝ w x z)).sub ((hasDerivAt_id t).const_mul a)
      convert this using 1 <;> (try funext s) <;> simp)
    (by simp) (fun t ht => by linarith [ha t ht])
  have h2 := nonneg_of_hasDerivAt_nonneg
    (f := fun t => w (x + t • z) - w x - t * fderiv ℝ w x z - a * t ^ 2 / 2)
    (f' := fun t => fderiv ℝ w (x + t • z) z - fderiv ℝ w x z - a * t)
    (fun t ht => by
      have := (((hasDerivAt_comp_line hU hw (by norm_num) (hseg t ht)).sub_const (w x)).sub
        ((hasDerivAt_id t).mul_const (fderiv ℝ w x z))).sub
        (((hasDerivAt_pow 2 t).const_mul a).div_const 2)
      convert this using 1 <;> (try funext s) <;> simp; ring)
    (by simp) h1 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_smul, one_mul, one_pow, mul_one] at h2
  linarith

/-- Second-order upper bound: if `w` is `C²` on the open set `U ⊇ [x, x + z]` and
`D²w(y)(z, z) ≤ b` on the segment, then `w (x + z) ≤ w x + Dw(x) z + b / 2`. -/
theorem taylor_two_upper (hU : IsOpen U) (hw : ContDiffOn ℝ 2 w U)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • z ∈ U) {b : ℝ}
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, fderiv ℝ (fderiv ℝ w) (x + t • z) z z ≤ b) :
    w (x + z) ≤ w x + fderiv ℝ w x z + b / 2 := by
  have h := taylor_two_lower (w := fun y => -w y) hU hw.neg hseg (a := -b) (fun t ht => by
    have e : fderiv ℝ (fderiv ℝ fun y => -w y) (x + t • z) =
        -fderiv ℝ (fderiv ℝ w) (x + t • z) := by
      have : fderiv ℝ (fun y => -w y) = fun y => -fderiv ℝ w y := by
        funext y; exact fderiv_neg
      rw [this]; exact fderiv_neg
    rw [e]; simp; linarith [hb t ht])
  have e1 : fderiv ℝ (fun y => -w y) x z = -fderiv ℝ w x z := by simp
  rw [e1] at h
  linarith

/-- Third-order bound: if `w` is `C³` on the open set `U ⊇ [x, x + z]` and
`|D³w(y)(z, z, z)| ≤ C` on the segment, then
`|w (x + z) - w x - Dw(x) z - D²w(x)(z, z) / 2| ≤ C / 6`. -/
theorem abs_sub_taylor_two_le_of_third_deriv (hU : IsOpen U) (hw : ContDiffOn ℝ 3 w U)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • z ∈ U) {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, |fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (x + t • z) z z z| ≤ C) :
    |w (x + z) - w x - fderiv ℝ w x z - fderiv ℝ (fderiv ℝ w) x z z / 2| ≤ C / 6 := by
  set g1 := fderiv ℝ w x z
  set g2 := fderiv ℝ (fderiv ℝ w) x z z
  have hd0 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => w (x + t • z))
      (fderiv ℝ w (x + t • z) z) t := fun t ht =>
    hasDerivAt_comp_line hU hw (by norm_num) (hseg t ht)
  have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => fderiv ℝ w (x + t • z) z)
      (fderiv ℝ (fderiv ℝ w) (x + t • z) z z) t := fun t ht =>
    hasDerivAt_fderiv_comp_line hU hw (by norm_num) (hseg t ht)
  have hd2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => fderiv ℝ (fderiv ℝ w) (x + t • z) z z)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (x + t • z) z z z) t := fun t ht =>
    hasDerivAt_fderiv_fderiv_comp_line hU hw le_rfl (hseg t ht)
  -- generic chain for a sign `σ = ±1`
  have chain : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      σ * (w (x + z) - w x - g1 - g2 / 2) ≤ C / 6 := by
    intro σ hσ
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hσC : ∀ t ∈ Icc (0 : ℝ) 1,
        σ * fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (x + t • z) z z z ≤ C := fun t ht => by
      have := hC t ht
      rcases hσ with rfl | rfl
      · linarith [le_abs_self (fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (x + t • z) z z z)]
      · linarith [neg_abs_le (fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (x + t • z) z z z)]
    have h2 := nonpos_of_hasDerivAt_nonpos
      (f := fun t => σ * (fderiv ℝ (fderiv ℝ w) (x + t • z) z z - g2) - C * t)
      (f' := fun t => σ * fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (x + t • z) z z z - C)
      (fun t ht => by
        have := (((hd2 t ht).sub_const g2).const_mul σ).sub ((hasDerivAt_id t).const_mul C)
        convert this using 1 <;> (try funext s) <;> simp)
      (by simp [g2]) (fun t ht => by linarith [hσC t ht])
    have h1 := nonpos_of_hasDerivAt_nonpos
      (f := fun t => σ * (fderiv ℝ w (x + t • z) z - g1 - t * g2) - C * t ^ 2 / 2)
      (f' := fun t => σ * (fderiv ℝ (fderiv ℝ w) (x + t • z) z z - g2) - C * t)
      (fun t ht => by
        have := ((((hd1 t ht).sub_const g1).sub ((hasDerivAt_id t).mul_const g2)).const_mul
          σ).sub (((hasDerivAt_pow 2 t).const_mul C).div_const 2)
        convert this using 1 <;> (try funext s) <;> simp; ring)
      (by simp [g1]) h2
    have h0 := nonpos_of_hasDerivAt_nonpos
      (f := fun t => σ * (w (x + t • z) - w x - t * g1 - t ^ 2 * g2 / 2) - C * t ^ 3 / 6)
      (f' := fun t => σ * (fderiv ℝ w (x + t • z) z - g1 - t * g2) - C * t ^ 2 / 2)
      (fun t ht => by
        have := (((((hd0 t ht).sub_const (w x)).sub ((hasDerivAt_id t).mul_const g1)).sub
          (((hasDerivAt_pow 2 t).mul_const g2).div_const 2)).const_mul σ).sub
          (((hasDerivAt_pow 3 t).const_mul C).div_const 6)
        convert this using 1 <;> (try funext s) <;> simp; ring)
      (by simp) h1 1 ⟨zero_le_one, le_rfl⟩
    simp only [one_smul, one_mul, one_pow] at h0
    linarith
  have hp := chain 1 (Or.inl rfl)
  have hm := chain (-1) (Or.inr rfl)
  rw [abs_le]
  constructor <;> linarith

end MongeAmpere

end
