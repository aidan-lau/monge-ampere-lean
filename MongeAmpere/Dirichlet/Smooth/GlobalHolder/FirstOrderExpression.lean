/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MongeAmpere.Dirichlet.Smooth.Estimate.TangentialDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# First-order expressions `Dw(·)(a ·)`

Step B2 of the global `C^{2,α}` estimate along the continuity path.

For `Φ(y) = DF(y)(a y)` with `F, a ∈ C²` on an open `V` and a convex `C ⊆ V` on which
`|DF| ≤ A₁`, `‖D²F‖ ≤ A₂`, `|a| ≤ T₀`, `‖Da‖ ≤ T₁`, `‖D²a‖ ≤ T₂`:

* `norm_fderiv_field_le`: `‖DΦ‖ ≤ A₁ T₁ + A₂ T₀`;
* `norm_fderiv_field_sub_le`: `‖DΦ(y) - DΦ(x)‖ ≤ T₀ ‖D²F(y) - D²F(x)‖ + (2 A₂ T₁ + A₁ T₂) |y - x|`;
* `abs_fderiv_fderiv_field_sub_le`: conversely
  `|D²F(x)[v, a(x̄)] - D²F(x̄)[v, a(x̄)]| ≤ (‖DΦ(x) - DΦ(x̄)‖ + (2 A₂ T₁ + A₁ T₂) |x - x̄|) |v|`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

section Field

variable {V C : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → ℝ}
  {a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {A1 A2 T0 T1 T2 : ℝ}

theorem differentiableAt_fderiv_of_contDiffOn (hV : IsOpen V) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f V) {x : E} (hx : x ∈ V) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  (((hf.contDiffAt (hV.mem_nhds hx))).fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)

theorem differentiableAt_fderiv_of_contDiffOn' (hV : IsOpen V) {f : E → E}
    (hf : ContDiffOn ℝ 2 f V) {x : E} (hx : x ∈ V) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  (((hf.contDiffAt (hV.mem_nhds hx))).fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)

theorem norm_fderiv_field_le (hV : IsOpen V) (hF : ContDiffOn ℝ 2 F V)
    (ha : ContDiffOn ℝ 2 a V) {x : E} (hx : x ∈ V) (hA1 : ‖fderiv ℝ F x‖ ≤ A1)
    (hA2 : ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ A2) (hT0 : ‖a x‖ ≤ T0) (hT1 : ‖fderiv ℝ a x‖ ≤ T1) :
    ‖fderiv ℝ (fun z => fderiv ℝ F z (a z)) x‖ ≤ A1 * T1 + A2 * T0 := by
  have hA10 : 0 ≤ A1 := (norm_nonneg _).trans hA1
  have hA20 : 0 ≤ A2 := (norm_nonneg _).trans hA2
  refine ContinuousLinearMap.opNorm_le_bound _ (by
    have := (norm_nonneg _).trans hT0; have := (norm_nonneg _).trans hT1; positivity) fun v => ?_
  rw [fderiv_fderiv_apply_field (differentiableAt_fderiv_of_contDiffOn hV hF hx)
    ((ha.contDiffAt (hV.mem_nhds hx)).differentiableAt (by norm_num))]
  calc ‖fderiv ℝ F x (fderiv ℝ a x v) + fderiv ℝ (fderiv ℝ F) x v (a x)‖
      ≤ ‖fderiv ℝ F x (fderiv ℝ a x v)‖ + ‖fderiv ℝ (fderiv ℝ F) x v (a x)‖ := norm_add_le _ _
    _ ≤ ‖fderiv ℝ F x‖ * (‖fderiv ℝ a x‖ * ‖v‖) +
          ‖fderiv ℝ (fderiv ℝ F) x‖ * ‖v‖ * ‖a x‖ := by
        gcongr
        · exact ((fderiv ℝ F x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((fderiv ℝ a x).le_opNorm v) (norm_nonneg _))
        · exact (fderiv ℝ (fderiv ℝ F) x).le_opNorm₂ v (a x)
    _ ≤ A1 * (T1 * ‖v‖) + A2 * ‖v‖ * T0 := by gcongr
    _ = (A1 * T1 + A2 * T0) * ‖v‖ := by ring

/-- Lipschitz bounds on a convex set from derivative bounds. -/
theorem field_lip (hV : IsOpen V) (hCV : C ⊆ V) (hC : Convex ℝ C) (hF : ContDiffOn ℝ 2 F V)
    (ha : ContDiffOn ℝ 2 a V) (hA2 : ∀ x ∈ C, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ A2)
    (hT1 : ∀ x ∈ C, ‖fderiv ℝ a x‖ ≤ T1) (hT2 : ∀ x ∈ C, ‖fderiv ℝ (fderiv ℝ a) x‖ ≤ T2)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ A2 * ‖y - x‖ ∧
      ‖fderiv ℝ a y - fderiv ℝ a x‖ ≤ T2 * ‖y - x‖ ∧ ‖a y - a x‖ ≤ T1 * ‖y - x‖ :=
  ⟨hC.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => differentiableAt_fderiv_of_contDiffOn hV hF (hCV hz)) hA2 hx hy,
    hC.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => differentiableAt_fderiv_of_contDiffOn' hV ha (hCV hz)) hT2 hx hy,
    hC.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (ha.contDiffAt (hV.mem_nhds (hCV hz))).differentiableAt (by norm_num))
      hT1 hx hy⟩

/-- Oscillation of `DΦ` in terms of the oscillation of `D²F`. -/
theorem norm_fderiv_field_sub_le (hV : IsOpen V) (hCV : C ⊆ V) (hC : Convex ℝ C)
    (hF : ContDiffOn ℝ 2 F V) (ha : ContDiffOn ℝ 2 a V) (hA1 : ∀ x ∈ C, ‖fderiv ℝ F x‖ ≤ A1)
    (hA2 : ∀ x ∈ C, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ A2) (hT0 : ∀ x ∈ C, ‖a x‖ ≤ T0)
    (hT1 : ∀ x ∈ C, ‖fderiv ℝ a x‖ ≤ T1) (hT2 : ∀ x ∈ C, ‖fderiv ℝ (fderiv ℝ a) x‖ ≤ T2)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    ‖fderiv ℝ (fun z => fderiv ℝ F z (a z)) y - fderiv ℝ (fun z => fderiv ℝ F z (a z)) x‖ ≤
      T0 * ‖fderiv ℝ (fderiv ℝ F) y - fderiv ℝ (fderiv ℝ F) x‖ +
        (2 * A2 * T1 + A1 * T2) * ‖y - x‖ := by
  obtain ⟨L1, L2, L3⟩ := field_lip hV hCV hC hF ha hA2 hT1 hT2 hx hy
  have hA10 : 0 ≤ A1 := (norm_nonneg _).trans (hA1 x hx)
  have hA20 : 0 ≤ A2 := (norm_nonneg _).trans (hA2 x hx)
  have hT00 : 0 ≤ T0 := (norm_nonneg _).trans (hT0 x hx)
  have hT10 : 0 ≤ T1 := (norm_nonneg _).trans (hT1 x hx)
  have hT20 : 0 ≤ T2 := (norm_nonneg _).trans (hT2 x hx)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hda : ∀ z ∈ C, DifferentiableAt ℝ a z := fun z hz =>
    (ha.contDiffAt (hV.mem_nhds (hCV hz))).differentiableAt (by norm_num)
  rw [sub_apply, fderiv_fderiv_apply_field (differentiableAt_fderiv_of_contDiffOn hV hF (hCV hy))
    (hda y hy), fderiv_fderiv_apply_field (differentiableAt_fderiv_of_contDiffOn hV hF (hCV hx))
    (hda x hx)]
  set DFy := fderiv ℝ F y
  set DFx := fderiv ℝ F x
  set Day := fderiv ℝ a y
  set Dax := fderiv ℝ a x
  set D2y := fderiv ℝ (fderiv ℝ F) y
  set D2x := fderiv ℝ (fderiv ℝ F) x
  have hid : DFy (Day v) + D2y v (a y) - (DFx (Dax v) + D2x v (a x)) =
      (DFy - DFx) (Day v) + DFx ((Day - Dax) v) + (D2y - D2x) v (a y) +
        D2x v (a y - a x) := by
    simp only [sub_apply, map_sub]; ring
  rw [hid]
  have e1 : ‖(DFy - DFx) (Day v)‖ ≤ A2 * ‖y - x‖ * (T1 * ‖v‖) :=
    ((DFy - DFx).le_opNorm _).trans (mul_le_mul L1 ((Day.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hT1 y hy) (norm_nonneg _))) (norm_nonneg _) (by positivity))
  have e2 : ‖DFx ((Day - Dax) v)‖ ≤ A1 * (T2 * ‖y - x‖ * ‖v‖) :=
    (DFx.le_opNorm _).trans (mul_le_mul (hA1 x hx) (((Day - Dax).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right L2 (norm_nonneg _))) (norm_nonneg _) hA10)
  have e3 : ‖(D2y - D2x) v (a y)‖ ≤ ‖D2y - D2x‖ * ‖v‖ * T0 :=
    ((D2y - D2x).le_opNorm₂ v (a y)).trans
      (mul_le_mul_of_nonneg_left (hT0 y hy) (by positivity))
  have e4 : ‖D2x v (a y - a x)‖ ≤ A2 * ‖v‖ * (T1 * ‖y - x‖) :=
    (D2x.le_opNorm₂ v _).trans (mul_le_mul (mul_le_mul_of_nonneg_right (hA2 x hx)
      (norm_nonneg _)) L3 (norm_nonneg _) (by positivity))
  calc ‖(DFy - DFx) (Day v) + DFx ((Day - Dax) v) + (D2y - D2x) v (a y) + D2x v (a y - a x)‖
      ≤ ‖(DFy - DFx) (Day v)‖ + ‖DFx ((Day - Dax) v)‖ + ‖(D2y - D2x) v (a y)‖ +
          ‖D2x v (a y - a x)‖ := norm_add₄_le
    _ ≤ A2 * ‖y - x‖ * (T1 * ‖v‖) + A1 * (T2 * ‖y - x‖ * ‖v‖) + ‖D2y - D2x‖ * ‖v‖ * T0 +
          A2 * ‖v‖ * (T1 * ‖y - x‖) := by linarith
    _ = (T0 * ‖D2y - D2x‖ + (2 * A2 * T1 + A1 * T2) * ‖y - x‖) * ‖v‖ := by ring

/-- `D²F(x)[v, a(x̄)] - D²F(x̄)[v, a(x̄)]` in terms of `DΦ(x) - DΦ(x̄)`. -/
theorem abs_fderiv_fderiv_field_sub_le (hV : IsOpen V) (hCV : C ⊆ V) (hC : Convex ℝ C)
    (hF : ContDiffOn ℝ 2 F V) (ha : ContDiffOn ℝ 2 a V) (hA1 : ∀ x ∈ C, ‖fderiv ℝ F x‖ ≤ A1)
    (hA2 : ∀ x ∈ C, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ A2)
    (hT1 : ∀ x ∈ C, ‖fderiv ℝ a x‖ ≤ T1) (hT2 : ∀ x ∈ C, ‖fderiv ℝ (fderiv ℝ a) x‖ ≤ T2)
    {x xb : E} (hx : x ∈ C) (hxb : xb ∈ C) (v : E) :
    |fderiv ℝ (fderiv ℝ F) x v (a xb) - fderiv ℝ (fderiv ℝ F) xb v (a xb)| ≤
      (‖fderiv ℝ (fun z => fderiv ℝ F z (a z)) x - fderiv ℝ (fun z => fderiv ℝ F z (a z)) xb‖ +
        (2 * A2 * T1 + A1 * T2) * ‖x - xb‖) * ‖v‖ := by
  obtain ⟨L1, L2, L3⟩ := field_lip hV hCV hC hF ha hA2 hT1 hT2 hxb hx
  have hA10 : 0 ≤ A1 := (norm_nonneg _).trans (hA1 x hx)
  have hA20 : 0 ≤ A2 := (norm_nonneg _).trans (hA2 x hx)
  have hT10 : 0 ≤ T1 := (norm_nonneg _).trans (hT1 x hx)
  have hda : ∀ z ∈ C, DifferentiableAt ℝ a z := fun z hz =>
    (ha.contDiffAt (hV.mem_nhds (hCV hz))).differentiableAt (by norm_num)
  set Φ' := fderiv ℝ (fun z => fderiv ℝ F z (a z))
  have hΦx := fderiv_fderiv_apply_field (differentiableAt_fderiv_of_contDiffOn hV hF (hCV hx))
    (hda x hx) v
  have hΦb := fderiv_fderiv_apply_field (differentiableAt_fderiv_of_contDiffOn hV hF (hCV hxb))
    (hda xb hxb) v
  set DFx := fderiv ℝ F x
  set DFb := fderiv ℝ F xb
  set Dax := fderiv ℝ a x
  set Dab := fderiv ℝ a xb
  set D2x := fderiv ℝ (fderiv ℝ F) x
  set D2b := fderiv ℝ (fderiv ℝ F) xb
  have hid : D2x v (a xb) - D2b v (a xb) = (Φ' x - Φ' xb) v - (DFx - DFb) (Dax v) -
      DFb ((Dax - Dab) v) - D2x v (a x - a xb) := by
    rw [sub_apply, hΦx, hΦb]
    simp only [sub_apply, map_sub]; ring
  rw [hid, ← Real.norm_eq_abs]
  have e0 : ‖(Φ' x - Φ' xb) v‖ ≤ ‖Φ' x - Φ' xb‖ * ‖v‖ := (Φ' x - Φ' xb).le_opNorm v
  have e1 : ‖(DFx - DFb) (Dax v)‖ ≤ A2 * ‖x - xb‖ * (T1 * ‖v‖) :=
    ((DFx - DFb).le_opNorm _).trans (mul_le_mul L1 ((Dax.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hT1 x hx) (norm_nonneg _))) (norm_nonneg _) (by positivity))
  have e2 : ‖DFb ((Dax - Dab) v)‖ ≤ A1 * (T2 * ‖x - xb‖ * ‖v‖) :=
    (DFb.le_opNorm _).trans (mul_le_mul (hA1 xb hxb) (((Dax - Dab).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right L2 (norm_nonneg _))) (norm_nonneg _) hA10)
  have e4 : ‖D2x v (a x - a xb)‖ ≤ A2 * ‖v‖ * (T1 * ‖x - xb‖) :=
    (D2x.le_opNorm₂ v _).trans (mul_le_mul (mul_le_mul_of_nonneg_right (hA2 x hx)
      (norm_nonneg _)) L3 (norm_nonneg _) (by positivity))
  have h4 := norm_sub_le ((Φ' x - Φ' xb) v - (DFx - DFb) (Dax v) - DFb ((Dax - Dab) v))
    (D2x v (a x - a xb))
  have h3 := norm_sub_le ((Φ' x - Φ' xb) v - (DFx - DFb) (Dax v)) (DFb ((Dax - Dab) v))
  have h2 := norm_sub_le ((Φ' x - Φ' xb) v) ((DFx - DFb) (Dax v))
  have hfin : (‖Φ' x - Φ' xb‖ + (2 * A2 * T1 + A1 * T2) * ‖x - xb‖) * ‖v‖ =
      ‖Φ' x - Φ' xb‖ * ‖v‖ + A2 * ‖x - xb‖ * (T1 * ‖v‖) + A1 * (T2 * ‖x - xb‖ * ‖v‖) +
        A2 * ‖v‖ * (T1 * ‖x - xb‖) := by ring
  rw [hfin]
  linarith

end Field

end MongeAmpere

end
