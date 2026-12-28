/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.NearUnitDensity.CompactContainment
import MongeAmpere.Convex.AffineNormalization
import MongeAmpere.Convex.SupportingPlane
import MongeAmpere.Viscosity.Basic
import MongeAmpere.Convex.ConvexGeometry
import MongeAmpere.Convex.ClosureConvexEnvelope
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Lemma N (d): John normalization of a compactly contained section

Lemma N (d) (`w2p:lem:N.d`). Let `(Ω, u)` satisfy `(H_ε)` and let `S = {u < ℓ}` (`ℓ x = ⟪q, x⟫ + a`)
be a compactly contained section of height `h`. If `T x = A x + b` is an affine bijection with
`B₁ ⊆ T(S) ⊆ Bₙ` and `ũ(y) = |det A|^{2/n} (u - ℓ)(T⁻¹ y)`, then `(T(S), ũ)` satisfies `(H_ε)`,
`κ = |det A|^{2/n} h` is `-min ũ`, `m₁ ≤ κ ≤ m₂`, `|B₁| (h/m₂)^{n/2} ≤ |S| ≤ |Bₙ| (h/m₁)^{n/2}` and
`‖A⁻¹‖ ≤ diam S / 2`. For `S = S_h(x₀)`: `ũ` is minimal at `T x₀`, `T(S_t(x₀)) = {ũ < -κ + κ t / h}`
for `0 < t ≤ h`, and the tangent functions correspond.

(The source writes `T x = A (x - b)`; we use `T x = A x + b`, as `exists_john_normalization`.)

## Main results

* `nearUnit_normalized_section` (`w2p:lem:N.d`), general compactly contained section.
* `nearUnit_normalized_sectionAt` (`w2p:lem:N.d`), the clause "if `S = S_h(x₀)`".
* `NearUnitSolution.normalize`: the bundled form used by the later parts.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The normalized function of Lemma N (d): `ũ(y) = c (u - ℓ)(T⁻¹ y)` with
`T x = A x + b`, `ℓ x = ⟪q, x⟫ + a`. -/
noncomputable def normFun (u : (E n) → ℝ) (A : (E n) ≃L[ℝ] (E n)) (b q : E n) (a c : ℝ) :
    (E n) → ℝ :=
  fun y => c * (u (A.symm (y - b)) - (⟪q, A.symm (y - b)⟫ + a))

theorem normFun_apply_affine (u : (E n) → ℝ) (A : (E n) ≃L[ℝ] (E n)) (b q : E n) (a c : ℝ)
    (x : E n) : normFun u A b q a c (A x + b) = c * (u x - (⟪q, x⟫ + a)) := by
  simp [normFun]

theorem affine_symm_apply (A : (E n) ≃L[ℝ] (E n)) (b x : E n) : A.symm (A x + b - b) = x := by
  simp

/-- A compactly contained section of a convex function on a convex open set is open, convex and
bounded when `Ω` is bounded. -/
theorem sectionOf_isOpen_convex {Ω : Set (E n)} {u : (E n) → ℝ} (hΩo : IsOpen Ω)
    (hu : ConvexOn ℝ Ω u) (q : E n) (a : ℝ) :
    IsOpen (sectionOf Ω u q a) ∧ Convex ℝ (sectionOf Ω u q a) := by
  refine ⟨isOpen_sectionOf hΩo hu q a, ?_⟩
  have := (convexOn_sub_inner_add_const hu q a).convex_lt 0
  convert this using 1
  ext x
  simp only [sectionOf, mem_ofPred_eq, sub_neg]

/-- The maximum of `ℓ - u` on a compactly contained nonempty section is attained in `S` and
equals the height. -/
theorem exists_eq_sectionHeight {Ω : Set (E n)} {u : (E n) → ℝ} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (huc : ConvexOn ℝ Ω u) {q : E n} {a : ℝ}
    (hSne : (sectionOf Ω u q a).Nonempty) (hScl : closure (sectionOf Ω u q a) ⊆ Ω) :
    ∃ xm ∈ sectionOf Ω u q a, ⟪q, xm⟫ + a - u xm = sectionHeight Ω u q a ∧
      ∀ x ∈ closure (sectionOf Ω u q a), ⟪q, x⟫ + a - u x ≤ sectionHeight Ω u q a := by
  set S := sectionOf Ω u q a with hS
  have hSo : IsOpen S := isOpen_sectionOf hΩo huc q a
  have hK : IsCompact (closure S) :=
    (hΩb.subset fun x (hx : x ∈ S) => hx.1).isCompact_closure
  have hcont : ContinuousOn (fun x => ⟪q, x⟫ + a - u x) (closure S) :=
    (Continuous.continuousOn (by fun_prop)).sub ((huc.continuousOn hΩo).mono hScl)
  obtain ⟨xm, hxm, hmax⟩ := hK.exists_isMaxOn (hSne.mono subset_closure) hcont
  have hxmS : xm ∈ S := by
    by_contra hxS
    have hfr : xm ∈ frontier S := ⟨hxm, by rwa [hSo.interior_eq]⟩
    have h0 := eq_of_mem_frontier_sectionOf hΩo huc hScl hfr
    obtain ⟨y, hy⟩ := hSne
    have h1 := hmax (subset_closure hy)
    simp only [mem_ofPred_eq] at h1
    have h2 := hy.2
    linarith
  have hgr : IsGreatest ((fun x => ⟪q, x⟫ + a - u x) '' S) (⟪q, xm⟫ + a - u xm) :=
    ⟨mem_image_of_mem _ hxmS, by
      rintro _ ⟨x, hx, rfl⟩
      exact hmax (subset_closure hx)⟩
  have hh : sectionHeight Ω u q a = ⟪q, xm⟫ + a - u xm := hgr.csSup_eq
  refine ⟨xm, hxmS, hh.symm, fun x hx => ?_⟩
  rw [hh]
  exact hmax hx

/-- The bundled conclusions of Lemma N (d) for a compactly contained section `S = {u < ℓ}` and an
affine bijection `T x = A x + b` with `B₁ ⊆ T(S) ⊆ Bₙ`. -/
theorem NearUnitSolution.normalize (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (hH : NearUnitSolution Ω u ε) {q : E n} {a : ℝ} (hSne : (sectionOf Ω u q a).Nonempty)
    (hScl : closure (sectionOf Ω u q a) ⊆ Ω) (A : (E n) ≃L[ℝ] (E n)) (b : E n)
    (hB1 : ball 0 1 ⊆ (fun x => A x + b) '' sectionOf Ω u q a)
    (hBn : (fun x => A x + b) '' sectionOf Ω u q a ⊆ ball 0 n) :
    NearUnitSolution ((fun x => A x + b) '' sectionOf Ω u q a)
        (normFun u A b q a (|(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ))) ε ∧
      (∃ y ∈ (fun x => A x + b) '' sectionOf Ω u q a,
        normFun u A b q a (|(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ)) y =
          -(|(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) * sectionHeight Ω u q a)) ∧
      (∀ y ∈ closure ((fun x => A x + b) '' sectionOf Ω u q a),
        -(|(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) * sectionHeight Ω u q a) ≤
          normFun u A b q a (|(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ)) y) ∧
      sectM₁ n ≤ |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) * sectionHeight Ω u q a ∧
      |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) * sectionHeight Ω u q a ≤ sectM₂ n ∧
      0 < sectionHeight Ω u q a := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set S := sectionOf Ω u q a with hS
  set c := |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) with hc
  have hdet := det_continuousLinearEquiv_ne_zero A
  have hc0 : 0 < c := Real.rpow_pos_of_pos (abs_pos.2 hdet) _
  obtain ⟨hSo, hSc⟩ := sectionOf_isOpen_convex hH.isOpen hH.convexOn q a
  set T : (E n) → (E n) := fun x => A x + b with hT
  set ũ := normFun u A b q a c with hũ
  set v : (E n) → ℝ := fun x => u x - (⟪q, x⟫ + a) with hv
  have hSΩ : S ⊆ Ω := fun x hx => hx.1
  have hvGE : DetHessianGE S v (1 - ε) := (hH.ge.sub_affine q a).mono hSo hSΩ
  have hvLE : DetHessianLE S v (1 + ε) := (hH.le.sub_affine q a).mono hSo hSΩ
  have hvc : ConvexOn ℝ S v := (convexOn_sub_inner_add_const hH.convexOn q a).subset hSΩ hSc
  have heq : EqOn (fun X => c * v (A.symm (X - b)) + (⟪(0 : E n), X⟫ + 0)) ũ (T '' S) :=
    fun X _ => by simp [hũ, normFun, hv]
  have hclT : closure (T '' S) = T '' closure S := (affine_image_closure A b S).symm
  have hfrT : frontier (T '' S) = T '' frontier S := (affine_image_frontier A b S).symm
  have hu_cl : ContinuousOn u (closure S) :=
    (hH.convexOn.continuousOn hH.isOpen).mono hScl
  have hũcont : ContinuousOn ũ (closure (T '' S)) := by
    rw [hclT]
    have hmaps : MapsTo (fun y => A.symm (y - b)) (T '' closure S) (closure S) := by
      rintro _ ⟨x, hx, rfl⟩
      simpa [hT] using hx
    have h1 : ContinuousOn (fun y => u (A.symm (y - b))) (T '' closure S) :=
      hu_cl.comp (Continuous.continuousOn (by fun_prop)) hmaps
    exact continuousOn_const.mul (h1.sub (Continuous.continuousOn (by fun_prop)))
  have hũ0 : ∀ y ∈ frontier (T '' S), ũ y = 0 := by
    rw [hfrT]
    rintro _ ⟨x, hx, rfl⟩
    rw [hũ, hT, normFun_apply_affine, eq_of_mem_frontier_sectionOf hH.isOpen hH.convexOn hScl hx,
      sub_self, mul_zero]
  have hH' : NearUnitSolution (T '' S) ũ ε :=
    ⟨(affineImageHomeomorph A b).isOpenMap _ hSo, convex_image_equiv_add_const A b hSc, hB1, hBn,
      hũcont, (convexOn_affine_image hvc A b 0 0 hc0).congr heq,
      hũ0, hH.eps_pos, hH.eps_le,
      ((hvGE.affine_image_normalized (by omega) A b 0 0).congr heq),
      ((hvLE.affine_image_normalized (by omega) A b 0 0).congr heq)⟩
  obtain ⟨xm, hxmS, hxmh, hxmax⟩ := exists_eq_sectionHeight hH.isOpen hH.isBounded hH.convexOn
    hSne hScl
  have hũT : ∀ x, ũ (T x) = -(c * (⟪q, x⟫ + a - u x)) := fun x => by
    rw [hũ, hT, normFun_apply_affine]; ring
  have hmin : ∀ y ∈ closure (T '' S), -(c * sectionHeight Ω u q a) ≤ ũ y := by
    rw [hclT]
    rintro _ ⟨x, hx, rfl⟩
    rw [hũT]
    have := hxmax x hx
    nlinarith
  have hattain : ũ (T xm) = -(c * sectionHeight Ω u q a) := by rw [hũT, hxmh]
  have hh0 : 0 < sectionHeight Ω u q a := by
    rw [← hxmh]; have := hxmS.2; linarith
  obtain ⟨xs, hxsΩ, hxsmin, -, hm2, hm1, -⟩ := hH'.exists_min hn
  have hxs : ũ xs = -(c * sectionHeight Ω u q a) :=
    le_antisymm (hattain ▸ hxsmin (T xm) (subset_closure (mem_image_of_mem T hxmS)))
      (hmin xs (subset_closure hxsΩ))
  refine ⟨hH', ⟨T xm, mem_image_of_mem T hxmS, hattain⟩, hmin, by linarith, by linarith, hh0⟩

/-- The volume of an affine image: `|T(S)| = |det A| |S|`. -/
theorem volume_affine_image (A : (E n) ≃L[ℝ] (E n)) (b : E n) (S : Set (E n)) :
    volume ((fun x => A x + b) '' S) =
      ENNReal.ofReal |(A : (E n) →L[ℝ] (E n)).det| * volume S := by
  have h1 : (fun x => A x + b) '' S = (fun y => y + b) '' (A '' S) := by
    rw [image_image]
  rw [h1, image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_continuousLinearEquiv]
  rfl

/-- The volume bounds of Lemma N (d): with `κ = c h ∈ [m₁, m₂]`, `c = |det A|^{2/n}`,
`|B₁| (h/m₂)^{n/2} ≤ |S| ≤ |Bₙ| (h/m₁)^{n/2}`. -/
theorem volume_bounds_of_normalize [NeZero n] {S : Set (E n)} (A : (E n) ≃L[ℝ] (E n)) (b : E n)
    (hB1 : ball 0 1 ⊆ (fun x => A x + b) '' S) (hBn : (fun x => A x + b) '' S ⊆ ball 0 n)
    {h : ℝ} (hh : 0 < h)
    (hκ1 : sectM₁ n ≤ |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) * h)
    (hκ2 : |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) * h ≤ sectM₂ n) :
    volume (ball (0 : E n) 1) * ENNReal.ofReal ((h / sectM₂ n) ^ ((n : ℝ) / 2)) ≤ volume S ∧
      volume S ≤ volume (ball (0 : E n) n) * ENNReal.ofReal ((h / sectM₁ n) ^ ((n : ℝ) / 2)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  set d := |(A : (E n) →L[ℝ] (E n)).det| with hd
  have hd0 : 0 < d := abs_pos.2 (det_continuousLinearEquiv_ne_zero A)
  have hm1 := sectM₁_pos n
  have hm2 : 0 < sectM₂ n := hm1.trans_le (hκ1.trans hκ2)
  have hvol := volume_affine_image A b S
  -- `d = (c)^{n/2}`
  have hdc : d = (d ^ (2 / n : ℝ)) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_mul hd0.le, show (2 / n : ℝ) * (n / 2) = 1 by field_simp, Real.rpow_one]
  have hp : 0 < (n : ℝ) / 2 := by positivity
  -- `d (h / m₂)^{n/2} ≤ 1 ≤ d (h / m₁)^{n/2}`
  have hlow : d * (h / sectM₂ n) ^ ((n : ℝ) / 2) ≤ 1 := by
    rw [hdc, ← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_one (by positivity) _ hp.le
    rw [← mul_div_assoc, div_le_one hm2]; exact hκ2
  have hup : 1 ≤ d * (h / sectM₁ n) ^ ((n : ℝ) / 2) := by
    rw [hdc, ← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.one_le_rpow _ hp.le
    rw [← mul_div_assoc, le_div_iff₀ hm1, one_mul]; exact hκ1
  have hS1 := measure_mono (μ := volume) hB1
  have hS2 := measure_mono (μ := volume) hBn
  rw [hvol] at hS1 hS2
  constructor
  · calc volume (ball (0 : E n) 1) * ENNReal.ofReal ((h / sectM₂ n) ^ ((n : ℝ) / 2))
        ≤ ENNReal.ofReal d * volume S * ENNReal.ofReal ((h / sectM₂ n) ^ ((n : ℝ) / 2)) :=
          mul_le_mul_left hS1 _
      _ = ENNReal.ofReal (d * (h / sectM₂ n) ^ ((n : ℝ) / 2)) * volume S := by
          rw [ENNReal.ofReal_mul hd0.le]; ring
      _ ≤ 1 * volume S := mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal hlow) _
      _ = volume S := one_mul _
  · calc volume S = 1 * volume S := (one_mul _).symm
      _ ≤ ENNReal.ofReal (d * (h / sectM₁ n) ^ ((n : ℝ) / 2)) * volume S :=
          mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal hup) _
      _ = ENNReal.ofReal d * volume S * ENNReal.ofReal ((h / sectM₁ n) ^ ((n : ℝ) / 2)) := by
          rw [ENNReal.ofReal_mul hd0.le]; ring
      _ ≤ volume (ball (0 : E n) n) * ENNReal.ofReal ((h / sectM₁ n) ^ ((n : ℝ) / 2)) :=
          mul_le_mul_left hS2 _

/-- **Lemma N (d)** (`w2p:lem:N.d`): let `(Ω, u)` satisfy `(H_ε)` (Definition 0.5), let
`S = {x ∈ Ω | u x < ⟪q, x⟫ + a}` be a compactly contained section (nonempty, `closure S ⊆ Ω`) of
height `h = sectionHeight Ω u q a`, and let `T x = A x + b` be an affine bijection with
`B₁ ⊆ T(S) ⊆ Bₙ` (F10). Put `c = |det A|^{2/n}`, `ũ(y) = c (u - ℓ)(T⁻¹ y)` and `κ = c h`. Then
`(T(S), ũ)` satisfies `(H_ε)`; `κ = -min ũ` (attained in `T(S)`); `m₁ ≤ κ ≤ m₂`;
`|B₁| (h/m₂)^{n/2} ≤ |S| ≤ |Bₙ| (h/m₁)^{n/2}`; and `‖A⁻¹‖ ≤ diam S / 2`. Graph dependencies:
`ext:w2p:F:john` (statement level), `w2p:def:section` (`u = ℓ` on `∂S`), `w2p:lem:A.d`,
`w2p:lem:A.b` (with `c = |det A|^{2/n}`), `w2p:lem:N.b` (on `(T(S), ũ)`),
`w2p:lem:N.d#john-bound`. -/
theorem nearUnit_normalized_section (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n)
    (hu : ContinuousOn u (closure Ω)) (huc : ConvexOn ℝ Ω u) (hu0 : ∀ x ∈ frontier Ω, u x = 0)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hGE : DetHessianGE Ω u (1 - ε))
    (hLE : DetHessianLE Ω u (1 + ε)) {q : E n} {a : ℝ} (hSne : (sectionOf Ω u q a).Nonempty)
    (hScl : closure (sectionOf Ω u q a) ⊆ Ω) (A : (E n) ≃L[ℝ] (E n)) (b : E n)
    (hTB1 : ball 0 1 ⊆ (fun x => A x + b) '' sectionOf Ω u q a)
    (hTBn : (fun x => A x + b) '' sectionOf Ω u q a ⊆ ball 0 n) :
    let S := sectionOf Ω u q a
    let c := |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ)
    let Ω' := (fun x => A x + b) '' S
    let ũ : (E n) → ℝ := fun y => c * (u (A.symm (y - b)) - (⟪q, A.symm (y - b)⟫ + a))
    let κ := c * sectionHeight Ω u q a
    (IsOpen Ω' ∧ Convex ℝ Ω' ∧ ball 0 1 ⊆ Ω' ∧ Ω' ⊆ ball 0 n ∧ ContinuousOn ũ (closure Ω') ∧
      ConvexOn ℝ Ω' ũ ∧ (∀ y ∈ frontier Ω', ũ y = 0) ∧ DetHessianGE Ω' ũ (1 - ε) ∧
      DetHessianLE Ω' ũ (1 + ε)) ∧
    (∃ y ∈ Ω', ũ y = -κ) ∧ (∀ y ∈ closure Ω', -κ ≤ ũ y) ∧
    sectM₁ n ≤ κ ∧ κ ≤ sectM₂ n ∧
    volume (ball (0 : E n) 1) *
        ENNReal.ofReal ((sectionHeight Ω u q a / sectM₂ n) ^ ((n : ℝ) / 2)) ≤ volume S ∧
    volume S ≤ volume (ball (0 : E n) n) *
        ENNReal.ofReal ((sectionHeight Ω u q a / sectM₁ n) ^ ((n : ℝ) / 2)) ∧
    ‖(A.symm : (E n) →L[ℝ] (E n))‖ ≤ Metric.diam S / 2 := by
  have : NeZero n := ⟨by omega⟩
  have hH : NearUnitSolution Ω u ε := ⟨hΩo, hΩc, hB1, hBn, hu, huc, hu0, hε, hε2, hGE, hLE⟩
  obtain ⟨hH', hatt, hmin, hk1, hk2, hh0⟩ := hH.normalize hn hSne hScl A b hTB1 hTBn
  obtain ⟨hv1, hv2⟩ := volume_bounds_of_normalize A b hTB1 hTBn hh0 hk1 hk2
  exact ⟨⟨hH'.isOpen, hH'.convex, hH'.ball_subset, hH'.subset_ball, hH'.cont, hH'.convexOn,
    hH'.frontier_eq, hH'.ge, hH'.le⟩, hatt, hmin, hk1, hk2, hv1, hv2,
    norm_inverse_le_half_diam (hH.isBounded.subset fun x (hx : x ∈ sectionOf Ω u q a) => hx.1) A b
      hTB1⟩

/-- The gradient of the normalized function: for `x₁ ∈ Ω` where `u` is differentiable,
`⟪∇ũ(T x₁), w⟫ = c (⟪∇u(x₁), A⁻¹ w⟫ - ⟪q, A⁻¹ w⟫)`. -/
theorem inner_gradient_normFun {u : (E n) → ℝ} (A : (E n) ≃L[ℝ] (E n)) (b q : E n) (a c : ℝ)
    {x₁ : E n} (hd : DifferentiableAt ℝ u x₁) (w : E n) :
    ⟪gradient (normFun u A b q a c) (A x₁ + b), w⟫ =
      c * (⟪gradient u x₁, A.symm w⟫ - ⟪q, A.symm w⟫) := by
  have hT : HasFDerivAt (fun y : E n => A.symm (y - b))
      ((A.symm : (E n) →L[ℝ] (E n))) (A x₁ + b) := by
    have h0 := ((A.symm : (E n) →L[ℝ] (E n)).hasFDerivAt (x := A x₁ + b)).sub_const (A.symm b)
    have hfun : (fun y : E n => A.symm (y - b)) =
        fun y => (A.symm : (E n) →L[ℝ] (E n)) y - A.symm b := by
      funext y; simp [map_sub]
    rw [hfun]; exact h0
  have hx : A.symm (A x₁ + b - b) = x₁ := by simp
  have hu' : HasFDerivAt u (fderiv ℝ u x₁) (A.symm (A x₁ + b - b)) := by
    rw [hx]; exact hd.hasFDerivAt
  have hcomp := hu'.comp (A x₁ + b) hT
  have hinner := ((innerSL ℝ q).hasFDerivAt (x := A.symm (A x₁ + b - b))).comp (A x₁ + b) hT
  have hall := HasFDerivAt.const_mul (hcomp.sub (hinner.add_const a)) c
  have hf : HasFDerivAt (normFun u A b q a c) _ (A x₁ + b) := hall
  rw [inner_gradient_left, hf.fderiv]
  simp only [smul_apply, sub_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply, smul_eq_mul,
    ContinuousLinearEquiv.coe_coe]
  rw [← inner_gradient_left]

/-- **Lemma N (d)** (`w2p:lem:N.d`), the clause for `S = S_h(x₀)`: let `(Ω, u)` satisfy
`(H_ε)`, `x₀ ∈ Ω`, `h > 0` with `S_h(x₀)` compactly contained, and `T x = A x + b` with
`B₁ ⊆ T(S_h(x₀)) ⊆ Bₙ`; let `c = |det A|^{2/n}` and `ũ(y) = c (u - ℓ_{x₀} - h)(T⁻¹ y)`. Then the
height of `S_h(x₀)` is `h` (so `κ = c h`), `ũ` attains its minimum `-κ` over `closure T(S)` at
`T x₀`, `T(S_t(x₀)) = {y ∈ T(S) | ũ y < -κ + κ t / h}` for `0 < t ≤ h`, and for `x₁ ∈ S` the
tangent functions correspond: `ũ - ℓ̃_{T x₁} = c (u - ℓ_{x₁}) ∘ T⁻¹` on `T(S)`. Graph
dependencies: as `nearUnit_normalized_section`, and `w2p:lem:N.a` (`u` differentiable, so `ℓ_{x₁}`
is defined). -/
theorem nearUnit_normalized_sectionAt (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hB1 : ball 0 1 ⊆ Ω) (hBn : Ω ⊆ ball 0 n)
    (hu : ContinuousOn u (closure Ω)) (huc : ConvexOn ℝ Ω u) (hu0 : ∀ x ∈ frontier Ω, u x = 0)
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hGE : DetHessianGE Ω u (1 - ε))
    (hLE : DetHessianLE Ω u (1 + ε)) {x₀ : E n} (hx₀ : x₀ ∈ Ω) {h : ℝ} (hh : 0 < h)
    (hScl : closure (sectionAt Ω u x₀ h) ⊆ Ω) (A : (E n) ≃L[ℝ] (E n)) (b : E n)
    (_hTB1 : ball 0 1 ⊆ (fun x => A x + b) '' sectionAt Ω u x₀ h)
    (_hTBn : (fun x => A x + b) '' sectionAt Ω u x₀ h ⊆ ball 0 n) :
    let c := |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ)
    let Ω' := (fun x => A x + b) '' sectionAt Ω u x₀ h
    let ũ : (E n) → ℝ := fun y =>
      c * (u (A.symm (y - b)) - (u x₀ + ⟪gradient u x₀, A.symm (y - b) - x₀⟫ + h))
    sectionHeight Ω u (gradient u x₀) (u x₀ - ⟪gradient u x₀, x₀⟫ + h) = h ∧
    ũ (A x₀ + b) = -(c * h) ∧ (∀ y ∈ closure Ω', ũ (A x₀ + b) ≤ ũ y) ∧
    (∀ t : ℝ, 0 < t → t ≤ h →
      (fun x => A x + b) '' sectionAt Ω u x₀ t = {y ∈ Ω' | ũ y < -(c * h) + c * h * t / h}) ∧
    ∀ x₁ ∈ sectionAt Ω u x₀ h, ∀ y ∈ Ω',
      ũ y - (ũ (A x₁ + b) + ⟪gradient ũ (A x₁ + b), y - (A x₁ + b)⟫) =
        c * (u (A.symm (y - b)) - (u x₁ + ⟪gradient u x₁, A.symm (y - b) - x₁⟫)) := by
  intro c Ω' ũ
  have : NeZero n := ⟨by omega⟩
  have hH : NearUnitSolution Ω u ε := ⟨hΩo, hΩc, hB1, hBn, hu, huc, hu0, hε, hε2, hGE, hLE⟩
  have hd := det_continuousLinearEquiv_ne_zero A
  have hc0 : 0 < c := Real.rpow_pos_of_pos (abs_pos.2 hd) _
  set q := gradient u x₀ with hq
  set a := u x₀ - ⟪q, x₀⟫ + h with ha
  have hSeq : sectionAt Ω u x₀ h = sectionOf Ω u q a := sectionAt_eq_sectionOf Ω u x₀ h
  have hũeq : ũ = normFun u A b q a c := by
    funext y
    simp only [ũ, normFun, ha, inner_sub_right]
    ring
  have hsupp : ∀ x ∈ Ω, u x₀ + ⟪q, x - x₀⟫ ≤ u x :=
    isSupportingAt_gradient_of_convexOn huc hx₀ (hH.differentiableAt hn hx₀)
  have hx₀S : x₀ ∈ sectionAt Ω u x₀ h := ⟨hx₀, by
    simp only [sub_self, inner_zero_right, add_zero, lt_add_iff_pos_right]; exact hh⟩
  -- the height is `h`
  have hheight : sectionHeight Ω u q a = h := by
    obtain ⟨xm, hxmS, hxmh, hxmax⟩ := exists_eq_sectionHeight hΩo hH.isBounded huc
      (hSeq ▸ ⟨x₀, hx₀S⟩) (hSeq ▸ hScl)
    have h1 := hxmax x₀ (subset_closure (hSeq ▸ hx₀S))
    have h2 := hsupp xm hxmS.1
    rw [inner_sub_right] at h2
    rw [ha] at h1 hxmh
    linarith
  have hũT : ∀ x, ũ (A x + b) = c * (u x - (u x₀ + ⟪q, x - x₀⟫ + h)) := fun x => by
    simp [ũ, hq]
  refine ⟨hheight, ?_, ?_, ?_, ?_⟩
  · rw [hũT]; simp
  · intro y hy
    rw [← affine_image_closure] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hũT, hũT]
    have hxΩ : x ∈ Ω := hScl hx
    have := hsupp x hxΩ
    simp only [sub_self, inner_zero_right, add_zero]
    nlinarith
  · intro t ht htn
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, ⟨hx.1, by linarith [hx.2]⟩, rfl⟩, ?_⟩
      change ũ (A x + b) < _
      rw [hũT, show -(c * h) + c * h * t / h = c * (t - h) by field_simp; ring]
      have := hx.2
      exact mul_lt_mul_of_pos_left (by linarith) hc0
    · rintro ⟨⟨x, hx, rfl⟩, hlt⟩
      refine ⟨x, ⟨hx.1, ?_⟩, rfl⟩
      change ũ (A x + b) < _ at hlt
      rw [hũT, show -(c * h) + c * h * t / h = c * (t - h) by field_simp; ring] at hlt
      have := lt_of_mul_lt_mul_left hlt hc0.le
      linarith
  · intro x₁ hx₁ y hy
    have hd1 : DifferentiableAt ℝ u x₁ := hH.differentiableAt hn hx₁.1
    rw [hũeq, inner_gradient_normFun A b q a c hd1]
    have hsy : A.symm (y - (A x₁ + b)) = A.symm (y - b) - x₁ := by
      rw [show y - (A x₁ + b) = (y - b) - A x₁ by abel, map_sub,
        ContinuousLinearEquiv.symm_apply_apply]
    rw [hsy]
    simp only [normFun, add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply, ha,
      inner_sub_right]
    ring

end MongeAmpere

end
