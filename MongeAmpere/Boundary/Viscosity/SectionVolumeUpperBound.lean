/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Compat.Viscosity
public import MongeAmpere.Viscosity.StrictComparison
public import MongeAmpere.Viscosity.Basic
public import MongeAmpere.Convex.JohnNormalization
public import MongeAmpere.Convex.AffineNormalization
public import MongeAmpere.Viscosity.Alexandrov.RelativeSubdifferential
public import MongeAmpere.Section.NearUnitDensity.JohnNormalization
public import Mathlib.Analysis.Convex.Measure

/-!
# Upper volume bound for sections, including sections touching the boundary

Source: O. Savin, *Pointwise `C^{2,α}` estimates at the boundary for the Monge–Ampère equation*,
JAMS 2013 (arXiv 1101.5436), estimate (4.4) in the proof of Proposition 4.1 (p. 12–13):
`|S_h| ≤ C h^{n/2}` with `C = C(n, λ)`, used again in the proof of Proposition 3.2 (p. 9, "we obtain
(see (4.4)) `|S_h| ≤ C h^{n/2}`"). Savin's sections `S_h = {x ∈ Ω̄ : u(x) < h}` may touch `∂Ω`; only
`det D²u ≥ λ` and `0 ≤ u ≤ h` on `S_h` enter.

## Statement

For `u` convex on a bounded open convex `Ω` with `det D²u ≥ λ > 0` in the viscosity sense
(`MongeAmpere.DetHessianGE`) and a section `S = {x ∈ Ω : u x < ℓ x}` (`ℓ x = ⟪q, x⟫ + a`, the
library's `sectionOf`) of depth at most `h` (`ℓ - h ≤ u` on `S`),
`|closure S| ≤ C(n, λ) h^{n/2}`. No compact containment of `S` in `Ω` is assumed.

## Proof

John's lemma (`exists_john_normalization`) gives `T x = A x + b` with
`B₁ ⊆ T(S̄) ⊆ B̄ₙ`, hence `B₁ ⊆ T(S)` (`S` open convex). The normalized function
`w = |det A|^{2/n} (u - ℓ) ∘ T⁻¹` satisfies `det D²w ≥ λ` on `T(S)` (`lem:A`,
`DetHessianGE.affine_image_normalized`), is negative there and `≥ -|det A|^{2/n} h`. Its dilation
`W(x) = w(x/2)` is continuous and negative on `B̄₁` with `det D²W ≥ λ/4ⁿ`, so the library's
Lemma 2A (`le_neg_rpow_div_two_of_detHessianGE_ball`, the paraboloid comparison of Savin's (4.4))
gives `|det A|^{2/n} h ≥ λ^{1/n}/8`. Finally `|det A| |S̄| ≤ |B̄ₙ|`. The dilation by `1/2` avoids
any use of `u` on `∂Ω`, where Savin's sections may reach.

## Main results

* `volUpperConst`, `volUpperConst_pos`: the constant `C(n, λ) = |B̄ₙ| (8 λ^{-1/n})^{n/2}`.
* `volume_closure_sectionOf_le`: the bound for `closure (sectionOf Ω u q a)` (viscosity form).
* `volume_le_of_inter_subset_sectionOf`: the same for any `T ⊆ Ω̄` with `T ∩ Ω ⊆ S` (Savin's
  sections in `Ω̄`; `|∂Ω| = 0`).
* `volume_section_le_rpow`: Savin's normalization (3.3), `u ≥ 0`, `S_h ∩ Ω ⊆ {u < h}`.
* `exists_volume_section_le`: `∃ C(n, λ) > 0` form.
* `volume_le_of_inter_subset_sectionOf_of_le_det`, `volume_section_le_rpow_of_le_det`: classical
  `C²` forms (`lam ≤ det D²u` pointwise), through bridge B5.
* Steps: `rpow_div_eight_le_det_mul_height` (comparison on the John ellipsoid),
  `volume_le_of_det_mul_height` (volume of the John image).
-/

public section

open Set Metric MeasureTheory
open scoped RealInnerProductSpace ENNReal Pointwise

namespace MongeAmpere.BoundaryViscosity

open MongeAmpere

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### The constant -/

/-- The constant of Savin's (4.4): `C(n, λ) = |B̄ₙ| (8 / λ^{1/n})^{n/2}`. -/
@[expose] noncomputable def volUpperConst (n : ℕ) (lam : ℝ) : ℝ :=
  (volume (closedBall (0 : E n) n)).toReal * (8 / lam ^ (1 / (n : ℝ))) ^ ((n : ℝ) / 2)

theorem volUpperConst_pos [NeZero n] {lam : ℝ} (hlam : 0 < lam) : 0 < volUpperConst n lam := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hv : 0 < (volume (closedBall (0 : E n) n)).toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos volume _ hn).ne' measure_closedBall_lt_top.ne
  have hl : 0 < lam ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hlam _
  unfold volUpperConst
  positivity

/-! ### The two steps -/

/-- Savin's (4.4), the comparison step: if `v < 0` on an open set `S` containing the John ball
`T⁻¹(B₁)`, `v ≥ -h` on `S` and `det D²v ≥ λ` in the viscosity sense, then
`λ^{1/n} / 8 ≤ |det A|^{2/n} h`. -/
theorem rpow_div_eight_le_det_mul_height [NeZero n] {S : Set (E n)} {v : (E n) → ℝ}
    {lam h : ℝ} (hlam : 0 < lam) (hGE : DetHessianGE S v lam) (hv : ContinuousOn v S)
    (hneg : ∀ x ∈ S, v x < 0) (hlow : ∀ x ∈ S, -h ≤ v x) (A : (E n) ≃L[ℝ] (E n)) (b : E n)
    (hB : ball 0 1 ⊆ (fun x => A x + b) '' S) :
    lam ^ (1 / (n : ℝ)) / 8 ≤ |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) * h := by
  set c := |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) with hc_def
  have hc : 0 < c := Real.rpow_pos_of_pos (abs_pos.2 (det_continuousLinearEquiv_ne_zero A)) _
  -- the normalized function `w = c v ∘ T⁻¹`
  have hw : DetHessianGE ((fun x => A x + b) '' S) (fun X => c * v (A.symm (X - b))) lam :=
    (hGE.affine_image_normalized (NeZero.ne n) A b 0 0).congr fun X _ => by simp [hc_def]
  -- its dilation `W x = w (x / 2)`
  have hW := hw.dilation (R := 1 / 2) (c := 1) (by norm_num) one_pos
  have hhalf : ∀ x ∈ closedBall (0 : E n) 1, ((1 / 2 : ℝ) • x) ∈ ball (0 : E n) 1 := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_ball_zero_iff, norm_smul]
    norm_num
    linarith
  have hball : ball (0 : E n) 1 ⊆ (1 / 2 : ℝ)⁻¹ • ((fun x => A x + b) '' S) := by
    intro x hx
    rw [mem_smul_set_iff_inv_smul_mem₀ (show (1 / 2 : ℝ)⁻¹ ≠ 0 by norm_num), inv_inv]
    exact hB (hhalf x (ball_subset_closedBall hx))
  have hmaps : MapsTo (fun x : E n => A.symm ((1 / 2 : ℝ) • x - b)) (closedBall 0 1) S := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hB (hhalf x hx)
    simp only at hyx ⊢
    rw [← hyx]
    simpa using hy
  have hcont : ContinuousOn (fun x : E n => 1 * (c * v (A.symm ((1 / 2 : ℝ) • x - b))))
      (closedBall 0 1) :=
    continuousOn_const.mul (continuousOn_const.mul
      (hv.comp (by fun_prop : Continuous fun x : E n => A.symm ((1 / 2 : ℝ) • x - b)).continuousOn
        hmaps))
  have hbd : ∀ x ∈ sphere (0 : E n) 1, 1 * (c * v (A.symm ((1 / 2 : ℝ) • x - b))) ≤ 0 := by
    intro x hx
    have := hneg _ (hmaps (sphere_subset_closedBall hx))
    nlinarith
  have hlam' : 0 < lam * (1 ^ n * (1 / 2 : ℝ) ^ (2 * n)) := by positivity
  have key := le_neg_rpow_div_two_of_detHessianGE_ball hlam' hcont hbd
    (hW.mono isOpen_ball hball)
  -- the value at the centre
  have h0 := hlow _ (hmaps (mem_closedBall_self zero_le_one))
  simp only [smul_zero, zero_sub] at key h0
  -- `(λ / 4ⁿ)^{1/n} = λ^{1/n} / 4`
  have hpow : (lam * (1 ^ n * (1 / 2 : ℝ) ^ (2 * n))) ^ (1 / (n : ℝ)) =
      lam ^ (1 / (n : ℝ)) * (1 / 4) := by
    rw [one_pow, one_mul, pow_mul, Real.mul_rpow hlam.le (by positivity), one_div (n : ℝ),
      Real.pow_rpow_inv_natCast (by norm_num) (NeZero.ne n)]
    norm_num
  rw [hpow] at key
  nlinarith

/-- The volume step: if `T(K) ⊆ B̄ₙ` and `m ≤ |det A|^{2/n} h`, then
`|K| ≤ |B̄ₙ| (h / m)^{n/2}`. -/
theorem volume_le_of_det_mul_height [NeZero n] {K : Set (E n)} (A : (E n) ≃L[ℝ] (E n))
    (b : E n) (hK : (fun x => A x + b) '' K ⊆ closedBall 0 n) {m h : ℝ} (hm : 0 < m)
    (hh : 0 < h) (hdet : m ≤ |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) * h) :
    volume K ≤ volume (closedBall (0 : E n) n) * ENNReal.ofReal ((h / m) ^ ((n : ℝ) / 2)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  set d := |(A : (E n) →L[ℝ] (E n)).det| with hd
  have hd0 : 0 < d := abs_pos.2 (det_continuousLinearEquiv_ne_zero A)
  have hdc : d = (d ^ (2 / n : ℝ)) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_mul hd0.le, show (2 / n : ℝ) * (n / 2) = 1 by field_simp, Real.rpow_one]
  have hp : 0 < (n : ℝ) / 2 := by
    have : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
    positivity
  have hup : 1 ≤ d * (h / m) ^ ((n : ℝ) / 2) := by
    rw [hdc, ← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.one_le_rpow _ hp.le
    rw [← mul_div_assoc, le_div_iff₀ hm, one_mul]
    exact hdet
  have hS2 := measure_mono (μ := volume) hK
  rw [volume_affine_image A b K] at hS2
  calc volume K = 1 * volume K := (one_mul _).symm
    _ ≤ ENNReal.ofReal (d * (h / m) ^ ((n : ℝ) / 2)) * volume K :=
        mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal hup) _
    _ = ENNReal.ofReal d * volume K * ENNReal.ofReal ((h / m) ^ ((n : ℝ) / 2)) := by
        rw [ENNReal.ofReal_mul hd0.le]; ring
    _ ≤ volume (closedBall (0 : E n) n) * ENNReal.ofReal ((h / m) ^ ((n : ℝ) / 2)) :=
        mul_le_mul_left hS2 _

/-! ### Main results -/

/-- **Savin (4.4)**, viscosity form: for `u` convex on a bounded open convex `Ω` with
`det D²u ≥ λ > 0` in the viscosity sense, a section `S = {x ∈ Ω : u x < ⟪q, x⟫ + a}` on which
`u ≥ ⟪q, x⟫ + a - h` satisfies `|S̄| ≤ C(n, λ) h^{n/2}`. The section may touch `∂Ω`. -/
theorem volume_closure_sectionOf_le [NeZero n] {Ω : Set (E n)} {u : (E n) → ℝ} {q : E n}
    {a h lam : ℝ} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hu : ConvexOn ℝ Ω u)
    (hlam : 0 < lam) (hGE : DetHessianGE Ω u lam)
    (hlow : ∀ x ∈ sectionOf Ω u q a, ⟪q, x⟫ + a - h ≤ u x) :
    volume (closure (sectionOf Ω u q a)) ≤
      ENNReal.ofReal (volUpperConst n lam * h ^ ((n : ℝ) / 2)) := by
  set S := sectionOf Ω u q a with hS_def
  rcases S.eq_empty_or_nonempty with hSe | ⟨x₀, hx₀⟩
  · simp [hSe]
  have hh : 0 < h := by have := hlow x₀ hx₀; have := hx₀.2; linarith
  obtain ⟨hSo, hSc⟩ := sectionOf_isOpen_convex hΩo hu q a
  have hSΩ : S ⊆ Ω := fun _ hx => hx.1
  have hK : IsCompact (closure S) := (hΩb.subset hSΩ).isCompact_closure
  have hint : interior (closure S) = S := by
    rw [hSc.interior_closure_eq_interior_of_nonempty_interior (by rw [hSo.interior_eq]; exact
      ⟨x₀, hx₀⟩), hSo.interior_eq]
  obtain ⟨A, b, -, hB1, hBn⟩ :=
    exists_john_normalization hK hSc.closure (by rw [hint]; exact ⟨x₀, hx₀⟩)
  have hB1S : ball (0 : E n) 1 ⊆ (fun x => A x + b) '' S := by
    have := interior_maximal hB1 isOpen_ball
    rwa [← affine_image_interior, hint] at this
  -- `v = u - ℓ`
  have hGEv : DetHessianGE S (fun x => u x - (⟪q, x⟫ + a)) lam :=
    (hGE.sub_affine q a).mono hSo hSΩ
  have hv : ContinuousOn (fun x => u x - (⟪q, x⟫ + a)) S :=
    ((hu.continuousOn hΩo).mono hSΩ).sub (by fun_prop)
  have hdet := rpow_div_eight_le_det_mul_height hlam hGEv hv
    (fun x hx => by have := hx.2; change u x - (⟪q, x⟫ + a) < 0; linarith)
    (fun x hx => by have := hlow x hx; change -h ≤ u x - (⟪q, x⟫ + a); linarith) A b hB1S
  have hm : 0 < lam ^ (1 / (n : ℝ)) / 8 := by
    have := Real.rpow_pos_of_pos hlam (1 / (n : ℝ)); positivity
  refine (volume_le_of_det_mul_height A b hBn hm hh hdet).trans_eq ?_
  have hl : 0 < lam ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hlam _
  rw [volUpperConst, mul_assoc, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne, ← Real.mul_rpow (by positivity) hh.le]
  congr 3
  field_simp

/-- **Savin (4.4)** for sections in `Ω̄`: any `T ⊆ Ω̄` with `T ∩ Ω ⊆ S` satisfies
`|T| ≤ C(n, λ) h^{n/2}`, since `|∂Ω| = 0` for convex `Ω`. -/
theorem volume_le_of_inter_subset_sectionOf [NeZero n] {Ω : Set (E n)} {u : (E n) → ℝ}
    {q : E n} {a h lam : ℝ} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω)
    (hu : ConvexOn ℝ Ω u) (hlam : 0 < lam) (hGE : DetHessianGE Ω u lam)
    (hlow : ∀ x ∈ sectionOf Ω u q a, ⟪q, x⟫ + a - h ≤ u x) {T : Set (E n)}
    (hT : T ⊆ closure Ω) (hTS : T ∩ Ω ⊆ sectionOf Ω u q a) :
    volume T ≤ ENNReal.ofReal (volUpperConst n lam * h ^ ((n : ℝ) / 2)) := by
  have hsub : T ⊆ closure (sectionOf Ω u q a) ∪ frontier Ω := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl (subset_closure (hTS ⟨hx, hxΩ⟩))
    · exact Or.inr (by rw [hΩo.frontier_eq]; exact ⟨hT hx, hxΩ⟩)
  calc volume T ≤ volume (closure (sectionOf Ω u q a) ∪ frontier Ω) := measure_mono hsub
    _ ≤ volume (closure (sectionOf Ω u q a)) + volume (frontier Ω) := measure_union_le _ _
    _ = volume (closure (sectionOf Ω u q a)) := by rw [hΩc.addHaar_frontier volume, add_zero]
    _ ≤ _ := volume_closure_sectionOf_le hΩo hΩb hu hlam hGE hlow

/-- **Savin (4.4)** in the normalization (3.3) (`u ≥ 0`, tangent plane `0`): for every `T ⊆ Ω̄`
with `u < h` on `T ∩ Ω` (in particular `S_h = {x ∈ Ω̄ : u(x) < h}` for any boundary values),
`|T| ≤ C(n, λ) h^{n/2}`. -/
theorem volume_section_le_rpow [NeZero n] {Ω : Set (E n)} {u : (E n) → ℝ} {h lam : ℝ}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω) (hu : ConvexOn ℝ Ω u)
    (hlam : 0 < lam) (hGE : DetHessianGE Ω u lam) (hu0 : ∀ x ∈ Ω, 0 ≤ u x) {T : Set (E n)}
    (hT : T ⊆ closure Ω) (hTh : ∀ x ∈ T ∩ Ω, u x < h) :
    volume T ≤ ENNReal.ofReal (volUpperConst n lam * h ^ ((n : ℝ) / 2)) :=
  volume_le_of_inter_subset_sectionOf (q := 0) (a := h) hΩo hΩc hΩb hu hlam hGE
    (fun x hx => by simpa using hu0 x hx.1) hT
    (fun x hx => ⟨hx.2, by simpa using hTh x hx⟩)

/-- **Savin (4.4)**, existential form: `∃ C > 0` depending only on `n` and `λ`. -/
theorem exists_volume_section_le [NeZero n] {lam : ℝ} (hlam : 0 < lam) :
    ∃ C > 0, ∀ (Ω : Set (E n)) (u : (E n) → ℝ) (q : E n) (a h : ℝ), IsOpen Ω → Convex ℝ Ω →
      Bornology.IsBounded Ω → ConvexOn ℝ Ω u → DetHessianGE Ω u lam →
      (∀ x ∈ sectionOf Ω u q a, ⟪q, x⟫ + a - h ≤ u x) →
      ∀ T ⊆ closure Ω, T ∩ Ω ⊆ sectionOf Ω u q a →
        volume T ≤ ENNReal.ofReal (C * h ^ ((n : ℝ) / 2)) :=
  ⟨volUpperConst n lam, volUpperConst_pos hlam, fun _ _ _ _ _ hΩo hΩc hΩb hu hGE hlow _ hT hTS =>
    volume_le_of_inter_subset_sectionOf hΩo hΩc hΩb hu hlam hGE hlow hT hTS⟩

/-! ### Classical forms -/

/-- **Savin (4.4)**, classical form: as `volume_closure_sectionOf_le` for convex `C²` `u` with
`λ ≤ det D²u` pointwise (bridge B5). -/
theorem volume_le_of_inter_subset_sectionOf_of_le_det [NeZero n] {Ω : Set (E n)}
    {u : (E n) → ℝ} {q : E n} {a h lam : ℝ} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hΩb : Bornology.IsBounded Ω) (hu : ConvexOn ℝ Ω u) (hu2 : ContDiffOn ℝ 2 u Ω)
    (hlam : 0 < lam) (hdet : ∀ x ∈ Ω, lam ≤ (hessianMatrix u x).det)
    (hlow : ∀ x ∈ sectionOf Ω u q a, ⟪q, x⟫ + a - h ≤ u x) {T : Set (E n)}
    (hT : T ⊆ closure Ω) (hTS : T ∩ Ω ⊆ sectionOf Ω u q a) :
    volume T ≤ ENNReal.ofReal (volUpperConst n lam * h ^ ((n : ℝ) / 2)) :=
  volume_le_of_inter_subset_sectionOf hΩo hΩc hΩb hu hlam
    (Compat.detHessianGE_of_le_det_hessianMatrix hΩo hΩc hu hu2 hlam hdet) hlow hT hTS

/-- **Savin (4.4)** in the normalization (3.3), classical form. -/
theorem volume_section_le_rpow_of_le_det [NeZero n] {Ω : Set (E n)} {u : (E n) → ℝ}
    {h lam : ℝ} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω)
    (hu : ConvexOn ℝ Ω u) (hu2 : ContDiffOn ℝ 2 u Ω) (hlam : 0 < lam)
    (hdet : ∀ x ∈ Ω, lam ≤ (hessianMatrix u x).det) (hu0 : ∀ x ∈ Ω, 0 ≤ u x) {T : Set (E n)}
    (hT : T ⊆ closure Ω) (hTh : ∀ x ∈ T ∩ Ω, u x < h) :
    volume T ≤ ENNReal.ofReal (volUpperConst n lam * h ^ ((n : ℝ) / 2)) :=
  volume_section_le_rpow hΩo hΩc hΩb hu hlam
    (Compat.detHessianGE_of_le_det_hessianMatrix hΩo hΩc hu hu2 hlam hdet) hu0 hT hTh

end MongeAmpere.BoundaryViscosity

end
