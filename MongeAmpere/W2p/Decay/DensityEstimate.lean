/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.Decay.StoppingHeight
public import MongeAmpere.Section.NearUnitDensity.ModelNearMinimum
import MongeAmpere.Convex.AffineNormalization

/-!
# Lemma P: Steps 1–4 and the density estimate (iii)

Lemma P (`w2p:lem:P`), part (iii): `|S_{K₁ t̄}(x₀) ∩ A_{Mλ}| ≤ C_d δ₂(ε) |S_{t̄}(x₀)|`.

Notation of the proof: `S' = S_{K₁ t̄}(x₀)`, `S'' = S_{K K₁ t̄}(x₀)`, normalized by `T x = A x + b`
(`B₁ ⊆ T(S'') ⊆ Bₙ`), `ũ = secNormFun u x₀ (K K₁ t̄) A b`, `w = w_{T(S'')}`, `C̃` the contact set of
Lemma 6 for `(T(S''), ũ)`, and `G = T⁻¹(C̃ ∩ T(S'')_{ρ₂})` (`lemPG`).

Deviation (see `docs/ERRATA-AND-DEVIATIONS.md`, Lemma P): Steps 2–4 run for `x₁ ∈ G ∩ S'` only;
(iii) is unchanged.
Step 3 is proved here for every `x₁ ∈ S'` (it does not use `x₁ ∈ G`).

The proved inputs (F3)(ii) and (F7) enter Lemma 6, and (F7), (F8a), (F8b), (F8c), (F9) enter Lemma
M; they are explicit hypotheses, their public statements verbatim.

## Main results

* `lemP_step1` (`w2p:lemP:step1`), `lemP_step2` (`w2p:lemP:step2`), `lemP_step3`
  (`w2p:lemP:step3`), `lemP_step4` (`w2p:lemP:step4`).
* `volume_section_inter_setA_le_of_isModelFamily` and `exists_volume_section_inter_setA_le`
  (`w2p:lem:P`).
-/

@[expose] public section

namespace MongeAmpere

/-- The set `G = T⁻¹(C̃ ∩ Ω̃_{ρ₂})` of Lemma P, Step 1: `Ω̃ = T(S_s(x₀))`,
`ũ = secNormFun u x₀ s A b`,
`C̃ = {y ∈ Ω̃ | Γ(ũ - w/2)(y) = ũ(y) - w(y)/2}` the contact set of Lemma 6. -/
def lemPG {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | A x + b ∈
    {y ∈ (fun x => A x + b) '' sectionAt Ω u x₀ s |
        convexEnvelopeOnClosure ((fun x => A x + b) '' sectionAt Ω u x₀ s)
            (fun y => secNormFun u x₀ s A b y - w y / 2) y =
          secNormFun u x₀ s A b y - w y / 2} ∩
      {y ∈ (fun x => A x + b) '' sectionAt Ω u x₀ s |
        sectRho₂ n < Metric.infDist y (frontier ((fun x => A x + b) '' sectionAt Ω u x₀ s))}}

end MongeAmpere

end

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace NNReal ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### The heights in the proof of Lemma P -/

/-- The heights used in the proof of Lemma P: `0 < t̄`, `K₁ t̄ ≤ K K₁ t̄ ≤ h`, `t̄ < K K₁ t̄`,
`S_{K K₁ t̄}(x₀)` compactly contained. -/
theorem lemP_heights (hn : 2 ≤ n) (CP : ℝ → ℝ) {ρ' h : ℝ}
    (hh : IsSectionScale n ρ' h) {lam : ℝ} (hlam : 8 * n ^ 2 * cor3bK CP n ^ 3 / h ≤ lam)
    {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ} (hH : IsNearUnitSolution ε Ω u) {x₀ : E n}
    (hx₀ : x₀ ∈ setA Ω u lam ∩ {x ∈ Ω | ρ' < infDist x (frontier Ω)}) :
    0 < lam ∧ 0 < stopHeight Ω u lam x₀ ∧
      decayK₁ CP n * stopHeight Ω u lam x₀ ≤
        cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀ ∧
      stopHeight Ω u lam x₀ < cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀ ∧
      cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀ ≤ h := by
  have hK4 := four_le_cor3bK CP n
  have hh0 := hh.1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlam0 : 0 < lam := lt_of_lt_of_le (by have := cor3bK_pos CP n; positivity) hlam
  obtain ⟨ht0, ht1, ht2, -⟩ := stoppingHeight_bounds hn CP hh hlam hH hx₀
  set K := cor3bK CP n
  set tb := stopHeight Ω u lam x₀
  have hK₁ : decayK₁ CP n = 2 * K ^ 2 := rfl
  rw [hK₁]
  have hp : 0 < 2 * K ^ 2 * tb * (K - 1) := by
    have : (0 : ℝ) < K - 1 := by linarith
    positivity
  refine ⟨hlam0, ht0, by nlinarith, by nlinarith, ?_⟩
  have h1 : tb ≤ h / (2 * K ^ 3) := ht1.trans ht2
  rw [le_div_iff₀ (by positivity)] at h1
  nlinarith

/-! ### Step 1 -/

/-- **Lemma P, Step 1** (`w2p:lemP:step1`). In the situation of Lemma P, let
`S' = S_{K₁ t̄}(x₀)`, `S'' = S_{K K₁ t̄}(x₀)` normalized by `T x = A x + b` (`B₁ ⊆ T(S'') ⊆ Bₙ`),
`w` the model solution of `T(S'')` and `G = lemPG Ω u x₀ (K K₁ t̄) A b w`. Then
`|S' \ G| ≤ C_d δ₂(ε) |S_{t̄}(x₀)|`. Graph dependencies: `w2p:lem:N.d`, `w2p:lem:N.b`,
`w2p:lem:6` (with `ρ = ρ₂`; proved (F3)(ii), (F7) as `hF3`, `hF7`), `w2p:lem:P#stopping-height`. -/
theorem lemP_step1
    (hF3 : ∀ {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0},
      LipschitzWith L Φ → ∀ {F : Set (EuclideanSpace ℝ (Fin n))}, NullMeasurableSet F volume →
        NullMeasurableSet (Φ '' F) volume ∧
          volume (Φ '' F) ≤ ∫⁻ q in F, ENNReal.ofReal |(fderiv ℝ Φ q).det|)
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {ρ' h : ℝ}
    (hh : IsSectionScale n ρ' h) {lam : ℝ} (hlam : 8 * n ^ 2 * cor3bK CP n ^ 3 / h ≤ lam)
    {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ} (hH : IsNearUnitSolution ε Ω u) {x₀ : E n}
    (hx₀ : x₀ ∈ setA Ω u lam ∩ {x ∈ Ω | ρ' < infDist x (frontier Ω)})
    (A : (E n) ≃L[ℝ] (E n)) (b : E n)
    (hTB1 : ball 0 1 ⊆ (fun x => A x + b) ''
      sectionAt Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀))
    (hTBn : (fun x => A x + b) ''
      sectionAt Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀) ⊆ ball 0 n)
    {w : (E n) → ℝ} (hw : IsModelSolution ((fun x => A x + b) ''
      sectionAt Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀)) w) :
    volume (sectionAt Ω u x₀ (decayK₁ CP n * stopHeight Ω u lam x₀) \
        lemPG Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀) A b w) ≤
      ENNReal.ofReal (decayCd CP n * decayδ₂ CP n ε) *
        volume (sectionAt Ω u x₀ (stopHeight Ω u lam x₀)) := by
  have : NeZero n := ⟨by omega⟩
  have hS := hH.sectHyp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hlam0, ht0, hK₁s, htbs, hsh⟩ := lemP_heights hn CP hh hlam hH hx₀
  set K := cor3bK CP n with hKdef
  have hK4 : 4 ≤ K := four_le_cor3bK CP n
  set tb := stopHeight Ω u lam x₀ with htb
  set K₁ := decayK₁ CP n with hK₁def
  have hK₁0 : 0 < K₁ := decayK₁_pos CP n
  set s := K * K₁ * tb with hs
  have hs0 : 0 < s := by positivity
  have hx₀Ω : x₀ ∈ Ω := hx₀.1.1
  have hcl := (hh.2.2 Ω u ε hH x₀ hx₀.2 s hs0 hsh).2.1
  have hcltb := (hh.2.2 Ω u ε hH x₀ hx₀.2 tb ht0 (htbs.trans_le hsh).le).2.1
  obtain ⟨hH', hmin, hk1, hk2, -, -, hsec, -⟩ := lemP_normalize hn hS hx₀Ω hs0 hcl A b hTB1 hTBn
  set Ω' := (fun x => A x + b) '' sectionAt Ω u x₀ s with hΩ'
  set ũ := secNormFun u x₀ s A b with hũ
  set d := |(A : (E n) →L[ℝ] (E n)).det| with hd
  have hd0 : 0 < d := abs_pos.2 (det_continuousLinearEquiv_ne_zero A)
  set c := d ^ (2 / n : ℝ) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hd0 _
  have hS' := hH'.sectHyp
  have hwb : HasModelHessianBound CP Ω' w :=
    ((hCP.2 Ω' hS'.isOpen hS'.convex hS'.ball_subset hS'.subset_ball).2 w hw).1
  set P := {y ∈ Ω' | sectRho₂ n < infDist y (frontier Ω')} with hP
  set C := {y ∈ Ω' | convexEnvelopeOnClosure Ω' (fun y => ũ y - w y / 2) y = ũ y - w y / 2}
    with hC
  set δ := decayδ₂ CP n ε with hδ
  have hδ0 : 0 ≤ δ := by
    have := unifConvConst_pos (n := n) (hCP.1 (sectRho₂ n) (sectRho₂_pos n))
    rw [hδ]; unfold decayδ₂ lem6Const; positivity
  have hfin : ∀ Z ⊆ ball (0 : E n) n, volume Z < ⊤ := fun Z hZ =>
    (measure_mono hZ).trans_lt measure_ball_lt_top
  set Vn := (volume (ball (0 : E n) n)).toReal with hVn
  set V1 := (volume (ball (0 : E n) 1)).toReal with hV1
  -- Lemma 6 on `(Ω', ũ)` with `ρ = ρ₂`
  have h6 : (volume (P \ C)).toReal / (volume P).toReal ≤ δ :=
    (volume_diff_contact_div_le hF3 hF7 hH' hw hwb hCP.1).1 (sectRho₂ n) (sectRho₂_pos n)
      ((sectRho₂_le_quarter n).trans (by norm_num))
  have hPsub : P ⊆ ball 0 n := fun y hy => hS'.subset_ball hy.1
  have hPC : (volume (P \ C)).toReal ≤ δ * Vn := by
    have hmono : (volume (P \ C)).toReal ≤ (volume P).toReal :=
      ENNReal.toReal_mono (hfin P hPsub).ne (measure_mono sdiff_subset)
    have hPn : (volume P).toReal ≤ Vn := ENNReal.toReal_mono measure_ball_lt_top.ne
      (measure_mono hPsub)
    rcases (ENNReal.toReal_nonneg (a := volume P)).eq_or_lt with h0 | hpos
    · rw [← h0] at hmono
      exact hmono.trans (mul_nonneg hδ0 ENNReal.toReal_nonneg)
    · rw [div_le_iff₀ hpos] at h6
      exact h6.trans (mul_le_mul_of_nonneg_left hPn hδ0)
  -- `T(S' \ G) ⊆ P \ C`
  have hm1 := sectM₁_pos n
  have hTsub : (fun x => A x + b) '' (sectionAt Ω u x₀ (K₁ * tb) \
      lemPG Ω u x₀ s A b w) ⊆ P \ C := by
    rintro _ ⟨x, ⟨hxS', hxG⟩, rfl⟩
    have hy : A x + b ∈ (fun x => A x + b) '' sectionAt Ω u x₀ (K₁ * tb) :=
      mem_image_of_mem _ hxS'
    rw [hsec (K₁ * tb) (by positivity) hK₁s] at hy
    have hκ : c * s * (K₁ * tb) / s = c * s / K := by
      rw [hs]; field_simp
    have hle : ũ (A x + b) ≤ -sectM₁ n / 2 := by
      have h1 := hy.2
      rw [hκ] at h1
      have h2 : c * s / K ≤ c * s / 4 := div_le_div_of_nonneg_left (by positivity) (by norm_num)
        hK4
      linarith
    have hyP : A x + b ∈ P := ⟨hy.1, by
      have := hS'.two_mul_sectRho₂_lt hy.1 hle
      linarith [sectRho₂_pos n]⟩
    exact ⟨hyP, fun hyC => hxG ⟨hyC, hyP⟩⟩
  have hSG : sectionAt Ω u x₀ (K₁ * tb) \ lemPG Ω u x₀ s A b w ⊆ ball 0 n :=
    fun x hx => hS.subset_ball hx.1.1
  set X := (volume (sectionAt Ω u x₀ (K₁ * tb) \ lemPG Ω u x₀ s A b w)).toReal with hX
  set Y := (volume (sectionAt Ω u x₀ tb)).toReal with hY
  have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
  have hdX : d * X ≤ δ * Vn := by
    have h1 := measure_mono (μ := volume) hTsub
    rw [volume_affine_image] at h1
    have h2 := ENNReal.toReal_mono (hfin _ (sdiff_subset.trans hPsub)).ne h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hd0.le] at h2
    exact h2.trans hPC
  -- `1 ≤ d (s/m₁)^{n/2}`
  have hup : 1 ≤ d * (s / sectM₁ n) ^ ((n : ℝ) / 2) := by
    have hdc : d = c ^ ((n : ℝ) / 2) := by
      rw [hc, ← Real.rpow_mul hd0.le, show (2 / n : ℝ) * (n / 2) = 1 by field_simp,
        Real.rpow_one]
    rw [hdc, ← Real.mul_rpow hc0.le (by positivity)]
    apply Real.one_le_rpow _ (by positivity)
    rw [← mul_div_assoc, le_div_iff₀ hm1, one_mul]
    exact hk1
  have hVnV1 : Vn = (n : ℝ) ^ n * V1 := by
    rw [hVn, hV1, Measure.addHaar_ball volume 0 hn0.le, Measure.addHaar_ball volume 0 one_pos.le,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), one_pow, one_mul]
  have hm2 : 0 < sectM₂ n := sectM₂_pos (by omega)
  have hY : V1 * (tb / sectM₂ n) ^ ((n : ℝ) / 2) ≤ Y := by
    have h1 := volume_sectionAt_ge hn hS hx₀Ω ht0 hcltb
    have h2 := ENNReal.toReal_mono
      (hfin _ fun x (hx : x ∈ sectionAt Ω u x₀ tb) => hS.subset_ball hx.1).ne h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h2
  have hsplit : (s / sectM₁ n) ^ ((n : ℝ) / 2) =
      (K * K₁ * sectM₂ n / sectM₁ n) ^ ((n : ℝ) / 2) * (tb / sectM₂ n) ^ ((n : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [hs]; field_simp
  have hCd : decayCd CP n = (n : ℝ) ^ n * (K * K₁ * sectM₂ n / sectM₁ n) ^ ((n : ℝ) / 2) := rfl
  have hreal : X ≤ decayCd CP n * δ * Y := by
    have hq0 : 0 ≤ (s / sectM₁ n) ^ ((n : ℝ) / 2) := by positivity
    calc X ≤ X * (d * (s / sectM₁ n) ^ ((n : ℝ) / 2)) := le_mul_of_one_le_right hX0 hup
      _ = (d * X) * (s / sectM₁ n) ^ ((n : ℝ) / 2) := by ring
      _ ≤ (δ * Vn) * (s / sectM₁ n) ^ ((n : ℝ) / 2) := mul_le_mul_of_nonneg_right hdX hq0
      _ = decayCd CP n * δ * (V1 * (tb / sectM₂ n) ^ ((n : ℝ) / 2)) := by
        rw [hVnV1, hsplit, hCd]; ring
      _ ≤ decayCd CP n * δ * Y := by
        have : 0 ≤ decayCd CP n := by rw [hCd]; positivity
        exact mul_le_mul_of_nonneg_left hY (by positivity)
  have hCd0 : 0 ≤ decayCd CP n * δ := by
    have : 0 ≤ decayCd CP n := by rw [hCd]; positivity
    positivity
  have hYfin : volume (sectionAt Ω u x₀ tb) < ⊤ :=
    hfin _ fun x (hx : x ∈ sectionAt Ω u x₀ tb) => hS.subset_ball hx.1
  rw [← ENNReal.ofReal_toReal (hfin _ hSG).ne, ← ENNReal.ofReal_toReal hYfin.ne,
    ← ENNReal.ofReal_mul hCd0]
  exact ENNReal.ofReal_le_ofReal hreal

/-! ### Step 2 -/

/-- **Lemma P, Step 2** (`w2p:lemP:step2`). In the situation of Step 1, for `x₁ ∈ G` and
`x ∈ S'' = S_{K K₁ t̄}(x₀)`, `|x - x₁|² ≤ m₂ N₂ λ (u - ℓ_{x₁})(x)`. Graph dependencies:
`w2p:cor:1#differentiable` (on `(T(S''), ũ)` at `T x₁`, `ρ = ρ₂`), `w2p:lem:N.d` (tangent
functions, `c_A ≤ m₂/(K K₁ t̄)`, `‖A⁻¹‖ ≤ diam S''/2`), `w2p:lem:P#stopping-height` (part (i)). -/
theorem lemP_step2 (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {ρ' h : ℝ}
    (hh : IsSectionScale n ρ' h) {lam : ℝ} (hlam : 8 * n ^ 2 * cor3bK CP n ^ 3 / h ≤ lam)
    {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ} (hH : IsNearUnitSolution ε Ω u) {x₀ : E n}
    (hx₀ : x₀ ∈ setA Ω u lam ∩ {x ∈ Ω | ρ' < infDist x (frontier Ω)})
    (A : (E n) ≃L[ℝ] (E n)) (b : E n)
    (hTB1 : ball 0 1 ⊆ (fun x => A x + b) ''
      sectionAt Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀))
    (hTBn : (fun x => A x + b) ''
      sectionAt Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀) ⊆ ball 0 n)
    {w : (E n) → ℝ} (hw : IsModelSolution ((fun x => A x + b) ''
      sectionAt Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀)) w) :
    ∀ x₁ ∈ lemPG Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀) A b w,
      ∀ x ∈ sectionAt Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀),
        ‖x - x₁‖ ^ 2 ≤
          sectM₂ n * decayN₂ CP n * lam * (u x - (u x₁ + ⟪gradient u x₁, x - x₁⟫)) := by
  have : NeZero n := ⟨by omega⟩
  have hS := hH.sectHyp
  obtain ⟨hlam0, ht0, -, htbs, hsh⟩ := lemP_heights hn CP hh hlam hH hx₀
  obtain ⟨-, -, -, -, hRt, -⟩ := stoppingHeight_bounds hn CP hh hlam hH hx₀
  set s := cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀ with hs
  have hs0 : 0 < s := ht0.trans htbs
  have hx₀Ω : x₀ ∈ Ω := hx₀.1.1
  have hcl := (hh.2.2 Ω u ε hH x₀ hx₀.2 s hs0 hsh).2.1
  obtain ⟨hH', -, -, hk2, -, hj, -, htan⟩ := lemP_normalize hn hS hx₀Ω hs0 hcl A b hTB1 hTBn
  set Ω' := (fun x => A x + b) '' sectionAt Ω u x₀ s with hΩ'
  set ũ := secNormFun u x₀ s A b with hũ
  set c := |(A : (E n) →L[ℝ] (E n)).det| ^ (2 / n : ℝ) with hc
  have hS' := hH'.sectHyp
  have hwb : HasModelHessianBound CP Ω' w :=
    ((hCP.2 Ω' hS'.isOpen hS'.convex hS'.ball_subset hS'.subset_ball).2 w hw).1
  have hρ₂ := sectRho₂_pos n
  set N := decayN₂ CP n with hN
  have hN0 : 0 < N := by
    have := unifConvConst_pos (n := n) (hCP.1 (sectRho₂ n / 2) (by positivity))
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [hN]; unfold decayN₂ cor1Const; positivity
  intro x₁ hx₁ x hx
  -- `x₁ ∈ S''`
  have hx₁S : x₁ ∈ sectionAt Ω u x₀ s := by
    obtain ⟨x', hx', hxe⟩ := hx₁.1.1
    have : x' = x₁ := A.injective (add_right_cancel hxe)
    rwa [← this]
  have hd : DifferentiableAt ℝ ũ (A x₁ + b) := hS'.differentiableAt hn hx₁.1.1
  have hcor := gradient_support_add_norm_sq_le_of_mem_contact hH' hw hwb hCP.1 hρ₂
    ((sectRho₂_le_quarter n).trans (by norm_num)) hx₁ hd (A x + b)
    (subset_closure (mem_image_of_mem _ hx))
  have htx := htan x₁ hx₁S (A x + b) (mem_image_of_mem _ hx)
  have hAx : A.symm (A x + b - b) = x := by simp
  rw [hAx] at htx
  have hv : A x + b - (A x₁ + b) = A (x - x₁) := by rw [map_sub]; abel
  rw [hv] at hcor htx
  have hNeq : cor1Const CP n (sectRho₂ n) = N := rfl
  rw [hNeq] at hcor
  set L := u x - (u x₁ + ⟪gradient u x₁, x - x₁⟫) with hL
  have hL0 : 0 ≤ L := by have := hS.supp hn hx₁S.1 hx.1; rw [hL]; linarith
  have e1 : ‖A (x - x₁)‖ ^ 2 ≤ N * (c * L) := by
    have : ‖A (x - x₁)‖ ^ 2 / N ≤ c * L := by
      rw [← htx]; linarith
    rwa [div_le_iff₀ hN0, mul_comm] at this
  -- `‖A⁻¹‖² ≤ λ s`
  have hb := hS.sectionAt_isBounded x₀ s
  have hR0 := sectionRadius_nonneg' hx₀Ω hs0 hb
  have hdiam : Metric.diam (sectionAt Ω u x₀ s) / 2 ≤ sectionRadius Ω u x₀ s := by
    have : Metric.diam (sectionAt Ω u x₀ s) ≤ 2 * sectionRadius Ω u x₀ s :=
      Metric.diam_le_of_forall_dist_le (by positivity) fun y hy z hz => by
        rw [dist_eq_norm]; exact norm_sub_le_two_mul_sectionRadius hb hy hz
    linarith
  have e2 : ‖(A.symm : (E n) →L[ℝ] (E n))‖ ^ 2 ≤ lam * s :=
    (pow_le_pow_left₀ (norm_nonneg _) (hj.trans hdiam) 2).trans (hRt s htbs)
  have e3 : ‖x - x₁‖ ≤ ‖(A.symm : (E n) →L[ℝ] (E n))‖ * ‖A (x - x₁)‖ := by
    have := (A.symm : (E n) →L[ℝ] (E n)).le_opNorm (A (x - x₁))
    simpa using this
  have e4 : ‖x - x₁‖ ^ 2 ≤ ‖(A.symm : (E n) →L[ℝ] (E n))‖ ^ 2 * ‖A (x - x₁)‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) e3 2
  have hc0 : 0 ≤ c := by positivity
  calc ‖x - x₁‖ ^ 2 ≤ ‖(A.symm : (E n) →L[ℝ] (E n))‖ ^ 2 * ‖A (x - x₁)‖ ^ 2 := e4
    _ ≤ (lam * s) * (N * (c * L)) := mul_le_mul e2 e1 (by positivity) (by positivity)
    _ = lam * N * L * (c * s) := by ring
    _ ≤ lam * N * L * sectM₂ n := mul_le_mul_of_nonneg_left hk2 (by positivity)
    _ = sectM₂ n * N * lam * L := by ring

/-! ### Step 3 -/

/-- **Lemma P, Step 3** (`w2p:lemP:step3`). In the situation of Lemma P, for
`x₁ ∈ S' = S_{K₁ t̄}(x₀)` (in particular for `x₁ ∈ G ∩ S'`, deviation W-P2) and
`x ∈ Ω \ S''`, `S'' = S_{K K₁ t̄}(x₀)`: `|x - x₁|² ≤ 8Kλ (u - ℓ_{x₁})(x)`. Graph dependencies:
`w2p:lem:N.a` (strict convexity), `w2p:cor:3b` (first inclusion at `x₀`, height `τ`),
`w2p:lem:N.c` (through `IsSectionScale`), `w2p:lem:P#stopping-height` (part (i)). -/
theorem lemP_step3 (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {ρ' h : ℝ}
    (hh : IsSectionScale n ρ' h) {lam : ℝ} (hlam : 8 * n ^ 2 * cor3bK CP n ^ 3 / h ≤ lam)
    {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ} (hH : IsNearUnitSolution ε Ω u) (hε : ε ≤ cor3bε₁ CP n)
    {x₀ : E n} (hx₀ : x₀ ∈ setA Ω u lam ∩ {x ∈ Ω | ρ' < infDist x (frontier Ω)}) :
    ∀ x₁ ∈ sectionAt Ω u x₀ (decayK₁ CP n * stopHeight Ω u lam x₀),
      ∀ x ∈ Ω \ sectionAt Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀),
        ‖x - x₁‖ ^ 2 ≤ 8 * cor3bK CP n * lam * (u x - (u x₁ + ⟪gradient u x₁, x - x₁⟫)) := by
  have : NeZero n := ⟨by omega⟩
  have hS := hH.sectHyp
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hlam0, ht0, hK₁s, htbs, hsh⟩ := lemP_heights hn CP hh hlam hH hx₀
  obtain ⟨-, -, -, -, hRt, -⟩ := stoppingHeight_bounds hn CP hh hlam hH hx₀
  set K := cor3bK CP n with hKdef
  have hK4 : 4 ≤ K := four_le_cor3bK CP n
  set tb := stopHeight Ω u lam x₀ with htb
  set K₁ := decayK₁ CP n with hK₁def
  have hK₁0 : 0 < K₁ := decayK₁_pos CP n
  have hx₀Ω : x₀ ∈ Ω := hx₀.1.1
  intro x₁ hx₁ x hx
  have hx₁Ω : x₁ ∈ Ω := hx₁.1
  set s := u x - (u x₁ + ⟪gradient u x₁, x - x₁⟫) with hsdef
  have hs0 : 0 ≤ s := by have := hS.supp hn hx₁Ω hx.1; rw [hsdef]; linarith
  -- `s > 0` by strict convexity
  have hspos : 0 < s := by
    rcases hs0.eq_or_lt with h0 | h0
    · exfalso
      have hsc := (hS.lemN_a hn).1 x₁ hx₁Ω (gradient u x₁)
        (isSupportingAt_gradient_of_convexOn hS.convexOn hx₁Ω (hS.differentiableAt hn hx₁Ω))
      have hmem : x ∈ {y ∈ Ω | u y = u x₁ + ⟪gradient u x₁, y - x₁⟫_ℝ} := ⟨hx.1, by linarith⟩
      rw [hsc] at hmem
      rw [mem_singleton_iff.1 hmem] at hx
      exact hx.2 (sectionAt_mono hK₁s hx₁)
    · exact h0
  set τ := max (2 * s) (K₁ * tb) with hτ
  have hτ0 : 0 < τ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hxτ : x ∈ sectionAt Ω u x₁ τ := ⟨hx.1, by
    have := le_max_left (2 * s) (K₁ * tb); linarith⟩
  have hx₁τ : x₁ ∈ sectionAt Ω u x₀ τ := sectionAt_mono (le_max_right _ _) hx₁
  have hb := hS.sectionAt_isBounded x₀
  by_cases hKτ : K * τ ≤ h
  · have hclK := (hh.2.2 Ω u ε hH x₀ hx₀.2 (K * τ) (by positivity) hKτ).2.1
    have hsub := ((sections_engulf_of_isModelFamily hn hCP hS hε).1 x₀ hx₀Ω τ hτ0 hclK x₁ hx₁τ).1
    have hxK := hsub hxτ
    have hτgt : K₁ * tb < τ := by
      by_contra hle
      push Not at hle
      exact hx.2 (sectionAt_mono (by nlinarith) hxK)
    have hτeq : τ = 2 * s := by
      rcases le_total (2 * s) (K₁ * tb) with h1 | h1
      · rw [hτ, max_eq_right h1] at hτgt; exact absurd hτgt (lt_irrefl _)
      · rw [hτ, max_eq_left h1]
    have hKτtb : tb < K * τ := by nlinarith
    have hx₁K : x₁ ∈ sectionAt Ω u x₀ (K * τ) := sectionAt_mono (by nlinarith) hx₁τ
    have h1 := norm_sub_le_two_mul_sectionRadius (hb (K * τ)) hxK hx₁K
    have h2 := hRt (K * τ) hKτtb
    have hR0 := sectionRadius_nonneg' hx₀Ω (by positivity : 0 < K * τ) (hb (K * τ))
    have h3 : ‖x - x₁‖ ^ 2 ≤ (2 * sectionRadius Ω u x₀ (K * τ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [hτeq] at h2 h3
    nlinarith
  · push Not at hKτ
    have hτeq : τ = 2 * s := by
      rcases le_total (2 * s) (K₁ * tb) with h1 | h1
      · rw [hτ, max_eq_right h1] at hKτ; linarith
      · rw [hτ, max_eq_left h1]
    rw [hτeq] at hKτ
    have h1 := hS.norm_sub_lt hx.1 hx₁Ω
    have h2 : ‖x - x₁‖ ^ 2 ≤ 4 * n ^ 2 := by nlinarith [norm_nonneg (x - x₁)]
    have hh0 := hh.1
    have hlamh : (n : ℝ) ^ 2 ≤ lam * h := by
      rw [div_le_iff₀ hh0] at hlam
      have hK3 : (1 : ℝ) ≤ 8 * K ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hK4 3
        norm_num at this; linarith
      have : (n : ℝ) ^ 2 ≤ 8 * n ^ 2 * K ^ 3 := by
        nlinarith [mul_le_mul_of_nonneg_left hK3 (sq_nonneg (n : ℝ))]
      linarith
    nlinarith [mul_pos hlam0 (sub_pos.2 hKτ)]

/-! ### Step 4 and Lemma P -/

/-- **Lemma P, Step 4** (`w2p:lemP:step4`). In the situation of Step 1 (with `ε ≤ ε₁`),
`G ∩ S' ⊆ D_{Mλ}` (deviation W-P2: the source states `G ⊆ D_{Mλ}`), hence
`S' ∩ A_{Mλ} ⊆ S' \ G` and `|S_{K₁ t̄}(x₀) ∩ A_{Mλ}| ≤ C_d δ₂(ε) |S_{t̄}(x₀)|`. Graph dependencies:
`w2p:lemP:step2`, `w2p:lemP:step3`, `w2p:lemP:step1`, `w2p:def:D`. -/
theorem lemP_step4
    (hF3 : ∀ {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0},
      LipschitzWith L Φ → ∀ {F : Set (EuclideanSpace ℝ (Fin n))}, NullMeasurableSet F volume →
        NullMeasurableSet (Φ '' F) volume ∧
          volume (Φ '' F) ≤ ∫⁻ q in F, ENNReal.ofReal |(fderiv ℝ Φ q).det|)
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {ρ' h : ℝ}
    (hh : IsSectionScale n ρ' h) {lam : ℝ} (hlam : 8 * n ^ 2 * cor3bK CP n ^ 3 / h ≤ lam)
    {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ} (hH : IsNearUnitSolution ε Ω u) (hε : ε ≤ cor3bε₁ CP n)
    {x₀ : E n} (hx₀ : x₀ ∈ setA Ω u lam ∩ {x ∈ Ω | ρ' < infDist x (frontier Ω)})
    (A : (E n) ≃L[ℝ] (E n)) (b : E n)
    (hTB1 : ball 0 1 ⊆ (fun x => A x + b) ''
      sectionAt Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀))
    (hTBn : (fun x => A x + b) ''
      sectionAt Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀) ⊆ ball 0 n)
    {w : (E n) → ℝ} (hw : IsModelSolution ((fun x => A x + b) ''
      sectionAt Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀)) w) :
    lemPG Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀) A b w ∩
        sectionAt Ω u x₀ (decayK₁ CP n * stopHeight Ω u lam x₀) ⊆
      setD Ω u (decayM CP n * lam) ∧
    sectionAt Ω u x₀ (decayK₁ CP n * stopHeight Ω u lam x₀) ∩ setA Ω u (decayM CP n * lam) ⊆
      sectionAt Ω u x₀ (decayK₁ CP n * stopHeight Ω u lam x₀) \
        lemPG Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀) A b w ∧
    volume (sectionAt Ω u x₀ (decayK₁ CP n * stopHeight Ω u lam x₀) ∩
        setA Ω u (decayM CP n * lam)) ≤
      ENNReal.ofReal (decayCd CP n * decayδ₂ CP n ε) *
        volume (sectionAt Ω u x₀ (stopHeight Ω u lam x₀)) := by
  have hS := hH.sectHyp
  obtain ⟨hlam0, -, -, -, -⟩ := lemP_heights hn CP hh hlam hH hx₀
  have h2 := lemP_step2 hn hCP hh hlam hH hx₀ A b hTB1 hTBn hw
  have h3 := lemP_step3 hn hCP hh hlam hH hε hx₀
  have hM0 := decayM_pos CP n
  have hsub : lemPG Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀) A b w ∩
      sectionAt Ω u x₀ (decayK₁ CP n * stopHeight Ω u lam x₀) ⊆
      setD Ω u (decayM CP n * lam) := by
    rintro x₁ ⟨hx₁G, hx₁S⟩
    refine ⟨hx₁S.1, fun x hx => ?_⟩
    set L := u x - (u x₁ + ⟪gradient u x₁, x - x₁⟫) with hL
    have hL0 : 0 ≤ L := by have := hS.supp hH.1 hx₁S.1 hx; rw [hL]; linarith
    have key : ‖x - x₁‖ ^ 2 ≤ decayM CP n * lam * L := by
      by_cases hxS : x ∈ sectionAt Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀)
      · refine (h2 x₁ hx₁G x hxS).trans ?_
        have : sectM₂ n * decayN₂ CP n ≤ decayM CP n := le_max_left _ _
        have := mul_le_mul_of_nonneg_right this (mul_nonneg hlam0.le hL0)
        linarith
      · refine (h3 x₁ hx₁S x ⟨hx, hxS⟩).trans ?_
        have := mul_le_mul_of_nonneg_right (eight_mul_le_decayM CP n)
          (mul_nonneg hlam0.le hL0)
        linarith
    have : ‖x - x₁‖ ^ 2 / (decayM CP n * lam) ≤ L := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [hL] at this
    linarith
  have hsub2 : sectionAt Ω u x₀ (decayK₁ CP n * stopHeight Ω u lam x₀) ∩
      setA Ω u (decayM CP n * lam) ⊆
      sectionAt Ω u x₀ (decayK₁ CP n * stopHeight Ω u lam x₀) \
        lemPG Ω u x₀ (cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀) A b w :=
    fun x hx => ⟨hx.1, fun hxG => hx.2.2 (hsub ⟨hxG, hx.1⟩)⟩
  exact ⟨hsub, hsub2, (measure_mono hsub2).trans
    (lemP_step1 hF3 hF7 hn hCP hh hlam hH hx₀ A b hTB1 hTBn hw)⟩


/-- **Lemma P** (`w2p:lem:P`) for a constant `C_P` satisfying the conclusion of Lemma M (with
`K = cor3bK CP n`, `ε₁ = cor3bε₁ CP n`, `K₁`, `M`, `C_d`, `δ₂(ε)` defined from it). Let
`ρ' ∈ (0, 1/2]`, `h = h_{ρ'}` (any `h` with `IsSectionScale n ρ' h`), `λ ≥ λ_P = 8n²K³/h`, let
`(Ω, u)` satisfy `(H_ε)` with `ε ≤ ε₁`, `x₀ ∈ A_λ ∩ Ω_{ρ'}` and `t̄ = stopHeight Ω u λ x₀`. Then
`0 < t̄ ≤ 4n²/λ ≤ h/(2K³)`; (i) `R_{t̄}² ≥ λ t̄`, `R_t² ≤ λ t` for `t > t̄`;
(ii) `S_{t̄}(x₀) ⊆ A_{λ/(8K)}`; (iii) `|S_{K₁ t̄}(x₀) ∩ A_{Mλ}| ≤ C_d δ₂(ε) |S_{t̄}(x₀)|`.
`hF3`, `hF7` are the proved (F3)(ii), (F7), verbatim. Graph dependencies:
`w2p:lem:P#stopping-height`, `w2p:lem:P#part-ii`, `w2p:lemP:step4`. -/
theorem volume_section_inter_setA_le_of_isModelFamily
    (hF3 : ∀ {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0},
      LipschitzWith L Φ → ∀ {F : Set (EuclideanSpace ℝ (Fin n))}, NullMeasurableSet F volume →
        NullMeasurableSet (Φ '' F) volume ∧
          volume (Φ '' F) ≤ ∫⁻ q in F, ENNReal.ofReal |(fderiv ℝ Φ q).det|)
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {ρ' h : ℝ}
    (hh : IsSectionScale n ρ' h) {lam : ℝ} (hlam : 8 * n ^ 2 * cor3bK CP n ^ 3 / h ≤ lam)
    {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ} (hH : IsNearUnitSolution ε Ω u) (hε : ε ≤ cor3bε₁ CP n)
    {x₀ : E n} (hx₀ : x₀ ∈ setA Ω u lam ∩ {x ∈ Ω | ρ' < infDist x (frontier Ω)}) :
    0 < stopHeight Ω u lam x₀ ∧ stopHeight Ω u lam x₀ ≤ 4 * n ^ 2 / lam ∧
      4 * n ^ 2 / lam ≤ h / (2 * cor3bK CP n ^ 3) ∧
      (lam * stopHeight Ω u lam x₀ ≤ sectionRadius Ω u x₀ (stopHeight Ω u lam x₀) ^ 2 ∧
        ∀ t : ℝ, stopHeight Ω u lam x₀ < t → sectionRadius Ω u x₀ t ^ 2 ≤ lam * t) ∧
      sectionAt Ω u x₀ (stopHeight Ω u lam x₀) ⊆ setA Ω u (lam / (8 * cor3bK CP n)) ∧
      volume (sectionAt Ω u x₀ (decayK₁ CP n * stopHeight Ω u lam x₀) ∩
          setA Ω u (decayM CP n * lam)) ≤
        ENNReal.ofReal (decayCd CP n * decayδ₂ CP n ε) *
          volume (sectionAt Ω u x₀ (stopHeight Ω u lam x₀)) := by
  have : NeZero n := ⟨by omega⟩
  have hS := hH.sectHyp
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := stoppingHeight_bounds hn CP hh hlam hH hx₀
  obtain ⟨-, ht0, -, htbs, hsh⟩ := lemP_heights hn CP hh hlam hH hx₀
  set s := cor3bK CP n * decayK₁ CP n * stopHeight Ω u lam x₀ with hs
  have hs0 : 0 < s := ht0.trans htbs
  have hx₀Ω : x₀ ∈ Ω := hx₀.1.1
  have hSeq := sectionAt_eq_sectionOf Ω u x₀ s
  obtain ⟨hSo, hSc⟩ := sectionOf_isOpen_convex hS.isOpen hS.convexOn (gradient u x₀)
    (u x₀ - ⟪gradient u x₀, x₀⟫_ℝ + s)
  rw [← hSeq] at hSo hSc
  obtain ⟨A, b, -, hB1, hBn⟩ := exists_normalization_of_isOpen hSo hSc
    (hS.sectionAt_isBounded x₀ s) ⟨x₀, mem_sectionAt_self hx₀Ω hs0⟩
  have hcl := (hh.2.2 Ω u ε hH x₀ hx₀.2 s hs0 hsh).2.1
  have hS' := (lemP_normalize hn hS hx₀Ω hs0 hcl A b hB1 hBn).1.sectHyp
  obtain ⟨w, hw⟩ := (hCP.2 _ hS'.isOpen hS'.convex hS'.ball_subset hS'.subset_ball).1
  exact ⟨h1, h2, h3, ⟨h4, h5⟩, section_stoppingHeight_subset_setA hn hCP hh hlam hH hε hx₀,
    (lemP_step4 hF3 hF7 hn hCP hh hlam hH hε hx₀ A b hB1 hBn hw).2.2⟩

/-- **Lemma P** (`w2p:lem:P`). Let `n ≥ 2`. There is the constant `C_P` of Lemma M (with
`K = cor3bK CP n`, `ε₁ = cor3bε₁ CP n`, `K₁ = 2K²`, `N₂`, `M = max {m₂N₂, 8K}`, `M₁ = 8KM`,
`C_d = n^n (K K₁ m₂/m₁)^{n/2}`, `δ₂(ε) = C₆(n, ρ₂) ε^{1/2}` defined from it) such that: for
`ρ' ∈ (0, 1/2]`, `h = h_{ρ'}` (any `h` with the property `IsSectionScale n ρ' h` of Lemma N (c)),
`λ ≥ λ_P(n, ρ') = 8n²K³/h`, `(Ω, u)` satisfying `(H_ε)` with `ε ≤ ε₁`, `x₀ ∈ A_λ ∩ Ω_{ρ'}` and
`t̄ = sup {t > 0 : R_t(x₀)² > λ t}`: `0 < t̄ ≤ 4n²/λ ≤ h/(2K³)`; (i) `R_{t̄}(x₀)² ≥ λ t̄` and
`R_t(x₀)² ≤ λ t` for `t > t̄`; (ii) `S_{t̄}(x₀) ⊆ A_{λ/(8K)}`; (iii)
`|S_{K₁ t̄}(x₀) ∩ A_{Mλ}| ≤ C_d δ₂(ε) |S_{t̄}(x₀)|`. The proved inputs (F3)(ii), (F7), (F8a), (F8b),
(F8c), (F9) are explicit hypotheses, verbatim. Graph dependencies: `w2p:lem:P#stopping-height`,
`w2p:lem:P#part-ii`, `w2p:lemP:step4`. -/
theorem exists_volume_section_inter_setA_le
    (hF3 : ∀ {n : ℕ} {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0},
      LipschitzWith L Φ → ∀ {F : Set (EuclideanSpace ℝ (Fin n))}, NullMeasurableSet F volume →
        NullMeasurableSet (Φ '' F) volume ∧
          volume (Φ '' F) ≤ ∫⁻ q in F, ENNReal.ofReal |(fderiv ℝ Φ q).det|)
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
    ∃ CP : ℝ → ℝ, IsModelFamily CP n ∧
      ∀ ρ' h : ℝ, 0 < ρ' → ρ' ≤ 1 / 2 → IsSectionScale n ρ' h →
      ∀ lam : ℝ, 8 * n ^ 2 * cor3bK CP n ^ 3 / h ≤ lam →
      ∀ (Ω : Set (E n)) (u : (E n) → ℝ) (ε : ℝ), IsNearUnitSolution ε Ω u → ε ≤ cor3bε₁ CP n →
      ∀ x₀ ∈ setA Ω u lam ∩ {x ∈ Ω | ρ' < infDist x (frontier Ω)},
    0 < stopHeight Ω u lam x₀ ∧ stopHeight Ω u lam x₀ ≤ 4 * n ^ 2 / lam ∧
      4 * n ^ 2 / lam ≤ h / (2 * cor3bK CP n ^ 3) ∧
      (lam * stopHeight Ω u lam x₀ ≤ sectionRadius Ω u x₀ (stopHeight Ω u lam x₀) ^ 2 ∧
        ∀ t : ℝ, stopHeight Ω u lam x₀ < t → sectionRadius Ω u x₀ t ^ 2 ≤ lam * t) ∧
      sectionAt Ω u x₀ (stopHeight Ω u lam x₀) ⊆ setA Ω u (lam / (8 * cor3bK CP n)) ∧
      volume (sectionAt Ω u x₀ (decayK₁ CP n * stopHeight Ω u lam x₀) ∩
          setA Ω u (decayM CP n * lam)) ≤
        ENNReal.ofReal (decayCd CP n * decayδ₂ CP n ε) *
          volume (sectionAt Ω u x₀ (stopHeight Ω u lam x₀)) := by
  obtain ⟨CP, hCP⟩ := exists_model_bounds hF7 hF8a hF8b hF8c hF9 hn
  exact ⟨CP, hCP, fun ρ' h _ _ hh lam hlam Ω u ε hH hε x₀ hx₀ =>
    volume_section_inter_setA_le_of_isModelFamily hF3 hF7 hn hCP hh hlam hH hε hx₀⟩

end MongeAmpere

end
