/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.W2p.Decay.MeasureDecayIteration

/-!
# The decay of `A_λ` (the fundamental lemma)

The decay lemma (`w2p:lem:decay`): for `ρ ∈ (0, 1/2]`, `h = h_{ρ/2}` and `λ₀ = λ₀(n, ρ)`,
`|A_{λ₀ M₁^k} ∩ Ω_ρ| ≤ |B_n| (C_d δ₂(ε))^k`; and given `p > 0`, if
`ε ≤ ε₃(n, p) = min {ε₁, (C_d C₆(n, ρ₂) M₁^p)^{-2}}`, then `|A_{λ₀ M₁^k} ∩ Ω_ρ| ≤ |B_n| M₁^{-pk}`
and `|A_λ ∩ Ω_ρ| ≤ |B_n| M₁^p λ₀^p λ^{-p}` for `λ ≥ λ₀`.

The proved inputs (F3)(ii), (F7) (Lemma 6) and (F8a), (F8b), (F8c), (F9) (Lemma M) are explicit
hypotheses, their public statements verbatim.

## Main results

* `volume_setA_le_rpow_neg` (`w2p:decay:step4`).
* `volume_setA_decay_of_isModelFamily`, `exists_volume_setA_decay` (`w2p:lem:decay`).
-/

@[expose] public section

namespace MongeAmpere

/-- `ε₃(n, p) = min {ε₁, (C_d C₆(n, ρ₂) M₁^p)^{-2}}` of the decay lemma. -/
noncomputable def decayε₃ (CP : ℝ → ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  min (cor3bε₁ CP n) (((decayCd CP n * lem6Const CP n (sectRho₂ n) * decayM₁ CP n ^ p) ^ 2)⁻¹)

end MongeAmpere

end

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace NNReal ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- **Decay lemma, Step 4** (`w2p:decay:step4`): the particular case. In the situation of the
decay lemma, given `p > 0`, if `ε ≤ ε₃(n, p)` then `C_d δ₂(ε) ≤ M₁^{-p}`, so
`|A_{λ₀ M₁^k} ∩ Ω_ρ| ≤ |B_n| M₁^{-pk}` for every `k`, and `|A_λ ∩ Ω_ρ| ≤ |B_n| M₁^p λ₀^p λ^{-p}`
for `λ ≥ λ₀`. Graph dependencies: `w2p:decay:step3`, `w2p:lem:D` (part (a)). -/
theorem volume_setA_le_rpow_neg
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
    (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {ρ h : ℝ}
    (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hh : IsSectionScale n (ρ / 2) h) {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (hH : IsNearUnitSolution ε Ω u) {p : ℝ} (hp : 0 < p)
    (hε : ε ≤ decayε₃ CP n p) :
    (∀ k : ℕ, volume (setA Ω u (decayLam₀ CP n h * decayM₁ CP n ^ k) ∩
        {x ∈ Ω | ρ < infDist x (frontier Ω)}) ≤
      volume (ball (0 : E n) n) * ENNReal.ofReal (decayM₁ CP n ^ (-(p * k)))) ∧
    ∀ lam : ℝ, decayLam₀ CP n h ≤ lam →
      volume (setA Ω u lam ∩ {x ∈ Ω | ρ < infDist x (frontier Ω)}) ≤
        volume (ball (0 : E n) n) *
          ENNReal.ofReal (decayM₁ CP n ^ p * decayLam₀ CP n h ^ p * lam ^ (-p)) := by
  have : NeZero n := ⟨by omega⟩
  have hε₁ : ε ≤ cor3bε₁ CP n := hε.trans (min_le_left _ _)
  have h3 := (volume_setA_succ_le hF3 hF7 hn hCP hρ hρ2 hh hH hε₁).2
  set M₁ := decayM₁ CP n with hM₁
  have hM₁1 : 1 < M₁ := one_lt_decayM₁ CP n
  have hM0 : 0 < M₁ := by linarith
  set c := decayCd CP n * decayδ₂ CP n ε with hc
  set C₆ := lem6Const CP n (sectRho₂ n) with hC₆
  have hC₆0 : 0 < C₆ := by
    have := unifConvConst_pos (n := n) (hCP.1 (sectRho₂ n) (sectRho₂_pos n))
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [hC₆]; unfold lem6Const; positivity
  have hCd0 : 0 < decayCd CP n := by
    have hK₁ := decayK₁_pos CP n
    have := cor3bK_pos CP n
    have : 0 < sectM₂ n := sectM₂_pos (by omega)
    have := sectM₁_pos n
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    unfold decayCd; positivity
  have hε0 : 0 < ε := hH.2.1
  -- `c ≤ M₁^{-p}`
  have hcM : c ≤ M₁ ^ (-p) := by
    set X := decayCd CP n * C₆ * M₁ ^ p with hX
    have hX0 : 0 < X := by positivity
    have h1 : ε ≤ (X ^ 2)⁻¹ := hε.trans (min_le_right _ _)
    have h2 : Real.sqrt ε ≤ X⁻¹ := by
      calc Real.sqrt ε ≤ Real.sqrt ((X ^ 2)⁻¹) := Real.sqrt_le_sqrt h1
        _ = X⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hX0.le]
    calc c = decayCd CP n * C₆ * Real.sqrt ε := by rw [hc]; unfold decayδ₂; ring
      _ ≤ decayCd CP n * C₆ * X⁻¹ := by gcongr
      _ = M₁ ^ (-p) := by
        rw [hX, Real.rpow_neg hM0.le]; field_simp
  have hc0 : 0 ≤ c := by rw [hc]; unfold decayδ₂; positivity
  have hpow : ∀ k : ℕ, c ^ k ≤ M₁ ^ (-(p * k)) := fun k => by
    calc c ^ k ≤ (M₁ ^ (-p)) ^ k := pow_le_pow_left₀ hc0 hcM k
      _ = M₁ ^ (-(p * k)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le]; congr 1; ring
  have hk : ∀ k : ℕ, volume (setA Ω u (decayLam₀ CP n h * M₁ ^ k) ∩
      {x ∈ Ω | ρ < infDist x (frontier Ω)}) ≤
      volume (ball (0 : E n) n) * ENNReal.ofReal (M₁ ^ (-(p * k))) := fun k =>
    (h3 k).trans (by gcongr; exact hpow k)
  refine ⟨hk, fun lam hlam => ?_⟩
  set l₀ := decayLam₀ CP n h with hl₀
  have hl₀1 : 1 ≤ l₀ := one_le_decayLam₀ CP n h
  have hl₀0 : 0 < l₀ := by linarith
  have hlam0 : 0 < lam := by linarith
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near (x := lam / l₀) (y := M₁)
    (by rw [le_div_iff₀ hl₀0, one_mul]; exact hlam) hM₁1
  have hΛk : l₀ * M₁ ^ k ≤ lam := by rw [le_div_iff₀ hl₀0] at hk1; linarith
  have hsub : setA Ω u lam ∩ {x ∈ Ω | ρ < infDist x (frontier Ω)} ⊆
      setA Ω u (l₀ * M₁ ^ k) ∩ {x ∈ Ω | ρ < infDist x (frontier Ω)} :=
    inter_subset_inter_left _ (setA_anti (by positivity) hΛk)
  refine (measure_mono hsub).trans ((hk k).trans ?_)
  gcongr
  -- `M₁^{-pk} ≤ M₁^p λ₀^p λ^{-p}`
  have hlt : lam < l₀ * M₁ ^ (k + 1) := by rw [div_lt_iff₀ hl₀0] at hk2; linarith
  have hlp : lam ^ p ≤ l₀ ^ p * M₁ ^ (p * (k + 1)) := by
    calc lam ^ p ≤ (l₀ * M₁ ^ (k + 1)) ^ p := Real.rpow_le_rpow hlam0.le hlt.le hp.le
      _ = l₀ ^ p * M₁ ^ (p * (k + 1)) := by
        rw [Real.mul_rpow hl₀0.le (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hM0.le]
        congr 2; push_cast; ring
  have hlp0 : 0 < lam ^ p := by positivity
  rw [Real.rpow_neg hlam0.le, ← div_eq_mul_inv, le_div_iff₀ hlp0]
  calc M₁ ^ (-(p * k)) * lam ^ p ≤ M₁ ^ (-(p * k)) * (l₀ ^ p * M₁ ^ (p * (k + 1))) := by
        gcongr
    _ = l₀ ^ p * (M₁ ^ (-(p * k)) * M₁ ^ (p * (k + 1))) := by ring
    _ = M₁ ^ p * l₀ ^ p := by
        rw [← Real.rpow_add hM0, show -(p * k) + p * (k + 1) = p by ring]; ring

/-- **The decay lemma** (`w2p:lem:decay`) for a constant `C_P` satisfying the conclusion of
Lemma M (`K`, `ε₁`, `M₁`, `C_d`, `δ₂(ε)`, `ε₃` defined from it). Let `ρ ∈ (0, 1/2]`,
`h = h_{ρ/2}` (any `h` with `IsSectionScale n (ρ/2) h`), `b = sectExpB n` (Lemma N (e)),
`λ₀ = decayLam₀ CP n h = max {1, 8n²K³/h, (4n²/h)(1 - M₁^{-b})^{-1/b}}`, and let `(Ω, u)`
satisfy `(H_ε)` with `ε ≤ ε₁`. Then for every `k ≥ 0`,
`|A_{λ₀ M₁^k} ∩ Ω_ρ| ≤ |B_n| (C_d δ₂(ε))^k`; and given `p > 0`, if `ε ≤ ε₃(n, p)`, then
`|A_{λ₀ M₁^k} ∩ Ω_ρ| ≤ |B_n| M₁^{-pk}` (`k ≥ 0`) and `|A_λ ∩ Ω_ρ| ≤ |B_n| M₁^p λ₀^p λ^{-p}`
(`λ ≥ λ₀`). `hF3`, `hF7` are the proved (F3)(ii), (F7), verbatim. Graph dependencies:
`w2p:decay:step3`, `w2p:decay:step4`. -/
theorem volume_setA_decay_of_isModelFamily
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
    (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {ρ h : ℝ}
    (hρ : 0 < ρ) (hρ2 : ρ ≤ 1 / 2) (hh : IsSectionScale n (ρ / 2) h) {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (hH : IsNearUnitSolution ε Ω u) (hε : ε ≤ cor3bε₁ CP n) :
    (∀ k : ℕ, volume (setA Ω u (decayLam₀ CP n h * decayM₁ CP n ^ k) ∩
        {x ∈ Ω | ρ < infDist x (frontier Ω)}) ≤
      volume (ball (0 : E n) n) * ENNReal.ofReal ((decayCd CP n * decayδ₂ CP n ε) ^ k)) ∧
    ∀ p : ℝ, 0 < p → ε ≤ decayε₃ CP n p →
      (∀ k : ℕ, volume (setA Ω u (decayLam₀ CP n h * decayM₁ CP n ^ k) ∩
          {x ∈ Ω | ρ < infDist x (frontier Ω)}) ≤
        volume (ball (0 : E n) n) * ENNReal.ofReal (decayM₁ CP n ^ (-(p * k)))) ∧
      ∀ lam : ℝ, decayLam₀ CP n h ≤ lam →
        volume (setA Ω u lam ∩ {x ∈ Ω | ρ < infDist x (frontier Ω)}) ≤
          volume (ball (0 : E n) n) *
            ENNReal.ofReal (decayM₁ CP n ^ p * decayLam₀ CP n h ^ p * lam ^ (-p)) :=
  ⟨(volume_setA_succ_le hF3 hF7 hn hCP hρ hρ2 hh hH hε).2, fun _ hp hε₃ =>
    volume_setA_le_rpow_neg hF3 hF7 hn hCP hρ hρ2 hh hH hp hε₃⟩

/-- **The decay lemma** (`w2p:lem:decay`). Let `n ≥ 2`. There is the constant `C_P` of Lemma M
(with `K = cor3bK CP n`, `ε₁ = cor3bε₁ CP n`, `M₁ = decayM₁ CP n`, `C_d = decayCd CP n`,
`δ₂(ε) = decayδ₂ CP n ε`, `ε₃(n, p) = decayε₃ CP n p` defined from it) such that: for
`ρ ∈ (0, 1/2]`, `h = h_{ρ/2}` (any `h` with the property `IsSectionScale n (ρ/2) h` of Lemma N (c)),
`λ₀ = decayLam₀ CP n h = max {1, 8n²K³/h, (4n²/h)(1 - M₁^{-b})^{-1/b}}` (`b` of Lemma N (e)), and
`(Ω, u)` satisfying `(H_ε)` with `ε ≤ ε₁`: `|A_{λ₀ M₁^k} ∩ Ω_ρ| ≤ |B_n| (C_d δ₂(ε))^k` for every
`k ≥ 0`; and given `p > 0`, if `ε ≤ ε₃(n, p)`, then `|A_{λ₀ M₁^k} ∩ Ω_ρ| ≤ |B_n| M₁^{-pk}` and
`|A_λ ∩ Ω_ρ| ≤ |B_n| M₁^p λ₀^p λ^{-p}` for `λ ≥ λ₀`. The proved inputs (F3)(ii), (F7), (F8a), (F8b),
(F8c), (F9) are explicit hypotheses, verbatim. Graph dependencies: `w2p:decay:step3`,
`w2p:decay:step4`. -/
theorem exists_volume_setA_decay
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
      ∀ ρ h : ℝ, 0 < ρ → ρ ≤ 1 / 2 → IsSectionScale n (ρ / 2) h →
      ∀ (Ω : Set (E n)) (u : (E n) → ℝ) (ε : ℝ), IsNearUnitSolution ε Ω u → ε ≤ cor3bε₁ CP n →
    (∀ k : ℕ, volume (setA Ω u (decayLam₀ CP n h * decayM₁ CP n ^ k) ∩
        {x ∈ Ω | ρ < infDist x (frontier Ω)}) ≤
      volume (ball (0 : E n) n) * ENNReal.ofReal ((decayCd CP n * decayδ₂ CP n ε) ^ k)) ∧
    ∀ p : ℝ, 0 < p → ε ≤ decayε₃ CP n p →
      (∀ k : ℕ, volume (setA Ω u (decayLam₀ CP n h * decayM₁ CP n ^ k) ∩
          {x ∈ Ω | ρ < infDist x (frontier Ω)}) ≤
        volume (ball (0 : E n) n) * ENNReal.ofReal (decayM₁ CP n ^ (-(p * k)))) ∧
      ∀ lam : ℝ, decayLam₀ CP n h ≤ lam →
        volume (setA Ω u lam ∩ {x ∈ Ω | ρ < infDist x (frontier Ω)}) ≤
          volume (ball (0 : E n) n) *
            ENNReal.ofReal (decayM₁ CP n ^ p * decayLam₀ CP n h ^ p * lam ^ (-p)) := by
  obtain ⟨CP, hCP⟩ := exists_model_bounds hF7 hF8a hF8b hF8c hF9 hn
  exact ⟨CP, hCP, fun ρ h hρ hρ2 hh Ω u ε hH hε =>
    volume_setA_decay_of_isModelFamily hF3 hF7 hn hCP hρ hρ2 hh hH hε⟩

end MongeAmpere

end
