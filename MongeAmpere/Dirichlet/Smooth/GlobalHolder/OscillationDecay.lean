/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.EvansKrylov.Directions
public import MongeAmpere.Elliptic.EvansKrylov.WeakHarnack
import MongeAmpere.Elliptic.EvansKrylov.OscillationDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Oscillation decay with an additive error

Step E1b of the global `C^{2,α}` estimate along the continuity path.

`osc_decay_of_error`: the oscillation decay `osc_decay` when the structure inequality only holds up
to an error, `Σₖ βₖ (wₖ(x) - wₖ(y)) ≥ -η` for `y ∈ B_ρ(z)`, `x ∈ B̄_{9ρ}(z)`. Conclusion:
`Σₖ osc_{B̄_ρ} wₖ ≤ θ Σₖ osc_{B̄_{9ρ}} wₖ + (N / lam') η` with the same `θ`. The proof is that of
`osc_decay` with `M_l - m_l` replaced by `(M_l - m_l - η / lam')⁺`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ENNReal

variable {n : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin n)

/-- **E1b** (oscillation decay with an additive error `η` in the structure inequality). -/
theorem osc_decay_of_error [NeZero n] {lam Lam : ℝ} (hlam : 0 < lam) (N : ℕ) {lam' Lam' : ℝ}
    (hlam' : 0 < lam') :
    ∃ θ Cη : ℝ, 0 ≤ θ ∧ θ < 1 ∧ 0 ≤ Cη ∧ ∀ (z : Eu) (ρ η : ℝ), 0 < ρ → 0 ≤ η →
      ∀ U : Set Eu, IsOpen U →
      closedBall z (9 * ρ) ⊆ U → ∀ w : Fin N → Eu → ℝ, (∀ k, ContDiffOn ℝ 2 (w k) U) →
      (∀ k, ∀ x ∈ U, PucciSub lam Lam (hessian (w k) x) 0) →
      (∀ y ∈ ball z ρ, ∃ β : Fin N → ℝ, (∀ k, lam' ≤ β k ∧ β k ≤ Lam') ∧
        ∀ x ∈ closedBall z (9 * ρ), -η ≤ ∑ k, β k * (w k x - w k y)) →
      ∀ A a : Fin N → ℝ, (∀ k, ∀ x ∈ closedBall z (9 * ρ), a k ≤ w k x ∧ w k x ≤ A k) →
      ∃ B b : Fin N → ℝ, (∀ k, ∀ x ∈ closedBall z ρ, b k ≤ w k x ∧ w k x ≤ B k) ∧
        ∑ k, (B k - b k) ≤ θ * ∑ k, (A k - a k) + Cη * η := by
  obtain ⟨ε, C, hε, hC, hWH⟩ := lintegral_rpow_le_of_super_scaled (n := n) (Lam := Lam) hlam
  set ω : ℝ := (volume (ball (0 : Eu) 1)).toReal with hω
  have hω0 : 0 < ω :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  set C₀ : ℝ := C.toReal with hC₀
  have hC₀0 : 0 ≤ C₀ := ENNReal.toReal_nonneg
  set L : ℝ := |Lam'| / lam' with hL
  have hL0 : 0 ≤ L := by positivity
  set Q : ℝ := (L * N) ^ ε with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set C' : ℝ := (N * Q * C₀ / ω) ^ (1 / ε) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  set D : ℝ := N * C' + 1 with hD
  have hD1 : 1 ≤ D := by have : 0 ≤ (N : ℝ) * C' := by positivity
                         linarith
  have hD0 : 0 < D := by linarith
  refine ⟨1 - 1 / D, N / lam', by rw [sub_nonneg, div_le_one hD0]; exact hD1,
    by have : 0 < 1 / D := by positivity
       linarith, by positivity, ?_⟩
  intro z ρ η hρ hη U hU hKU w hw hsub hstruct A a hAa
  set K := closedBall z (9 * ρ) with hK
  set K1 := closedBall z ρ with hK1
  have hKc : IsCompact K := isCompact_closedBall _ _
  have hK1c : IsCompact K1 := isCompact_closedBall _ _
  have hKne : K.Nonempty := nonempty_closedBall.2 (by positivity)
  have hK1ne : K1.Nonempty := nonempty_closedBall.2 hρ.le
  have hK1K : K1 ⊆ K := closedBall_subset_closedBall (by linarith)
  have hwc : ∀ k, ContinuousOn (w k) K := fun k => (hw k).continuousOn.mono hKU
  choose xM hxM hxMmax using fun k => hKc.exists_isMaxOn hKne (hwc k)
  choose xm hxm hxmmin using fun k => hKc.exists_isMinOn hKne (hwc k)
  choose yM hyM hyMmax using fun k => hK1c.exists_isMaxOn hK1ne ((hwc k).mono hK1K)
  choose ym hym hymmin using fun k => hK1c.exists_isMinOn hK1ne ((hwc k).mono hK1K)
  set M : Fin N → ℝ := fun k => w k (xM k) with hM
  set m : Fin N → ℝ := fun k => w k (xm k) with hm
  set B : Fin N → ℝ := fun k => w k (yM k) with hB
  set b : Fin N → ℝ := fun k => w k (ym k) with hb
  have hMx : ∀ k, ∀ x ∈ K, w k x ≤ M k := fun k x hx => isMaxOn_iff.1 (hxMmax k) x hx
  have hmx : ∀ k, ∀ x ∈ K, m k ≤ w k x := fun k x hx => isMinOn_iff.1 (hxmmin k) x hx
  have hBx : ∀ k, ∀ x ∈ K1, w k x ≤ B k := fun k x hx => isMaxOn_iff.1 (hyMmax k) x hx
  have hbx : ∀ k, ∀ x ∈ K1, b k ≤ w k x := fun k x hx => isMinOn_iff.1 (hymmin k) x hx
  refine ⟨B, b, fun k x hx => ⟨hbx k x hx, hBx k x hx⟩, ?_⟩
  have hBM : ∀ k, B k ≤ M k := fun k => hMx k _ (hK1K (hyM k))
  have hmb : ∀ k, m k ≤ b k := fun k => hmx k _ (hK1K (hym k))
  set S1 : ℝ := ∑ k, (M k - B k) with hS1
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun k _ => sub_nonneg.2 (hBM k)
  have hS1k : ∀ k, M k - B k ≤ S1 := fun k =>
    Finset.single_le_sum (f := fun k => M k - B k) (fun j _ => sub_nonneg.2 (hBM j))
      (Finset.mem_univ k)
  -- the supersolutions `u k = M k - w k`
  set u : Fin N → Eu → ℝ := fun k y => -1 * w k y + M k with hu
  have hu0 : ∀ k, ∀ y ∈ K, 0 ≤ u k y := fun k y hy => by
    simp only [hu]; linarith [hMx k y hy]
  have hballK : ball z ρ ⊆ K1 := ball_subset_closedBall
  have hballU : ball z ρ ⊆ U := hballK.trans (hK1K.trans hKU)
  have hint : ∀ k, ∀ δ : ℝ, 0 < δ → ∫⁻ y in ball z ρ, ENNReal.ofReal (u k y ^ ε) ≤
      C * ENNReal.ofReal (ρ ^ n * (M k - B k + δ) ^ ε) := by
    intro k δ hδ
    have hb9 : ball z (9 * ρ) ⊆ U := ball_subset_closedBall.trans hKU
    refine hWH z ρ hρ (u k) ?_ ?_ (hu0 k) ?_ (M k - B k + δ) (by linarith [hBM k])
      ⟨yM k, hyM k, ?_⟩
    · exact ((contDiffOn_const.mul (hw k)).add contDiffOn_const).mono hb9
    · exact ((continuousOn_const.mul (hw k).continuousOn).add continuousOn_const).mono hKU
    · intro x hx
      have hxU := hb9 hx
      obtain ⟨c, hc, hle⟩ := hsub k x hxU
      refine ⟨c, hc, ?_⟩
      rw [hu, hessian_const_mul_add_const ((hw k).contDiffAt (hU.mem_nhds hxU)),
        traceComp_smul_right]
      linarith
    · simp only [hu, hB]; linarith
  -- pointwise structure bound
  set X : Fin N → ℝ := fun l => max (M l - m l - η / lam') 0 with hXdef
  have hXl0 : ∀ l, 0 ≤ X l := fun l => le_max_right _ _
  have hpt : ∀ l, ∀ y ∈ ball z ρ, ENNReal.ofReal (X l ^ ε) ≤
      ∑ k, ENNReal.ofReal (Q * u k y ^ ε) := by
    intro l y hy
    have hyU := hballU hy
    have hyK : y ∈ K := hK1K (hballK hy)
    obtain ⟨β, hβ, hβsum⟩ := hstruct y hy
    have h0 := hβsum (xm l) (hxm l)
    have hsplit : ∑ k, β k * (w k (xm l) - w k y) =
        ∑ k, β k * u k y - ∑ k, β k * (M k - w k (xm l)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hu]; ring
    have hsingle : β l * (M l - m l) ≤ ∑ k, β k * (M k - w k (xm l)) :=
      Finset.single_le_sum (f := fun k => β k * (M k - w k (xm l)))
        (fun k _ => mul_nonneg ((hlam'.le.trans (hβ k).1)) (sub_nonneg.2 (hMx k _ (hxm l))))
        (Finset.mem_univ l)
    have hSu : ∑ k, β k * u k y ≤ |Lam'| * ∑ k, u k y := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      exact mul_le_mul_of_nonneg_right ((hβ k).2.trans (le_abs_self _)) (hu0 k y hyK)
    have hX0 : 0 ≤ M l - m l := sub_nonneg.2 ((hmx l _ (hxM l)))
    have hlamX : lam' * (M l - m l) ≤ β l * (M l - m l) :=
      mul_le_mul_of_nonneg_right (hβ l).1 hX0
    set s : ℝ := ∑ k, u k y with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun k _ => hu0 k y hyK
    have hXs : X l ≤ L * s := by
      refine max_le ?_ (by positivity)
      have : M l - m l - η / lam' = (lam' * (M l - m l) - η) / lam' := by field_simp
      rw [this, hL, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlam']
      linarith
    have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos l
    obtain ⟨k, -, hk⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨l, Finset.mem_univ l⟩
      (f := fun _ => s / N) (g := fun k => u k y) (by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_div_cancel₀ _ hN.ne'])
    have hXk : X l ≤ L * N * u k y := by
      calc X l ≤ L * s := hXs
        _ = L * N * (s / N) := by field_simp
        _ ≤ L * N * u k y := mul_le_mul_of_nonneg_left hk (by positivity)
    have hXε : X l ^ ε ≤ Q * u k y ^ ε := by
      rw [hQ, ← Real.mul_rpow (by positivity) (hu0 k y hyK)]
      exact Real.rpow_le_rpow (hXl0 l) hXk hε.le
    exact (ENNReal.ofReal_le_ofReal hXε).trans
      (Finset.single_le_sum (f := fun k => ENNReal.ofReal (Q * u k y ^ ε))
        (fun _ _ => bot_le) (Finset.mem_univ k))
  -- integrated core bound
  have hcore : ∀ l, X l ≤ C' * S1 := by
    intro l
    have hX0 : 0 ≤ X l := hXl0 l
    have hN : (0 : ℝ) < N := by exact_mod_cast Fin.pos l
    have hδbound : ∀ δ : ℝ, 0 < δ → X l ≤ C' * (S1 + δ) := by
      intro δ hδ
      have hmeas : ∀ k, AEMeasurable (fun y => ENNReal.ofReal (Q * u k y ^ ε))
          (volume.restrict (ball z ρ)) := fun k => by
        refine ContinuousOn.aemeasurable ?_ measurableSet_ball
        refine ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_const.mul ?_)
        refine ContinuousOn.rpow_const ?_ fun _ _ => Or.inr hε.le
        exact ((continuousOn_const.mul (hw k).continuousOn).add continuousOn_const).mono hballU
      have h1 : ENNReal.ofReal (X l ^ ε) * volume (ball z ρ) ≤
          ∑ k, ENNReal.ofReal Q * (C * ENNReal.ofReal (ρ ^ n * (M k - B k + δ) ^ ε)) := by
        calc ENNReal.ofReal (X l ^ ε) * volume (ball z ρ)
            = ∫⁻ _y in ball z ρ, ENNReal.ofReal (X l ^ ε) := (setLIntegral_const _ _).symm
          _ ≤ ∫⁻ y in ball z ρ, ∑ k, ENNReal.ofReal (Q * u k y ^ ε) :=
              setLIntegral_mono' measurableSet_ball (hpt l)
          _ = ∑ k, ∫⁻ y in ball z ρ, ENNReal.ofReal (Q * u k y ^ ε) :=
              lintegral_finsetSum' _ fun k _ => hmeas k
          _ = ∑ k, ENNReal.ofReal Q * ∫⁻ y in ball z ρ, ENNReal.ofReal (u k y ^ ε) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun y => ?_
              rw [ENNReal.ofReal_mul hQ0]
          _ ≤ _ := Finset.sum_le_sum fun k _ => by gcongr; exact hint k δ hδ
      have hvol : volume (ball z ρ) = ENNReal.ofReal (ρ ^ n * ω) := by
        rw [Measure.addHaar_ball volume z hρ.le, finrank_euclideanSpace_fin,
          ENNReal.ofReal_mul (by positivity), hω, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      have hCe : C = ENNReal.ofReal C₀ := (ENNReal.ofReal_toReal hC).symm
      have h2 : ∑ k, ENNReal.ofReal Q * (C * ENNReal.ofReal (ρ ^ n * (M k - B k + δ) ^ ε)) =
          ENNReal.ofReal (∑ k, Q * (C₀ * (ρ ^ n * (M k - B k + δ) ^ ε))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by
          have := hBM k
          have : 0 ≤ M k - B k + δ := by linarith
          positivity)]
        refine Finset.sum_congr rfl fun k _ => ?_
        have := hBM k
        have : 0 ≤ M k - B k + δ := by linarith
        rw [hCe, ENNReal.ofReal_mul hQ0, ENNReal.ofReal_mul hC₀0]
      rw [hvol, h2, ← ENNReal.ofReal_mul (by positivity)] at h1
      have h3 := (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun k _ => by
          have := hBM k
          have : 0 ≤ M k - B k + δ := by linarith
          positivity)).1 h1
      have h4 : ∑ k, Q * (C₀ * (ρ ^ n * (M k - B k + δ) ^ ε)) ≤
          N * (Q * (C₀ * (ρ ^ n * (S1 + δ) ^ ε))) := by
        calc ∑ k, Q * (C₀ * (ρ ^ n * (M k - B k + δ) ^ ε))
            ≤ ∑ _k : Fin N, Q * (C₀ * (ρ ^ n * (S1 + δ) ^ ε)) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have := hBM k
              have : 0 ≤ M k - B k + δ := by linarith
              gcongr
              linarith [hS1k k]
          _ = N * (Q * (C₀ * (ρ ^ n * (S1 + δ) ^ ε))) := by simp
      have hρn : 0 < ρ ^ n := pow_pos hρ n
      have h5 : X l ^ ε ≤ N * Q * C₀ / ω * (S1 + δ) ^ ε := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hω0]
        have := h3.trans h4
        nlinarith
      have hSδ : 0 ≤ S1 + δ := by linarith
      calc X l = (X l ^ ε) ^ (1 / ε) := by
            rw [← Real.rpow_mul hX0, mul_one_div_cancel hε.ne', Real.rpow_one]
        _ ≤ (N * Q * C₀ / ω * (S1 + δ) ^ ε) ^ (1 / ε) :=
            Real.rpow_le_rpow (by positivity) h5 (by positivity)
        _ = C' * (S1 + δ) := by
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hSδ,
              mul_one_div_cancel hε.ne', Real.rpow_one]
    refine le_of_forall_pos_le_add fun η hη => ?_
    have h := hδbound (η / (C' + 1)) (by positivity)
    have h2 : C' * (η / (C' + 1)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  -- summation
  have hml : ∀ l, M l - m l ≤ C' * S1 + η / lam' := fun l => by
    have := le_max_left (M l - m l - η / lam') 0
    linarith [hcore l]
  have hsumX : ∑ l, (M l - m l) ≤ D * S1 + N * (η / lam') := by
    calc ∑ l, (M l - m l) ≤ ∑ _l : Fin N, (C' * S1 + η / lam') :=
          Finset.sum_le_sum fun l _ => hml l
      _ = N * C' * S1 + N * (η / lam') := by simp; ring
      _ ≤ D * S1 + N * (η / lam') := by rw [hD]; nlinarith
  have hBb : ∑ k, (B k - b k) + S1 ≤ ∑ k, (M k - m k) := by
    rw [hS1, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => by linarith [hmb k]
  have hMA : ∑ k, (M k - m k) ≤ ∑ k, (A k - a k) := Finset.sum_le_sum fun k _ => by
    linarith [(hAa k _ (hxM k)).2, (hAa k _ (hxm k)).1]
  have hθ0 : 0 ≤ 1 - 1 / D := by rw [sub_nonneg, div_le_one hD0]; exact hD1
  have hS1' : (∑ k, (M k - m k)) / D - N * (η / lam') / D ≤ S1 := by
    rw [← sub_div, div_le_iff₀ hD0]; linarith
  have hND : N * (η / lam') / D ≤ N / lam' * η := by
    rw [div_le_iff₀ hD0]
    have : 0 ≤ N * (η / lam') := by positivity
    have h2 : N * (η / lam') = N / lam' * η := by ring
    nlinarith
  calc ∑ k, (B k - b k) ≤ ∑ k, (M k - m k) - (∑ k, (M k - m k)) / D + N * (η / lam') / D := by
        linarith
    _ = (1 - 1 / D) * ∑ k, (M k - m k) + N * (η / lam') / D := by ring
    _ ≤ (1 - 1 / D) * ∑ k, (A k - a k) + N / lam' * η := by
        gcongr

end MongeAmpere

end
