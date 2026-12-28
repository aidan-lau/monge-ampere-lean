/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.ConeImprovement

/-!
# Lemma 5.4 with the section hypothesis at arbitrarily small heights

Savin's proof of Lemma 5.4 (p. 18–20) uses the hypothesis "`T_h S_h ⊆ C₀ h^{1/2} B₁`" only at small
`h`: each step (5.13) needs it at one height below a threshold, and so does the final volume count.
We record the variants of `exists_improved_zcone`, `cone_of_iterate'` and
`false_of_zcone_of_sliding` (`Boundary/Localization/ConeImprovement.lean`) in which the hypothesis
is required only at arbitrarily small heights (`false_of_zcone_of_frequently_sliding`); the proofs
are those of `Boundary/Localization/ConeImprovement.lean`, with the height taken below the same
thresholds. This is what our proof of Lemma 5.6 provides
(`Boundary/Localization/SlidingBound.lean`).
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ} {μ lam Lam : ℝ} {a : Fin m → EReal} {Ω : Set (Ep m)} {u : Ep m → ℝ}
  {φ : Ep m → EReal} {G : Set (Ep m)}

/-! ### The step (5.13) -/

/-- **Savin (5.13)** for `k ≥ 1`, in section form: if `u ≥ p(|z| - q x_n)` on `S_{h₀}`, then
`u ≥ p'(|z| - (q - η)x_n)` on a smaller section; `η > 0` depends only on `μ, C₀, Λ, n, q₀`. -/
theorem exists_improved_zcone_of_frequently (hLam : 0 < Lam) (hD : IsClassD μ 0 lam Lam a Ω u φ G)
    (htop : ∃ j, a j = ⊤) {C₀ q₀ : ℝ} (hC₀ : 0 < C₀) (hq₀ : 0 ≤ q₀)
    (hsect : ∀ ε, 0 < ε → ∃ h, 0 < h ∧ h < ε ∧ ∃ ℓ : Ep m →L[ℝ] Ep m, IsSliding a ℓ ∧
      ∀ x ∈ sect Ω u h, ‖x + ℓ x‖ ≤ C₀ * Real.sqrt h) :
    ∃ η > 0, ∀ p q h₀ : ℝ, 0 < p → 0 ≤ q → q ≤ q₀ → 0 < h₀ → h₀ < 1 →
      (∀ x ∈ sect Ω u h₀, p * (‖zPart a x‖ - q * xn x) ≤ u x) →
      ∃ p' h₁ : ℝ, 0 < p' ∧ 0 < h₁ ∧ h₁ ≤ h₀ ∧
        ∀ x ∈ sect Ω u h₁, p' * (‖zPart a x‖ - (q - η) * xn x) ≤ u x := by
  have hμ := hD.μ_pos
  set A : ℝ := (1 + 16 * C₀) / μ ^ 2 with hA
  have hA0 : 0 < A := by positivity
  set c : ℝ := min (1 / (2 * A ^ 2)) (μ ^ 3 / 4) with hc
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  set δ : ℝ := min (c / 2) (1 / (2 * (C₀ ^ 2 + C₀))) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδc : 2 * δ ≤ c := by have := min_le_left (c / 2) (1 / (2 * (C₀ ^ 2 + C₀))); linarith
  have hδC : 2 * δ * (C₀ ^ 2 + C₀) ≤ 1 := by
    have h1 := min_le_right (c / 2) (1 / (2 * (C₀ ^ 2 + C₀)))
    have h2 : 0 < C₀ ^ 2 + C₀ := by positivity
    calc 2 * δ * (C₀ ^ 2 + C₀) ≤ 2 * (1 / (2 * (C₀ ^ 2 + C₀))) * (C₀ ^ 2 + C₀) := by gcongr
      _ = 1 := by field_simp
  set K : ℝ := Lam / (2 * δ) ^ m with hK
  have hK0 : 0 < K := by positivity
  have hKδ : (2 * δ) ^ m * K = Lam := by rw [hK]; field_simp
  set T : ℝ := (1 + q₀) * C₀ with hT
  set N : ℝ := K * T with hN
  have hN0 : 0 < N := by positivity
  refine ⟨δ / N, by positivity, ?_⟩
  intro p q h₀ hp hq hqq hh₀ hh₀1 hcone
  set s₀ : ℝ := min (Real.sqrt h₀) (p / (4 * N)) with hs₀
  have hs₀0 : 0 < s₀ := lt_min (Real.sqrt_pos.2 hh₀) (by positivity)
  obtain ⟨h', hh'0, hh's, ℓ, hℓ, hTh'⟩ := hsect (s₀ ^ 2) (by positivity)
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = h' :=
    ⟨Real.sqrt h', Real.sqrt_pos.2 hh'0, Real.sq_sqrt hh'0.le⟩
  have hss₀ : s ≤ s₀ := le_of_pow_le_pow_left₀ two_ne_zero hs₀0.le hh's.le
  have hsh₀ : s ≤ Real.sqrt h₀ := hss₀.trans (min_le_left _ _)
  have hs1 : s ≤ 1 := hsh₀.trans (Real.sqrt_le_one.2 hh₀1.le) |>.trans_eq' rfl
  have hNs : 4 * N * s ≤ p := by
    have : s ≤ p / (4 * N) := hss₀.trans (min_le_right _ _)
    calc 4 * N * s ≤ 4 * N * (p / (4 * N)) := by gcongr
      _ = p := by field_simp
  set h : ℝ := s ^ 2 with hh
  have hh0 : 0 < h := by positivity
  have hhh₀ : h ≤ h₀ := by
    have := pow_le_pow_left₀ hs0.le hsh₀ 2
    rwa [Real.sq_sqrt hh₀.le] at this
  have hsq : Real.sqrt h = s := Real.sqrt_sq hs0.le
  have hh1 : h < 1 := hhh₀.trans_lt hh₀1
  have hTh := hTh'
  set D := sect Ω u h with hDdef
  have hDsub : D ⊆ sect Ω u h₀ := sect_mono Ω u hhh₀
  have hDo : IsOpen D := isOpen_sect hD.isOpen hD.convexOn h
  have hDc : Convex ℝ D := convex_sect hD.convexOn h
  refine ⟨N * s, h, by positivity, hh0, hhh₀, ?_⟩
  intro x hx
  obtain ⟨e, he1, he, hez, hex⟩ := exists_unit_z htop x
  set w : Ep m := e - q • en m with hw
  have hwz : IsZN a w := fun j hj => by
    simp [hw, hez j hj, en_castSucc]
  have hinw : ∀ y, ⟪w, y⟫ = ⟪e, y⟫ - q * xn y := by
    intro y; rw [hw, inner_sub_left, real_inner_smul_left, inner_en]
  have hval : ∀ y, quadB (2 * δ) (2 * K) w ((N * s) • w + (δ * s) • en m) 0 y =
      δ * ‖y‖ ^ 2 + K * ⟪w, y⟫ ^ 2 + N * s * ⟪w, y⟫ + δ * s * xn y := by
    intro y
    rw [quadB_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_en]
    ring
  have hdet : Lam ≤ (2 * δ) ^ m * (2 * δ + 2 * K * ‖w‖ ^ 2) := by
    rw [hw, norm_sq_tan_sub e he he1 q]
    have h2δ : 0 < (2 * δ) ^ m := by positivity
    nlinarith [sq_nonneg q, mul_pos h2δ hK0]
  have hbd : ∀ z ∈ frontier D, (quadB (2 * δ) (2 * K) w ((N * s) • w + (δ * s) • en m) 0
      (z + ℓ z) : EReal) ≤ bdryValue D u z := by
    intro z hz
    have hzcl : z ∈ closure D := frontier_subset_closure hz
    have hnz : ‖z + ℓ z‖ ≤ C₀ * s := by
      have hsub : closure D ⊆ {y : Ep m | ‖y + ℓ y‖ ≤ C₀ * Real.sqrt h} :=
        closure_minimal (fun y hy => hTh y hy)
          (isClosed_le (continuous_id.add ℓ.continuous).norm continuous_const)
      have := hsub hzcl
      rwa [hsq] at this
    have hclΩ : z ∈ closure Ω := closure_mono (sect_subset Ω u h) hzcl
    have hzn0 : 0 ≤ xn z := hD.xn_nonneg_closure hclΩ
    have hxnT : xn (z + ℓ z) = xn z := hℓ.xn_add z
    have hzn : xn z ≤ ‖z + ℓ z‖ := hxnT ▸ (le_abs_self _).trans (abs_xn_le_norm _)
    have het : |⟪e, z + ℓ z⟫| ≤ ‖z + ℓ z‖ := by
      have := abs_real_inner_le_norm e (z + ℓ z)
      rwa [he1, one_mul] at this
    have ht : |⟪w, z + ℓ z⟫| ≤ T * s := by
      rw [hinw, hxnT]
      calc |⟪e, z + ℓ z⟫ - q * xn z| ≤ |⟪e, z + ℓ z⟫| + |q * xn z| := abs_sub _ _
        _ ≤ ‖z + ℓ z‖ + q₀ * ‖z + ℓ z‖ := by
          gcongr
          rw [abs_mul, abs_of_nonneg hq, abs_of_nonneg hzn0]
          exact mul_le_mul hqq hzn hzn0 hq₀
        _ = (1 + q₀) * ‖z + ℓ z‖ := by ring
        _ ≤ (1 + q₀) * (C₀ * s) := by gcongr
        _ = T * s := by rw [hT]; ring
    have htL : ⟪w, z + ℓ z⟫ ≤ ‖zPart a z‖ - q * xn z := by
      rw [hℓ.inner_add hwz, hinw, inner_zPart hez he]
      have := real_inner_le_norm e (zPart a z)
      rw [he1, one_mul] at this
      linarith
    obtain ⟨hmax, hsqb⟩ := barrier_arith (c := c) hδ0 hK0 hs0 hs1 hp hN hNs hδc hδC
      (norm_nonneg _) hnz hzn0 hzn ht htL
    have hL : ((p * (‖zPart a z‖ - q * xn z) : ℝ) : EReal) ≤ bdryValue D u z :=
      coe_le_bdryValue_of_le (continuous_zcone a p q) (fun y hy => hcone y (hDsub hy)) z
    rw [hval, hxnT]
    by_cases hzΩ : z ∈ Ω
    · obtain ⟨hb, huz⟩ := bdryValue_sect_of_mem hD.isOpen hD.convexOn hz hzΩ
      rw [hb] at hL ⊢
      have hpL : p * (‖zPart a z‖ - q * xn z) ≤ s ^ 2 := by
        rw [← hh, ← huz]; exact_mod_cast hL
      have := hsqb hpL
      rw [huz]
      exact_mod_cast this
    · have hzfr : z ∈ frontier Ω := by
        rw [hD.isOpen.frontier_eq]; exact ⟨hclΩ, hzΩ⟩
      have hzh : bdryValue Ω u z ≤ h := bdryValue_le_of_mem_closure_sect hzcl
      have hg1 := hD.envelope_sq hℓ hh0 hh1.le hC₀.le hTh hzfr hzh
      have hg2 := hD.data_minorant' hzfr
      have hmono := bdryValue_mono (sect_subset Ω u h) u z
      have hg : ((c * (‖z + ℓ z‖ ^ 2 + xn z) : ℝ) : EReal) ≤ bdryValue D u z := by
        refine le_trans ?_ hmono
        have hc1 : c ≤ 1 / (2 * A ^ 2) := min_le_left _ _
        have hc2 : c ≤ μ ^ 3 / 4 := min_le_right _ _
        have e1 : c * ‖z + ℓ z‖ ^ 2 ≤ (‖z + ℓ z‖ ^ 2 / A ^ 2) / 2 := by
          have : (‖z + ℓ z‖ ^ 2 / A ^ 2) / 2 = 1 / (2 * A ^ 2) * ‖z + ℓ z‖ ^ 2 := by
            field_simp
          rw [this]
          exact mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)
        have e2 : c * xn z ≤ (μ ^ 3 / 2 * (‖z‖ ^ 2 + xn z)) / 2 := by
          have h1 : c * xn z ≤ μ ^ 3 / 4 * xn z := mul_le_mul_of_nonneg_right hc2 hzn0
          nlinarith [sq_nonneg ‖z‖, pow_pos hμ 3]
        set r₁ : ℝ := ‖z + ℓ z‖ ^ 2 / A ^ 2
        set r₂ : ℝ := μ ^ 3 / 2 * (‖z‖ ^ 2 + xn z)
        rcases le_total r₁ r₂ with h12 | h12
        · have : c * (‖z + ℓ z‖ ^ 2 + xn z) ≤ r₂ := by linarith
          exact (EReal.coe_le_coe_iff.2 this).trans hg2
        · have : c * (‖z + ℓ z‖ ^ 2 + xn z) ≤ r₁ := by linarith
          exact (EReal.coe_le_coe_iff.2 this).trans hg1
      rcases le_total (c * (‖z + ℓ z‖ ^ 2 + xn z)) (p * (‖zPart a z‖ - q * xn z)) with hle | hle
      · rw [max_eq_right hle] at hmax
        exact (EReal.coe_le_coe_iff.2 hmax).trans hL
      · rw [max_eq_left hle] at hmax
        exact (EReal.coe_le_coe_iff.2 hmax).trans hg
  have hv := le_of_barrier_sliding hℓ hDo hDc (hD.isBounded.subset (sect_subset Ω u h))
    (hD.convexOn.subset (sect_subset Ω u h) hDc)
    (hD.detLE.mono hDo (sect_subset Ω u h)) hLam (by positivity) (by positivity) hdet hbd x hx
  rw [hval, hℓ.inner_add hwz, hℓ.xn_add, hinw, hex] at hv
  have hxn : 0 ≤ xn x := hD.xn_nonneg x hx.1
  have hkey : N * s * (‖zPart a x‖ - (q - δ / N) * xn x) =
      N * s * (‖zPart a x‖ - q * xn x) + δ * s * xn x := by
    field_simp; ring
  rw [hkey]
  nlinarith [sq_nonneg ‖x + ℓ x‖, sq_nonneg (‖zPart a x‖ - q * xn x), hδ0, hK0]

/-! ### Iteration -/

/-- **Savin p. 18**: applying (5.13) finitely many times gives `u ≥ ε(|z| + x_n)` on a
section. -/
theorem cone_of_iterate_freq (hLam : 0 < Lam) (hD : IsClassD μ 0 lam Lam a Ω u φ G)
    (htop : ∃ j, a j = ⊤) {C₀ p q : ℝ} (hC₀ : 0 < C₀) (hp : 0 < p)
    (hsect : ∀ ε, 0 < ε → ∃ h, 0 < h ∧ h < ε ∧ ∃ ℓ : Ep m →L[ℝ] Ep m, IsSliding a ℓ ∧
      ∀ x ∈ sect Ω u h, ‖x + ℓ x‖ ≤ C₀ * Real.sqrt h)
    (hcone : ∀ x ∈ Ω, p * (‖zPart a x‖ - q * xn x) ≤ u x) :
    ∃ ε h : ℝ, 0 < ε ∧ 0 < h ∧ h < 1 ∧
      ∀ x ∈ sect Ω u h, ε * (‖zPart a x‖ + xn x) ≤ u x := by
  set q₀ := max q 0 with hq₀
  obtain ⟨η, hη, hstep⟩ := exists_improved_zcone_of_frequently hLam hD htop hC₀
      (le_max_right q 0) hsect
  have hfin : ∀ p' q' h' : ℝ, 0 < p' → q' < 0 → 0 < h' → h' < 1 →
      (∀ x ∈ sect Ω u h', p' * (‖zPart a x‖ - q' * xn x) ≤ u x) →
      ∃ ε h : ℝ, 0 < ε ∧ 0 < h ∧ h < 1 ∧
        ∀ x ∈ sect Ω u h, ε * (‖zPart a x‖ + xn x) ≤ u x := by
    intro p' q' h' hp' hq' hh' hh1 hc
    refine ⟨p' * min 1 (-q'), h', mul_pos hp' (lt_min one_pos (by linarith)), hh', hh1,
      fun x hx => ?_⟩
    have hxn := hD.xn_nonneg x hx.1
    have h1 : min 1 (-q') * ‖zPart a x‖ ≤ ‖zPart a x‖ := by
      have := mul_le_mul_of_nonneg_right (min_le_left 1 (-q')) (norm_nonneg (zPart a x))
      linarith
    have h2 : min 1 (-q') * xn x ≤ -q' * xn x :=
      mul_le_mul_of_nonneg_right (min_le_right 1 (-q')) hxn
    have := hc x hx
    have h3 : p' * (min 1 (-q') * ‖zPart a x‖ + min 1 (-q') * xn x) ≤
        p' * (‖zPart a x‖ - q' * xn x) := by
      apply mul_le_mul_of_nonneg_left _ hp'.le; linarith
    linarith
  have hclaim : ∀ j : ℕ, (∃ ε h : ℝ, 0 < ε ∧ 0 < h ∧ h < 1 ∧
      ∀ x ∈ sect Ω u h, ε * (‖zPart a x‖ + xn x) ≤ u x) ∨
      ∃ p' h' : ℝ, 0 < p' ∧ 0 < h' ∧ h' < 1 ∧
        ∀ x ∈ sect Ω u h', p' * (‖zPart a x‖ - (q₀ - j * η) * xn x) ≤ u x := by
    intro j
    induction j with
    | zero =>
      right
      refine ⟨p, 1 / 2, hp, by norm_num, by norm_num, fun x hx => ?_⟩
      have hxn := hD.xn_nonneg x hx.1
      have : q * xn x ≤ q₀ * xn x := mul_le_mul_of_nonneg_right (le_max_left q 0) hxn
      have h2 : p * (‖zPart a x‖ - q₀ * xn x) ≤ p * (‖zPart a x‖ - q * xn x) :=
        mul_le_mul_of_nonneg_left (by linarith) hp.le
      simpa using h2.trans (hcone x hx.1)
    | succ j ih =>
      rcases ih with hF | ⟨p', h', hp', hh', hh1, hc⟩
      · exact Or.inl hF
      · by_cases hneg : q₀ - j * η < 0
        · exact Or.inl (hfin p' _ h' hp' hneg hh' hh1 hc)
        · push Not at hneg
          have hle : q₀ - j * η ≤ q₀ := by
            have : (0 : ℝ) ≤ j * η := by positivity
            linarith
          obtain ⟨p'', h'', hp'', hh'', hle', hc'⟩ := hstep p' (q₀ - j * η) h' hp' hneg hle hh'
            hh1 hc
          refine Or.inr ⟨p'', h'', hp'', hh'', hle'.trans_lt hh1, fun x hx => ?_⟩
          have := hc' x hx
          push_cast
          convert this using 3
          ring
  obtain ⟨j, hj⟩ := exists_nat_gt (q₀ / η)
  rcases hclaim j with hF | ⟨p', h', hp', hh', hh1, hc⟩
  · exact hF
  · refine hfin p' _ h' hp' ?_ hh' hh1 hc
    have : q₀ < j * η := by rwa [div_lt_iff₀ hη] at hj
    linarith

/-! ### Lemma 5.4 -/

/-- **Savin, Lemma 5.4** (p. 18–20), `k ≥ 1`: write `x = (y, z, x_n)` with `y` the coordinates
of finite weight and `z ≠ ∅` those of infinite weight. No `u ∈ D⁰_μ(a)` satisfies both
`u ≥ p(|z| - q x_n)` and, for each `h ∈ (0, 1)`, `T_h S_h ⊆ B_{C₀ h^{1/2}}` for a sliding
`T_h = id + ℓ_h` along `y` (Definition 5.3). Savin states it for `a = (1, …, 1, ∞, …, ∞)`. -/
theorem false_of_zcone_of_frequently_sliding (hLam : 0 < Lam) (hD : IsClassD μ 0 lam Lam a Ω u φ G)
    (htop : ∃ j, a j = ⊤) {p q C₀ : ℝ} (hp : 0 < p) (hC₀ : 0 < C₀)
    (hcone : ∀ x ∈ Ω, p * (‖zPart a x‖ - q * xn x) ≤ u x)
    (hsect : ∀ ε, 0 < ε → ∃ h, 0 < h ∧ h < ε ∧ ∃ ℓ : Ep m →L[ℝ] Ep m, IsSliding a ℓ ∧
      ∀ x ∈ sect Ω u h, ‖x + ℓ x‖ ≤ C₀ * Real.sqrt h) : False := by
  obtain ⟨ε, h₀, hε, hh₀, hh₀1, hc⟩ := cone_of_iterate_freq hLam hD htop hC₀ hp hsect hcone
  have hμ := hD.μ_pos
  set A : ℝ := (2 * C₀) ^ m with hA
  have hA0 : 0 < A := by positivity
  set s₀ : ℝ := min (Real.sqrt h₀) (μ * ε / (2 * A)) with hs₀
  have hs₀0 : 0 < s₀ := lt_min (Real.sqrt_pos.2 hh₀) (by positivity)
  obtain ⟨h', hh'0, hh's, ℓ, hℓ, hTh'⟩ := hsect (s₀ ^ 2) (by positivity)
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = h' :=
    ⟨Real.sqrt h', Real.sqrt_pos.2 hh'0, Real.sq_sqrt hh'0.le⟩
  have hss₀ : s ≤ s₀ := le_of_pow_le_pow_left₀ two_ne_zero hs₀0.le hh's.le
  have hsh₀ : s ≤ Real.sqrt h₀ := hss₀.trans (min_le_left _ _)
  have hsA : A * s ≤ μ * ε / 2 := by
    have : s ≤ μ * ε / (2 * A) := hss₀.trans (min_le_right _ _)
    calc A * s ≤ A * (μ * ε / (2 * A)) := by gcongr
      _ = μ * ε / 2 := by field_simp
  set h : ℝ := s ^ 2 with hh
  have hh0 : 0 < h := by positivity
  have hhh₀ : h ≤ h₀ := by
    have := pow_le_pow_left₀ hs0.le hsh₀ 2
    rwa [Real.sq_sqrt hh₀.le] at this
  have hh1 : h < 1 := hhh₀.trans_lt hh₀1
  have hsq : Real.sqrt h = s := Real.sqrt_sq hs0.le
  have hTh := hTh'
  set cyl : Set (Ep m) := {x : Ep m | ‖x‖ ≤ C₀ * s ∧ xn x ≤ h / ε ∧ 0 ≤ xn x} with hcyl
  have hsub : sect Ω u h ⊆ (fun x => x + ℓ x) ⁻¹' cyl := by
    intro x hx
    have hxn := hD.xn_nonneg x hx.1
    refine ⟨by rw [← hsq]; exact hTh x hx, ?_, by rw [hℓ.xn_add]; exact hxn⟩
    rw [hℓ.xn_add]
    have h1 := hc x (sect_mono Ω u hhh₀ hx)
    have h2 : ε * xn x < h := by
      have : ε * xn x ≤ ε * (‖zPart a x‖ + xn x) :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (zPart a x)]) hε.le
      linarith [hx.2]
    rw [le_div_iff₀ hε]; linarith
  have hup := (measure_mono hsub).trans_eq (hℓ.volume_preimage cyl) |>.trans
    (volume_cyl_le (m := m) (H := h / ε) (by positivity : 0 ≤ C₀ * s))
  have hlow := hD.vol_lower h hh0 hh1.le
  have hineq := hlow.trans hup
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hineq
  have hpow : h ^ (((m + 1 : ℕ) : ℝ) / 2) = s ^ (m + 1) := by
    rw [hh, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs0.le, ← Real.rpow_natCast s (m + 1)]
    congr 1
    push_cast; ring
  have hcyl' : (2 * (C₀ * s)) ^ m = A * s ^ m := by rw [hA, ← mul_pow]; ring
  rw [hpow, hcyl'] at hineq
  have key : μ * ε * s ^ (m + 1) ≤ A * s * s ^ (m + 1) := by
    have h3 : μ * s ^ (m + 1) * ε ≤ A * s ^ m * (s ^ 2 / ε) * ε :=
      mul_le_mul_of_nonneg_right hineq hε.le
    have h4 : A * s ^ m * (s ^ 2 / ε) * ε = A * s * s ^ (m + 1) := by
      field_simp; ring
    linarith
  have := le_of_mul_le_mul_right key (pow_pos hs0 (m + 1))
  nlinarith [mul_pos hμ hε]


end MongeAmpere.LocalizationClass

end
