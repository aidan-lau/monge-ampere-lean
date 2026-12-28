/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.SlidingAlternatives
public import MongeAmpere.Boundary.Localization.ConeImprovementSmallHeights
public import MongeAmpere.Boundary.Localization.WidthBoundOfSlidingBound

/-!
# Savin, Lemma 5.6

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), Lemma 5.6 and its proof (p. 22–23), and the end
of the proof of Proposition 5.2 (p. 24).

Let `u ∈ D⁰_μ(a)` have at most `k < n - 1` finite weights, all `≤ C`, and `b_u(h) ≤ M` for
`h ∈ (0, 1]`, and assume Proposition 5.2 for `k - 1` finite weights. At each height `h`, John's
lemma gives the normalization `w = h⁻¹ u ∘ L` of `S_h` (`IsClassD.exists_normFrame`), which is
in the class with constant `μ'` depending only on `μ, C, n` (`IsClassD.rescale`). Either

* some finite weight of `w` is large: then Proposition 5.2 for `w` (`large_weight_all`) gives
  `b_u(h h̃) ≥ 2 b_u(h)` with `h̃ ≥ c` (Savin p. 23); or
* all finite weights of `w` are bounded: then `S_h` is mapped into `B_{C₀ h^{1/2}}` by a
  sliding along `y` (`slide_of_frame`, with (5.17) for the `z`-part).

**Deviation from Savin.** Savin concludes `b_u(h) ≥ c⋆` for all `h` from the doubling, which does
not follow (the doubling and `b_u ≤ M` only bound the number of consecutive bad heights). We use
what it does give: the second alternative holds at arbitrarily small heights. This suffices for
Lemma 5.4 (`false_of_zcone_of_frequently_sliding`), so the hypotheses of Lemma 5.6 are contradictory
(`false_of_width_le_of_widthLowerBound`), which proves `SlidingBoundOfWidthBound` in the form used
by the induction.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace MongeAmpere.LocalizationClass

open MongeAmpere.BoundaryViscosity

variable {m : ℕ} {μ lam Lam : ℝ} {a : Fin m → EReal} {Ω : Set (Ep m)} {u : Ep m → ℝ}
  {φ : Ep m → EReal} {G : Set (Ep m)}

/-- `b_u ≤ |M|` from the bound `x_n ≤ M h^{1/2}` on `S_h`. -/
theorem bOf_le_of_xn_le {M h : ℝ} (hh : 0 < h)
    (hb : ∀ x ∈ sect Ω u h, xn x ≤ M * Real.sqrt h) : bOf Ω u h ≤ |M| := by
  have hs := Real.sqrt_pos.2 hh
  rw [bOf, div_le_iff₀ hs]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨x, hx, rfl⟩
  exact (hb x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self M) hs.le)

/-- The doubling `b(h') ≥ 2 b(h)`, `0 < b(h')`, `h' ≤ h`, at every height below `ε` contradicts
a bound `b ≤ B` on `(0, ε)`. -/
theorem not_doubling {b : ℝ → ℝ} {ε B : ℝ} (hε : 0 < ε) (hB : ∀ h, 0 < h → h < ε → b h ≤ B)
    (hd : ∀ h, 0 < h → h < ε → ∃ h', 0 < h' ∧ h' ≤ h ∧ 0 < b h' ∧ 2 * b h ≤ b h') : False := by
  obtain ⟨h₁, hh₁, hh₁le, hβ, -⟩ := hd (ε / 2) (by positivity) (half_lt_self hε)
  have hpow : ∀ j : ℕ, ∃ h, 0 < h ∧ h < ε ∧ 2 ^ j * b h₁ ≤ b h := by
    intro j
    induction j with
    | zero => exact ⟨h₁, hh₁, hh₁le.trans_lt (half_lt_self hε), by simp⟩
    | succ j ih =>
      obtain ⟨h, hh, hhε, hj⟩ := ih
      obtain ⟨h', hh', hh'le, -, h2⟩ := hd h hh hhε
      exact ⟨h', hh', hh'le.trans_lt hhε, by rw [pow_succ]; nlinarith⟩
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (B / b h₁) one_lt_two
  obtain ⟨h, hh, hhε, hjh⟩ := hpow j
  have := hB h hh hhε
  rw [div_lt_iff₀ hβ] at hj
  linarith

/-- **Savin, Lemma 5.6** (p. 22–23) with the end of the proof of Proposition 5.2 (p. 24): the
hypotheses of Lemma 5.6 are contradictory. See the module docstring for the deviation. -/
theorem false_of_width_le_of_widthLowerBound (hlam : 0 < lam) (hle : lam ≤ Lam) {k : ℕ} (hk : k < m)
    (IH : WidthLowerBound m lam Lam (k - 1)) {M C : ℝ} (hD : IsClassD μ 0 lam Lam a Ω u φ G)
    (ha : numFin a ≤ k) (hC : ∀ i, a i ≠ ⊤ → a i ≤ C)
    (hb : ∀ h, 0 < h → h ≤ 1 → ∀ x ∈ sect Ω u h, xn x ≤ M * Real.sqrt h) : False := by
  have hLam : 0 < Lam := hlam.trans_le hle
  have hμ := hD.μ_pos
  have htop : ∃ j, a j = ⊤ := exists_top_of_numFin_lt (ha.trans_lt hk)
  obtain ⟨r, R, hr, hfr⟩ := hD.exists_normFrame
  -- the constant `μ'` of the rescaled class
  set C' := max C 1 with hC'def
  have hC'0 : 0 < C' := one_pos.trans_le (le_max_right _ _)
  have hC' : ∀ i, a i ≠ ⊤ → a i ≤ (C' : EReal) := fun i hi =>
    (hC i hi).trans (EReal.coe_le_coe_iff.2 (le_max_left _ _))
  set Rp := |R| + 1 with hRpdef
  have hRp : 0 < Rp := by positivity
  have hRRp : |R| ≤ Rp := by linarith
  set K := 2 * C' ^ 2 + 2 * (Rp + 1) * C' with hKdef
  have hK : 0 < K := by positivity
  set μ' := min r (min Rp⁻¹ (min (μ ^ 3) (μ / K))) with hμ'def
  have hμ' : 0 < μ' := lt_min hr (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hμr : μ' ≤ r := min_le_left _ _
  have hμRp : μ' ≤ Rp⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hμR : R ≤ μ'⁻¹ :=
    (le_abs_self R).trans (hRRp.trans ((le_inv_comm₀ hμ' hRp).1 hμRp))
  have hμ3 : μ' ≤ μ ^ 3 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hμK : K * μ' ≤ μ := by
    have : μ' ≤ μ / K := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    rwa [le_div_iff₀' hK] at this
  have hpos : 0 ≤ 2 * (Rp + 1) * C' * μ' := by positivity
  have hμC : 2 * C' ^ 2 * μ' ≤ μ := by nlinarith
  have hμa : 2 * (R + 1) * C' * μ' ≤ μ := by
    have h1 : R + 1 ≤ Rp + 1 := by linarith [le_abs_self R]
    have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * C' * μ')
    nlinarith
  -- Proposition 5.2 for `k - 1` finite weights, with constant `μ'`
  obtain ⟨CI, c, hc, -, HI⟩ := large_weight_all hlam hle IH μ' (2 * Rp + 1)
  -- the constants of (5.17)
  set p : ℝ := μ ^ 3 / 2 with hpdef
  set q : ℝ := Lam / (μ ^ 3 / 2) ^ m * μ⁻¹ / (μ ^ 3 / 2) with hqdef
  have hp : 0 < p := by positivity
  have hcone : ∀ x ∈ Ω, p * (‖zPart a x‖ - q * xn x) ≤ u x := lower_zcone hLam hD htop
  set C₀ := |CI| * Rp + p⁻¹ + |q| * |M| + |M| + 1 with hC₀def
  have hC₀ : 0 < C₀ := by positivity
  -- the dichotomy at one height
  have hdich : ∀ h, 0 < h → h ≤ 1 →
      (∃ ℓ : Ep m →L[ℝ] Ep m, IsSliding a ℓ ∧ ∀ x ∈ sect Ω u h, ‖x + ℓ x‖ ≤ C₀ * Real.sqrt h) ∨
      ∃ h', 0 < h' ∧ h' ≤ h ∧ 0 < bOf Ω u h' ∧ 2 * bOf Ω u h ≤ bOf Ω u h' := by
    intro h hh hh1
    obtain ⟨L, wt, θ, hF⟩ := hfr h hh hh1
    have hw := hD.rescale hC'0 hC' hh hh1 hF hμ' hμr hμR hμ3 hμC hμa
    have hnum : numFin (wtE a wt) ≤ k :=
      (numFin_le_of_imp fun i hi h' => hi (wtE_eq_top_iff.2 h')).trans ha
    have hs := Real.sqrt_pos.2 hh
    have hθ := hF.θ_pos
    by_cases hA : ∃ i, wtE a wt i ≠ ⊤ ∧ (CI : EReal) ≤ wtE a wt i
    · right
      obtain ⟨h', hch', hh'1, hbig⟩ := HI _ _ _ _ _ hw hnum hA
      have hh' : 0 < h' := hc.trans_le hch'
      obtain ⟨x, hx, hxn⟩ := hw.exists_xn_gt hh' (by positivity : 0 < 2 * Rp) hbig
      have h1 := bOf_gt_of_frame hD hF hh hh' hh'1 hx hxn
      have h2 := bOf_le_of_frame hF
      refine ⟨h * h', by positivity, mul_le_of_le_one_right hh.le hh'1,
        lt_of_le_of_lt (by positivity) h1, le_trans ?_ h1.le⟩
      calc 2 * bOf Ω u h ≤ 2 * (θ * |R| / Real.sqrt h) := by linarith
        _ = θ * (2 * |R|) / Real.sqrt h := by ring
        _ ≤ θ * (2 * Rp) / Real.sqrt h := by gcongr
    · left
      push Not at hA
      have hCI : ∀ i, wtE a wt i ≠ ⊤ → wtE a wt i ≤ (CI : EReal) := fun i hi => (hA i hi).le
      obtain ⟨ℓ, hℓ, hT⟩ := slide_of_frame hF hh (hw.finSq_le hCI)
      refine ⟨ℓ, hℓ, fun x hx => (hT x hx).trans ?_⟩
      have hx0 : 0 ≤ xn x := hD.xn_nonneg x hx.1
      have hxM : xn x ≤ |M| * Real.sqrt h :=
        (hb h hh hh1 x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self M) hs.le)
      have hsh : h ≤ Real.sqrt h := by
        have h1 : Real.sqrt h ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hh1
        have h2 := Real.mul_self_sqrt hh.le
        nlinarith
      have hz : ‖zPart a x‖ ≤ p⁻¹ * Real.sqrt h + |q| * |M| * Real.sqrt h := by
        have h1 : ‖zPart a x‖ - q * xn x ≤ p⁻¹ * h := by
          rw [le_inv_mul_iff₀ hp]; linarith [hcone x hx.1, hx.2]
        have h2 : q * xn x ≤ |q| * xn x := mul_le_mul_of_nonneg_right (le_abs_self q) hx0
        have h3 : |q| * xn x ≤ |q| * (|M| * Real.sqrt h) :=
          mul_le_mul_of_nonneg_left hxM (abs_nonneg q)
        have h4 : p⁻¹ * h ≤ p⁻¹ * Real.sqrt h := mul_le_mul_of_nonneg_left hsh (by positivity)
        linarith
      have hR : |CI| * |R| * Real.sqrt h ≤ |CI| * Rp * Real.sqrt h := by gcongr
      have he : C₀ * Real.sqrt h = |CI| * Rp * Real.sqrt h + p⁻¹ * Real.sqrt h +
          |q| * |M| * Real.sqrt h + |M| * Real.sqrt h + Real.sqrt h := by
        rw [hC₀def]; ring
      rw [abs_of_nonneg hx0]
      linarith
  -- the good alternative holds at arbitrarily small heights
  have hfreq : ∀ ε, 0 < ε → ∃ h, 0 < h ∧ h < ε ∧ ∃ ℓ : Ep m →L[ℝ] Ep m, IsSliding a ℓ ∧
      ∀ x ∈ sect Ω u h, ‖x + ℓ x‖ ≤ C₀ * Real.sqrt h := by
    intro ε hε
    by_contra hno
    set ε' := min ε 1 with hε'def
    have hε' : 0 < ε' := lt_min hε one_pos
    refine not_doubling (b := bOf Ω u) (B := |M|) hε' (fun h hh hhε => ?_) (fun h hh hhε => ?_)
    · exact bOf_le_of_xn_le hh (hb h hh (hhε.le.trans (min_le_right _ _)))
    · rcases hdich h hh (hhε.le.trans (min_le_right _ _)) with hg | hd
      · exact absurd ⟨h, hh, hhε.trans_le (min_le_left _ _), hg⟩ hno
      · exact hd
  exact false_of_zcone_of_frequently_sliding hLam hD htop hp hC₀ hcone hfreq

/-- **Savin, Lemma 5.6** (p. 22), in the form used by the induction (`SlidingBoundOfWidthBound`). -/
theorem slidingBoundOfWidthBound_holds (hlam : 0 < lam) (hle : lam ≤ Lam) :
    SlidingBoundOfWidthBound m lam Lam :=
  fun _k _hk1 hk IH _μ _M _C _a _Ω _u _φ _G hD ha hC hb =>
    (false_of_width_le_of_widthLowerBound hlam hle hk IH hD ha hC hb).elim

end MongeAmpere.LocalizationClass

end
