/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Localization.SectionSlope

/-!
# Shape of the aligned John ellipsoid (Savin Prop. 4.1)

Source: O. Savin, JAMS 26 (2013), arXiv 1101.5436, proof of Proposition 4.1, p. 12.

## Main results

* `SavinSetting.symm_bound`: the tangential half-axes `dᵢ` of the aligned John ellipsoid are
  `≳ h^{1/2}`: `μ h |D⁻¹ y|² ≤ 32 n² |y|²` for `y ⊥ e` ([S] p. 12, "`dᵢ ≥ c h^{1/2}`").
* `SavinSetting.det_lower_bound`: `(c₂ h)ⁿ ≤ Λ₁ (det M)²`, from the barrier
  `w = c₂h/2 |M⁻¹x|² + δ x_n` ([S] p. 12, lower bound for `|S_h|`).
-/

public section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryLocalization

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Savin's `c₂ = μ²/(256 n²)` (coefficient of the barrier for the lower volume bound). -/
@[expose] noncomputable def c2 (n : ℕ) (μ : ℝ) : ℝ := μ ^ 2 / (256 * n ^ 2)

variable {ρ μ lam Lam : ℝ} {e : EuclideanSpace ℝ (Fin n)}
  {Ω : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}

/-! ### Linear algebra of an aligned map -/

theorem symm_e_of_map_e {D : E ≃L[ℝ] E} {m : ℝ} (hm : m ≠ 0) (hDe : D e = m • e) :
    D.symm e = m⁻¹ • e := by
  apply D.injective
  rw [D.apply_symm_apply, map_smul, hDe, smul_smul, inv_mul_cancel₀ hm, one_smul]

theorem inner_symm_of_perp (he : ‖e‖ = 1) {D : E ≃L[ℝ] E} {m : ℝ} (hm : m ≠ 0)
    (hDe : D e = m • e) (hperp : ∀ y, ⟪y, e⟫ = 0 → ⟪D y, e⟫ = 0) {y : E} (hy : ⟪y, e⟫ = 0) :
    ⟪D.symm y, e⟫ = 0 := by
  set z := D.symm y
  have h1 : ⟪z - ⟪z, e⟫ • e, e⟫ = 0 := by
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he]; simp
  have h2 : D z = D (z - ⟪z, e⟫ • e) + ⟪z, e⟫ • D e := by
    rw [← map_smul, ← map_add, sub_add_cancel]
  have h3 : ⟪D z, e⟫ = ⟪z, e⟫ * m := by
    rw [h2, inner_add_left, hperp _ h1, hDe, smul_smul, inner_smul_left,
      real_inner_self_eq_norm_sq, he]
    simp
  have h4 : D z = y := D.apply_symm_apply y
  rw [h4, hy] at h3
  rcases mul_eq_zero.1 h3.symm with h | h
  · exact h
  · exact absurd h hm

/-- Pythagoras along `e`. -/
theorem norm_sq_add_smul_e (he : ‖e‖ = 1) {a : E} (ha : ⟪a, e⟫ = 0) (t : ℝ) :
    ‖a + t • e‖ ^ 2 = ‖a‖ ^ 2 + t ^ 2 := by
  rw [norm_add_sq_real, inner_smul_right, ha, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- `D⁻¹ (a + t e) = D⁻¹ a + (t/m) e`, with `D⁻¹ a ⊥ e` for `a ⊥ e`. -/
theorem norm_sq_symm_add (he : ‖e‖ = 1) {D : E ≃L[ℝ] E} {m : ℝ} (hm : m ≠ 0)
    (hDe : D e = m • e) (hperp : ∀ y, ⟪y, e⟫ = 0 → ⟪D y, e⟫ = 0) {a : E} (ha : ⟪a, e⟫ = 0)
    (t : ℝ) : ‖D.symm (a + t • e)‖ ^ 2 = ‖D.symm a‖ ^ 2 + (t * m⁻¹) ^ 2 := by
  rw [map_add, map_smul, symm_e_of_map_e hm hDe, smul_smul]
  exact norm_sq_add_smul_e he (inner_symm_of_perp he hm hDe hperp ha) _

/-! ### The tangential half-axes -/

/-- **[S] p. 12**, `dᵢ ≥ c h^{1/2}` for the tangential half-axes of the aligned John ellipsoid:
`μ h |D⁻¹ y|² ≤ 32 n² |y|²` for `y ⊥ e`. The points `x̃'` with `|x̃'|² < μh/4` come from
`∂Ω ∩ S_h ⊆ S̄_h` (`graph_domain`), and `S̄_h ⊆ c + n M B̄₁` with `0 ∈ S̄_h`. -/
theorem SavinSetting.symm_bound [NeZero n] (hS : SavinSetting ρ μ lam Lam e Ω u) {h : ℝ}
    (hh : 0 < h) {M : E ≃L[ℝ] E} {c : E}
    (hJ : JohnFrame (closure (secOpen Ω u h)) (secOpen Ω u h) M c) {R : E ≃ₗᵢ[ℝ] E}
    (hR : R e = JohnFrame.dir M e)
    (hgd : 2 * h * (2 * ‖JohnFrame.slope M e‖ ^ 2 + 1) ≤ ρ ^ 2) {y : E} (hy : ⟪y, e⟫ = 0) :
    μ * h * ‖(JohnFrame.alignedMap M hS.norm_e R).symm y‖ ^ 2 ≤ 32 * n ^ 2 * ‖y‖ ^ 2 := by
  have he := hS.norm_e
  have hμ := hS.mu_pos
  set D := JohnFrame.alignedMap M he R
  have hw := JohnFrame.width_pos M he
  have hDe := JohnFrame.alignedMap_e M he hR
  have hperp : ∀ y, ⟪y, e⟫ = 0 → ⟪D y, e⟫ = 0 := fun y hy => JohnFrame.inner_alignedMap M he hR hy
  have hloc : ∀ z : E, ⟪z, e⟫ = 0 → ‖z‖ ^ 2 < μ * h / 4 → ‖D.symm z‖ ^ 2 ≤ (2 * n) ^ 2 := by
    intro z hz hzh
    obtain ⟨x, hxf, hux, hsx⟩ := hS.graph_domain (JohnFrame.inner_slope M he) hgd hz hzh
    have hxK : x ∈ closure (secOpen Ω u h) :=
      hS.sec_subset_closure ⟨frontier_subset_closure hxf, hux⟩
    have h1 := hJ.norm_symm_le (hS.zero_mem_closure_secOpen hh) hxK
    rw [← JohnFrame.norm_alignedMap_symm M he R, hsx] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [norm_sq_symm_add he hw.ne' hDe hperp hz] at h2
    nlinarith [sq_nonneg (⟪x, e⟫ * (JohnFrame.width M e)⁻¹)]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hμh : 0 < μ * h / 8 := by positivity
  set t := Real.sqrt (μ * h / 8) / ‖y‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht2 : t ^ 2 * ‖y‖ ^ 2 = μ * h / 8 := by
    rw [ht, div_pow, Real.sq_sqrt hμh.le]; field_simp
  have hz : ⟪t • y, e⟫ = 0 := by rw [inner_smul_left, hy]; simp
  have hzn : ‖t • y‖ ^ 2 < μ * h / 4 := by
    rw [norm_smul, Real.norm_of_nonneg ht0, mul_pow, ht2]; linarith
  have h1 := hloc _ hz hzn
  rw [map_smul, norm_smul, Real.norm_of_nonneg ht0, mul_pow] at h1
  have h2 : t ^ 2 * ‖y‖ ^ 2 * ‖D.symm y‖ ^ 2 ≤ (2 * n) ^ 2 * ‖y‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖y‖)
    linarith
  rw [ht2] at h2
  nlinarith

/-! ### The lower bound for the volume -/

/-- **[S] p. 12**: with `h ≤ s c_n` and `s` small, the barrier `w = c₂h/2 |M⁻¹x|² + δ x_n`
(`δ = h/(2(n+1)c_n)`) lies below `u` on `∂S_h`; by (3.3), `det D²w = (c₂h)ⁿ/(det M)²` cannot
exceed `Λ`, so `(c₂h)ⁿ ≤ Λ₁ (det M)²`. -/
theorem SavinSetting.det_lower_bound [NeZero n] (hS : SavinSetting ρ μ lam Lam e Ω u) {h : ℝ}
    (hh : 0 < h) {M : E ≃L[ℝ] E} {c : E}
    (hJ : JohnFrame (closure (secOpen Ω u h)) (secOpen Ω u h) M c) {R : E ≃ₗᵢ[ℝ] E}
    (hR : R e = JohnFrame.dir M e) (hsmall : h ≤ ρ ^ 2 * μ / 16)
    (hνs : h * ‖JohnFrame.slope M e‖ ^ 2 ≤ ρ ^ 2 * μ / 16)
    (hsym : ∀ y : E, ⟪y, e⟫ = 0 →
      μ * h * ‖(JohnFrame.alignedMap M hS.norm_e R).symm y‖ ^ 2 ≤ 32 * n ^ 2 * ‖y‖ ^ 2)
    {s : ℝ} (hs : 0 ≤ s) (hhs : h ≤ s * ⟪c, e⟫) (hs6 : s * (c2 n μ * n ^ 2 * (n + 1)) ≤ μ * ρ)
    (hs7 : s ≤ μ * ρ) :
    (c2 n μ * h) ^ n ≤ cL1 Lam * (M : E →L[ℝ] E).det ^ 2 := by
  have he := hS.norm_e
  have hμ := hS.mu_pos
  have hμ1 := hS.mu_le_one
  have hρ := hS.rho_pos
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set D := JohnFrame.alignedMap M he R
  set w := JohnFrame.width M e
  set ν := JohnFrame.slope M e
  set cn := ⟪c, e⟫
  set c₂ := c2 n μ with hc₂
  have hc₂0 : 0 < c₂ := by rw [hc₂, c2]; positivity
  have hc₂n : 256 * n ^ 2 * c₂ = μ ^ 2 := by rw [hc₂, c2]; field_simp
  have hw : 0 < w := JohnFrame.width_pos M he
  have hDe := JohnFrame.alignedMap_e M he hR
  have hperp : ∀ y, ⟪y, e⟫ = 0 → ⟪D y, e⟫ = 0 := fun y hy => JohnFrame.inner_alignedMap M he hR hy
  have hK0 : ∀ x ∈ closure (secOpen Ω u h), 0 ≤ ⟪x, e⟫ := fun x hx =>
    hS.inner_nonneg_of_mem_closure (hS.closure_secOpen_subset hx)
  have h0K := hS.zero_mem_closure_secOpen hh
  have hwc : w ≤ cn := hJ.width_le_inner_center he hK0
  have hcw : cn ≤ n * w := hJ.inner_le_mul_width h0K
  have hcn : 0 < cn := hw.trans_le hwc
  have hxK : ∀ x ∈ closure (secOpen Ω u h), ⟪x, e⟫ ≤ (n + 1) * cn := by
    intro x hx
    have h1 := hJ.inner_le (e := e) hx
    have : (n : ℝ) * w ≤ n * cn := mul_le_mul_of_nonneg_left hwc (by positivity)
    linarith
  have hdet0 : (M : E →L[ℝ] E).det ≠ 0 := det_continuousLinearEquiv_ne_zero M
  by_contra hlt
  push Not at hlt
  set κ := c₂ * h with hκ
  have hκ0 : 0 < κ := by positivity
  set δ := h / (2 * (n + 1) * cn) with hδ
  have hδ0 : 0 < δ := by positivity
  have hdet : Lam ≤ κ ^ n * (M.symm : E →L[ℝ] E).det ^ 2 := by
    rw [ContinuousLinearEquiv.det_coe_symm, inv_pow, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (le_max_left Lam 1) (sq_nonneg _)).trans hlt.le
  have hwx : ∀ x, quadBarrier M.symm κ (δ • e) 0 x = κ / 2 * ‖M.symm x‖ ^ 2 + δ * ⟪x, e⟫ := by
    intro x
    rw [quadBarrier_def, inner_smul_left, RCLike.conj_to_real, real_inner_comm e x, add_zero]
  have hδc : δ * ((n + 1) * cn) = h / 2 := by rw [hδ]; field_simp
  refine hS.false_of_barrier hh M.symm hκ0 hδ0 hdet (fun x hx => ?_) (fun x hxf hx => ?_)
  · -- top
    rw [hwx]
    have h1 := hJ.norm_symm_le h0K hx
    have h2 : ‖M.symm x‖ ^ 2 ≤ 4 * n ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2; nlinarith
    have h3 : κ / 2 * ‖M.symm x‖ ^ 2 ≤ h / 2 := by
      have : κ / 2 * ‖M.symm x‖ ^ 2 ≤ κ / 2 * (4 * n ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have : κ / 2 * (4 * n ^ 2) = h * μ ^ 2 / 128 := by
        rw [hκ]; linear_combination (h / 128) * hc₂n
      have : μ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have h4 : δ * ⟪x, e⟫ ≤ h / 2 := by
      rw [← hδc]; exact mul_le_mul_of_nonneg_left (hxK x hx) hδ0.le
    linarith
  · -- bottom
    rw [hwx]
    have hux : u x ≤ h := hS.le_of_mem_closure_secOpen hx
    obtain ⟨f1, f2, -, -⟩ := hS.frontier_est hsmall hνs hxf hux
    have hsep := hS.sep_lower x hxf
    have h2ρ := hS.two_rho_inner_le hxf
    set xn := ⟪x, e⟫
    have hxn0 : 0 ≤ xn := hK0 x hx
    set a := slide e ν x - xn • e with ha_def
    have ha : ⟪a, e⟫ = 0 := by
      rw [ha_def, inner_sub_left, inner_slide (JohnFrame.inner_slope M he), inner_smul_left,
        real_inner_self_eq_norm_sq, he]; simp [xn]
    have hsl : slide e ν x = a + xn • e := by rw [ha_def]; abel
    have hM : ‖M.symm x‖ ^ 2 = ‖D.symm a‖ ^ 2 + (xn * w⁻¹) ^ 2 := by
      rw [← JohnFrame.norm_alignedMap_symm M he R, hsl]
      exact norm_sq_symm_add he hw.ne' hDe hperp ha xn
    set X := ‖x‖ ^ 2
    have hX0 : 0 ≤ X := sq_nonneg _
    -- the tangential part
    have t1 : κ / 2 * ‖D.symm a‖ ^ 2 ≤ μ / 8 * X := by
      have h1 := hsym a ha
      have h2 : μ * (κ / 2 * ‖D.symm a‖ ^ 2) ≤ μ * (μ / 8 * X) := by
        have : μ * (κ / 2 * ‖D.symm a‖ ^ 2) = c₂ / 2 * (μ * h * ‖D.symm a‖ ^ 2) := by
          rw [hκ]; ring
        rw [this]
        have h3 : c₂ / 2 * (μ * h * ‖D.symm a‖ ^ 2) ≤ c₂ / 2 * (32 * n ^ 2 * (2 * X)) :=
          mul_le_mul_of_nonneg_left (h1.trans (by nlinarith)) (by positivity)
        refine h3.trans (le_of_eq ?_)
        linear_combination (X / 8) * hc₂n
      exact le_of_mul_le_mul_left h2 hμ
    -- the normal part
    set q := xn * w⁻¹ with hq
    have hq0 : 0 ≤ q := by positivity
    have hqw : q * w = xn := by rw [hq]; field_simp
    have hqn : q ≤ n * (n + 1) := by
      have : q * w ≤ n * (n + 1) * w := by
        rw [hqw]
        have := hxK x hx
        have : (n + 1 : ℝ) * cn ≤ (n + 1) * (n * w) := mul_le_mul_of_nonneg_left hcw (by positivity)
        linarith
      exact le_of_mul_le_mul_right this hw
    have hκq : κ * q ≤ c₂ * n * s * xn := by
      have : κ * q * w ≤ c₂ * n * s * xn * w := by
        rw [mul_assoc, hqw, hκ]
        have : h ≤ s * (n * w) := hhs.trans (mul_le_mul_of_nonneg_left hcw hs)
        have : c₂ * h * xn ≤ c₂ * (s * (n * w)) * xn :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hc₂0.le) hxn0
        linarith
      exact le_of_mul_le_mul_right this hw
    have t2 : κ / 2 * q ^ 2 ≤ μ / 4 * X := by
      have h1 : κ / 2 * q ^ 2 ≤ (n * (n + 1)) / 2 * (κ * q) := by
        have : κ * q * q ≤ κ * q * (n * (n + 1)) :=
          mul_le_mul_of_nonneg_left hqn (by positivity)
        have e1 : κ / 2 * q ^ 2 = κ * q * q / 2 := by ring
        have e2 : (n * (n + 1)) / 2 * (κ * q) = κ * q * (n * (n + 1)) / 2 := by ring
        rw [e1, e2]; linarith
      have h2 : (n * (n + 1)) / 2 * (κ * q) ≤ (n * (n + 1)) / 2 * (c₂ * n * s * xn) :=
        mul_le_mul_of_nonneg_left hκq (by positivity)
      have h3 : 2 * ρ * (s * (c₂ * n ^ 2 * (n + 1)) * xn) ≤ μ * ρ * X := by
        have := mul_le_mul_of_nonneg_left h2ρ (by positivity : 0 ≤ s * (c₂ * n ^ 2 * (n + 1)))
        have h4 : s * (c₂ * n ^ 2 * (n + 1)) * X ≤ μ * ρ * X := mul_le_mul_of_nonneg_right hs6 hX0
        calc 2 * ρ * (s * (c₂ * n ^ 2 * (n + 1)) * xn)
            = s * (c₂ * n ^ 2 * (n + 1)) * (2 * ρ * xn) := by ring
          _ ≤ s * (c₂ * n ^ 2 * (n + 1)) * X := this
          _ ≤ μ * ρ * X := h4
      have h5 : s * (c₂ * n ^ 2 * (n + 1)) * xn ≤ μ / 2 * X := by
        have : 2 * ρ * (s * (c₂ * n ^ 2 * (n + 1)) * xn) ≤ 2 * ρ * (μ / 2 * X) := by
          rw [show 2 * ρ * (μ / 2 * X) = μ * ρ * X by ring]; exact h3
        exact le_of_mul_le_mul_left this (by positivity)
      have : (n * (n + 1)) / 2 * (c₂ * n * s * xn) = (s * (c₂ * n ^ 2 * (n + 1)) * xn) / 2 := by
        ring
      linarith
    have t3 : δ * xn ≤ μ / 4 * X := by
      have hδs : δ ≤ s / 2 := by
        rw [hδ, div_le_iff₀ (by positivity)]
        have : s * cn ≤ s * ((n + 1) * cn) := by
          apply mul_le_mul_of_nonneg_left _ hs
          have : 0 ≤ (n : ℝ) * cn := by positivity
          linarith
        linarith
      have h1 : δ * xn ≤ s / 2 * xn := mul_le_mul_of_nonneg_right hδs hxn0
      have h2 : 2 * ρ * (s * xn) ≤ μ * ρ * X := by
        have := mul_le_mul_of_nonneg_left h2ρ hs
        have h4 : s * X ≤ μ * ρ * X := mul_le_mul_of_nonneg_right hs7 hX0
        calc 2 * ρ * (s * xn) = s * (2 * ρ * xn) := by ring
          _ ≤ s * X := this
          _ ≤ μ * ρ * X := h4
      have h3 : s * xn ≤ μ / 2 * X := by
        have : 2 * ρ * (s * xn) ≤ 2 * ρ * (μ / 2 * X) := by
          rw [show 2 * ρ * (μ / 2 * X) = μ * ρ * X by ring]; exact h2
        exact le_of_mul_le_mul_left this (by positivity)
      linarith
    rw [hM, mul_add]
    have : 0 ≤ μ * X := by positivity
    linarith

end MongeAmpere.BoundaryLocalization

end
