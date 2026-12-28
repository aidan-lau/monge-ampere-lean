/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.HalfDomainSetting
import MongeAmpere.Boundary.Pogorelov.AnisotropicBarrierOperator
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# [S] Prop. 6.1, Step 1: the barrier `w_{x₀}`

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §6, proof of Proposition 6.1, Step 1 (p. 24),
in the form of Remark 6.3 ("replace `x_n` by `(x - x₀) · ν_{x₀}`"). For a face point `x₀`
(`ρ_δ(x₀) = 0`, `|x₀| ≤ k`) with normal `ν = e - δ x₀` and `d(y) = ⟪y - x₀, ν⟫`:

  `w_{x₀}(y) = g(x₀) + Dg(x₀)(y - x₀) + ε |y - x₀|² + A (d² - K d)`,

with `ε = k⁴/8`, `K = 4/k` and `A = A(n, k)` large. Then (for `0 ≤ δ ≤ 1/2`)

* `w_{x₀} ≤ min(1, g)` on `Ω̄` (`stepOneBarrier_le_faceQuad`, `stepOneBarrier_le_one`), hence
  `w_{x₀} ≤ u` on `∂Ω`;
* `D²w_{x₀} = 2ε I + 2A ν ⊗ ν` (`inner_hessian_stepOneBarrier`), and the comparison
  `le_of_frontier_le_aniso` (which replaces Savin's `det D²w_{x₀} > 1`) gives

  `w_{x₀} ≤ u` in `Ω̄` (`stepOneBarrier_le`, Savin's "thus in `Ω`, `u ≥ w_{x₀}`").

Savin's barrier has `ε` "small" and the coefficient `ε^{1-n}`; we make both explicit. The
consequence used later is `faceTangent_sub_le` (Savin's `u ≥ u(x₀) + x₀ · (x - x₀) - C x_n`).
-/

public section

open Set Metric
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainPogorelov

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- `ε = k⁴/8` in the Step 1 barrier. -/
@[expose] noncomputable def barrierEps (k : ℝ) : ℝ := k ^ 4 / 8

/-- `K = 4/k` in the Step 1 barrier. -/
@[expose] noncomputable def barrierK (k : ℝ) : ℝ := 4 / k

/-- `A = n ((n/(2ε))^{n-1} + 1) + 1` in the Step 1 barrier. -/
@[expose] noncomputable def barrierA (n : ℕ) (k : ℝ) : ℝ :=
  n * ((n / (2 * barrierEps k)) ^ (n - 1) + 1) + 1

/-- Savin's Step 1 barrier `w_{x₀}(y) = g(x₀) + Dg(x₀)(y - x₀) + ε |y - x₀|² + A (d² - K d)`,
`d = ⟪y - x₀, e - δ x₀⟫` ([S] p. 24, in the form of Rem. 6.3). -/
@[expose] noncomputable def stepOneBarrier (n : ℕ) (δ k : ℝ) (e x₀ y : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  faceTangent e x₀ y + barrierEps k * ‖y - x₀‖ ^ 2 +
    barrierA n k * (⟪y - x₀, faceNormal δ e x₀⟫_ℝ ^ 2 -
      barrierK k * ⟪y - x₀, faceNormal δ e x₀⟫_ℝ)

theorem barrierEps_pos {k : ℝ} (hk : 0 < k) : 0 < barrierEps k := by
  unfold barrierEps; positivity

theorem barrierEps_le {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) : barrierEps k ≤ 1 / 8 := by
  unfold barrierEps
  have : k ^ 4 ≤ 1 := pow_le_one₀ hk.le hk1
  linarith

theorem one_le_barrierA (n : ℕ) {k : ℝ} (hk : 0 < k) : 1 ≤ barrierA n k := by
  unfold barrierA
  have := barrierEps_pos hk
  have : (0 : ℝ) ≤ n * ((n / (2 * barrierEps k)) ^ (n - 1) + 1) := by positivity
  linarith

/-- The Step 1 barrier as an anisotropic quadratic. -/
theorem stepOneBarrier_eq (δ k : ℝ) (e x₀ : E) :
    stepOneBarrier n δ k e x₀ = fun y =>
      (2 * barrierEps k / 2 * ‖y - x₀‖ ^ 2 + ⟪x₀ - ⟪x₀, e⟫_ℝ • e, y⟫_ℝ +
        (faceQuad e x₀ - ⟪x₀, x₀⟫_ℝ + ⟪x₀, e⟫_ℝ ^ 2 - barrierA n k * barrierK k ^ 2 / 4)) +
      barrierA n k * (⟪faceNormal δ e x₀, y⟫_ℝ +
        (-⟪faceNormal δ e x₀, x₀⟫_ℝ - barrierK k / 2)) ^ 2 := by
  funext y
  simp only [stepOneBarrier, faceTangent_def, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_comm e y, real_inner_comm (faceNormal δ e x₀) y,
    real_inner_comm (faceNormal δ e x₀) x₀]
  ring

/-- `D²w_{x₀}[v, v] = 2ε |v|² + 2A ⟪ν, v⟫²`. -/
theorem inner_hessian_stepOneBarrier (δ k : ℝ) (e x₀ x v : E) :
    ⟪hessian (stepOneBarrier n δ k e x₀) x v, v⟫_ℝ =
      2 * barrierEps k * ‖v‖ ^ 2 + 2 * barrierA n k * ⟪faceNormal δ e x₀, v⟫_ℝ ^ 2 := by
  rw [stepOneBarrier_eq]
  exact inner_hessian_aniso _ _ _ _ _ _ _ _ _

theorem contDiff_stepOneBarrier (δ k : ℝ) (e x₀ : E) :
    ContDiff ℝ 2 (stepOneBarrier n δ k e x₀) := by
  rw [stepOneBarrier_eq]
  have h1 := contDiff_quadratic (n := n) (m := 2) (2 * barrierEps k)
    (faceQuad e x₀ - ⟪x₀, x₀⟫_ℝ + ⟪x₀, e⟫_ℝ ^ 2 - barrierA n k * barrierK k ^ 2 / 4)
    (x₀ - ⟪x₀, e⟫_ℝ • e) x₀
  have h2 : ContDiff ℝ 2 fun y : E => barrierA n k * (⟪faceNormal δ e x₀, y⟫_ℝ +
      (-⟪faceNormal δ e x₀, x₀⟫_ℝ - barrierK k / 2)) ^ 2 :=
    contDiff_const.mul (((contDiff_const.inner ℝ contDiff_id).add contDiff_const).pow 2)
  exact h1.add h2

/-- Projection onto `e^⊥`: `⟪x - ⟪x,e⟫e, y - ⟪y,e⟫e⟫ = ⟪x, y⟫ - ⟪x,e⟫⟪y,e⟫` for `|e| = 1`. -/
theorem inner_proj_proj {e : E} (he : ‖e‖ = 1) (x y : E) :
    ⟪x - ⟪x, e⟫_ℝ • e, y - ⟪y, e⟫_ℝ • e⟫_ℝ = ⟪x, y⟫_ℝ - ⟪x, e⟫_ℝ * ⟪y, e⟫_ℝ := by
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he, real_inner_comm e x, real_inner_comm e y]
  ring

/-- `t/k - t²/2 ≤ 1 - k²/2` for `0 ≤ t ≤ k ≤ 1`. -/
theorem div_sub_sq_le {t k : ℝ} (ht : 0 ≤ t) (htk : t ≤ k) (hk : 0 < k) (hk1 : k ≤ 1) :
    t / k - t ^ 2 / 2 ≤ 1 - k ^ 2 / 2 := by
  have h1 : t / k ≤ 1 := (div_le_one hk).2 htk
  have h2 : (k - t) * (1 - (t + k) / 2 * k) ≥ 0 :=
    mul_nonneg (by linarith) (by nlinarith)
  have h3 : t / k = t * (1 / k) := by ring
  have hk' : k * (1 / k) = 1 := by field_simp
  nlinarith [mul_pos hk hk]

section Bounds

variable {δ k : ℝ} {e x₀ y : EuclideanSpace ℝ (Fin n)}

/-- `d(y) = ⟪y - x₀, ν⟫ ≥ 0` on `B^δ` for a face point `x₀`. -/
theorem inner_faceNormal_nonneg (hδ : 0 ≤ δ) (hx₀ : rhoDelta δ e x₀ = 0)
    (hy : rhoDelta δ e y ≤ 0) : 0 ≤ ⟪y - x₀, faceNormal δ e x₀⟫_ℝ := by
  rw [inner_faceNormal_eq, hx₀]
  have : 0 ≤ δ / 2 * ‖y - x₀‖ ^ 2 := by positivity
  linarith

/-- **`w_{x₀} ≤ g`** on `B^δ ∩ B_{1/k}`, for a face point `|x₀| ≤ k`, `0 ≤ δ ≤ 1/2`. -/
theorem stepOneBarrier_le_faceQuad (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hδ2 : δ ≤ 1 / 2)
    (hk : 0 < k) (hk1 : k ≤ 1) (hx₀ : rhoDelta δ e x₀ = 0) (hx₀k : ‖x₀‖ ≤ k)
    (hy : rhoDelta δ e y ≤ 0) (hyk : ‖y‖ ≤ 1 / k) :
    stepOneBarrier n δ k e x₀ y ≤ faceQuad e y := by
  set z := y - x₀ with hz
  set d := ⟪z, faceNormal δ e x₀⟫_ℝ with hd
  have hd0 : 0 ≤ d := inner_faceNormal_nonneg hδ hx₀ hy
  have hzle : ‖z‖ ≤ 2 / k := by
    have : k ≤ 1 / k := by rw [le_div_iff₀ hk]; nlinarith
    calc ‖z‖ ≤ ‖y‖ + ‖x₀‖ := norm_sub_le _ _
      _ ≤ 2 / k := by rw [show 2 / k = 1 / k + 1 / k by ring]; linarith
  have hdz : d ≤ ‖z‖ := by
    calc d ≤ ‖z‖ * ‖faceNormal δ e x₀‖ := real_inner_le_norm _ _
      _ = ‖z‖ := by rw [norm_faceNormal he hx₀, mul_one]
  -- `⟪z, e⟫ = d + δ ⟪z, x₀⟫`
  have hze : ⟪z, e⟫_ℝ = d + δ * ⟪z, x₀⟫_ℝ := by
    rw [hd, faceNormal_def, inner_sub_right, real_inner_smul_right]; ring
  have hzx : |δ * ⟪z, x₀⟫_ℝ| ≤ ‖z‖ / 2 := by
    rw [abs_mul, abs_of_nonneg hδ]
    have h1 := abs_real_inner_le_norm z x₀
    have h2 : ‖z‖ * ‖x₀‖ ≤ ‖z‖ := by
      have := mul_le_mul_of_nonneg_left (hx₀k.trans hk1) (norm_nonneg z)
      linarith
    nlinarith [abs_nonneg ⟪z, x₀⟫_ℝ, norm_nonneg z]
  have hg : ‖z‖ ^ 2 / 4 - d ^ 2 ≤ faceQuad e z := by
    refine faceQuad_ge ?_
    rw [hze]
    calc |d + δ * ⟪z, x₀⟫_ℝ| ≤ |d| + |δ * ⟪z, x₀⟫_ℝ| := abs_add_le _ _
      _ ≤ d + ‖z‖ / 2 := by rw [abs_of_nonneg hd0]; linarith
  have hsplit := faceQuad_eq_faceTangent_add e x₀ y
  have hε := barrierEps_le hk hk1
  have hε0 := barrierEps_pos hk
  have hA := one_le_barrierA n hk
  have hKd : (barrierA n k + 1) * d ≤ barrierA n k * barrierK k := by
    have hK : barrierK k = 4 / k := rfl
    have h1 : (barrierA n k + 1) * d ≤ (barrierA n k + 1) * (2 / k) :=
      mul_le_mul_of_nonneg_left (hdz.trans hzle) (by linarith)
    have h2 : (barrierA n k + 1) * (2 / k) ≤ barrierA n k * (4 / k) := by
      have : 0 < 2 / k := by positivity
      calc (barrierA n k + 1) * (2 / k) ≤ (2 * barrierA n k) * (2 / k) :=
            mul_le_mul_of_nonneg_right (by linarith) this.le
        _ = barrierA n k * (4 / k) := by ring
    rw [hK]; linarith
  have hfin : barrierEps k * ‖z‖ ^ 2 + barrierA n k * (d ^ 2 - barrierK k * d) ≤
      ‖z‖ ^ 2 / 4 - d ^ 2 := by
    have : barrierEps k * ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 / 8 := by nlinarith [sq_nonneg ‖z‖]
    nlinarith [mul_le_mul_of_nonneg_left hKd hd0]
  simp only [stepOneBarrier]
  rw [← hz, ← hd]
  linarith

/-- **`w_{x₀} ≤ 1`** on `B^δ ∩ B_{1/k}`, for a face point `|x₀| ≤ k`. -/
theorem stepOneBarrier_le_one (he : ‖e‖ = 1) (hδ : 0 ≤ δ) (hk : 0 < k) (hk1 : k ≤ 1)
    (hx₀ : rhoDelta δ e x₀ = 0) (hx₀k : ‖x₀‖ ≤ k) (hy : rhoDelta δ e y ≤ 0)
    (hyk : ‖y‖ ≤ 1 / k) : stepOneBarrier n δ k e x₀ y ≤ 1 := by
  set z := y - x₀ with hz
  set d := ⟪z, faceNormal δ e x₀⟫_ℝ with hd
  have hd0 : 0 ≤ d := inner_faceNormal_nonneg hδ hx₀ hy
  have hk' : k ≤ 1 / k := by rw [le_div_iff₀ hk]; nlinarith
  have hzle : ‖z‖ ≤ 2 / k := by
    calc ‖z‖ ≤ ‖y‖ + ‖x₀‖ := norm_sub_le _ _
      _ ≤ 2 / k := by rw [show 2 / k = 1 / k + 1 / k by ring]; linarith
  have hdz : d ≤ ‖z‖ := by
    calc d ≤ ‖z‖ * ‖faceNormal δ e x₀‖ := real_inner_le_norm _ _
      _ = ‖z‖ := by rw [norm_faceNormal he hx₀, mul_one]
  -- the tangent plane: `⟪P x₀, P y⟫ - |P x₀|²/2`
  set P : E → E := fun x => x - ⟪x, e⟫_ℝ • e with hP
  have hT : faceTangent e x₀ y = ⟪P x₀, P y⟫_ℝ - ‖P x₀‖ ^ 2 / 2 := by
    rw [hP]
    simp only
    rw [← real_inner_self_eq_norm_sq, inner_proj_proj he, inner_proj_proj he, faceTangent_def,
      faceQuad_def, real_inner_self_eq_norm_sq, inner_sub_right, inner_sub_left,
      real_inner_self_eq_norm_sq]
    ring
  have hPn : ∀ x, ‖P x‖ ≤ ‖x‖ := by
    intro x
    have h1 : ‖P x‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hP]
      simp only
      rw [inner_proj_proj he, real_inner_self_eq_norm_sq]; ring
    have : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [sq_nonneg ⟪x, e⟫_ℝ]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  set t := ‖P x₀‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have htk : t ≤ k := (hPn x₀).trans hx₀k
  have hPy : ‖P y‖ ≤ 1 / k := (hPn y).trans hyk
  have hT1 : faceTangent e x₀ y ≤ t / k - t ^ 2 / 2 := by
    rw [hT]
    have h1 := real_inner_le_norm (P x₀) (P y)
    have h2 : t * ‖P y‖ ≤ t * (1 / k) := mul_le_mul_of_nonneg_left hPy ht0
    rw [← ht] at h1
    have : t / k = t * (1 / k) := by ring
    linarith
  have hT2 := div_sub_sq_le ht0 htk hk hk1
  have hε : barrierEps k * ‖z‖ ^ 2 ≤ k ^ 2 / 2 := by
    have h1 : ‖z‖ ^ 2 ≤ (2 / k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzle 2
    have h2 : barrierEps k * (2 / k) ^ 2 = k ^ 2 / 2 := by
      unfold barrierEps; field_simp; ring
    have := barrierEps_pos hk
    nlinarith
  have hA := one_le_barrierA n hk
  have hdK : d ≤ barrierK k := by
    have : 2 / k ≤ 4 / k := by gcongr; norm_num
    exact hdz.trans (hzle.trans this)
  have hAd : barrierA n k * (d ^ 2 - barrierK k * d) ≤ 0 := by
    have : d ^ 2 - barrierK k * d ≤ 0 := by nlinarith
    nlinarith
  simp only [stepOneBarrier]
  rw [← hz, ← hd]
  linarith

end Bounds

/-- **[S] Prop. 6.1, Step 1, the barrier comparison** (in the form of Rem. 6.3). Under
`HalfDomainSetting` with `δ ≤ 1/2`, for every face point `x₀` (`ρ_δ(x₀) = 0`) with `|x₀| ≤ k`,
`w_{x₀} ≤ u` on `Ω̄`. -/
theorem stepOneBarrier_le {δ k : ℝ} {e : E} {Ω V : Set E} {u : E → ℝ}
    (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) {x₀ : E}
    (hx₀ : rhoDelta δ e x₀ = 0) (hx₀k : ‖x₀‖ ≤ k) :
    ∀ y ∈ closure Ω, stepOneBarrier n δ k e x₀ y ≤ u y := by
  have hk := h.k_pos
  have hε := barrierEps_pos hk
  have hu2 : ContDiffOn ℝ 2 u Ω :=
    (h.contDiffOn.mono (subset_closure.trans h.closure_subset)).of_le (by norm_num)
  have hA : 2 * (n : ℝ) * (((n : ℝ) / (2 * barrierEps k)) ^ (n - 1) + 1) ≤
      2 * barrierA n k := by
    have h0 : barrierA n k = n * ((n / (2 * barrierEps k)) ^ (n - 1) + 1) + 1 := rfl
    rw [h0]; linarith
  refine le_of_frontier_le_aniso (ε := 2 * barrierEps k) (A := 2 * barrierA n k)
    (ν := faceNormal δ e x₀) h.isOpen h.isBounded h.continuousOn hu2
    h.convexOn_Ω h.det_eq (contDiff_stepOneBarrier δ k e x₀)
    (norm_faceNormal h.norm_e hx₀) (by positivity) hA
    (fun x v => inner_hessian_stepOneBarrier δ k e x₀ x v) ?_
  · intro y hy
    have hyc := frontier_subset_closure hy
    have hyρ := h.rhoDelta_nonpos_of_mem_closure hyc
    have hyk := h.norm_le_of_mem_closure hyc
    have h1 := stepOneBarrier_le_faceQuad (n := n) h.norm_e h.delta_nonneg hδ2 hk h.k_le_one hx₀
      hx₀k hyρ hyk
    have h2 := stepOneBarrier_le_one (n := n) h.norm_e h.delta_nonneg hk h.k_le_one hx₀ hx₀k
      hyρ hyk
    exact (le_min h2 h1).trans (h.lower y hy)

/-- **Consequence of Step 1** ([S] p. 24: `u ≥ u(x₀) + x₀ · (x - x₀) - C x_n`):
`u(y) ≥ g(x₀) + Dg(x₀)(y - x₀) + ε |y - x₀|² - A K ⟪y - x₀, ν⟫` on `Ω̄`. -/
theorem faceTangent_sub_le {δ k : ℝ} {e : E} {Ω V : Set E} {u : E → ℝ}
    (h : HalfDomainSetting δ k e Ω V u) (hδ2 : δ ≤ 1 / 2) {x₀ : E}
    (hx₀ : rhoDelta δ e x₀ = 0) (hx₀k : ‖x₀‖ ≤ k) {y : E} (hy : y ∈ closure Ω) :
    faceTangent e x₀ y + barrierEps k * ‖y - x₀‖ ^ 2 -
      barrierA n k * barrierK k * ⟪y - x₀, faceNormal δ e x₀⟫_ℝ ≤ u y := by
  have h1 := stepOneBarrier_le h hδ2 hx₀ hx₀k y hy
  have hA := one_le_barrierA n h.k_pos
  have : 0 ≤ barrierA n k * ⟪y - x₀, faceNormal δ e x₀⟫_ℝ ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  simp only [stepOneBarrier] at h1
  nlinarith

end MongeAmpere.HalfDomainPogorelov

end
