/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.NearUnitDensity.GradientNearMinimum
public import MongeAmpere.Section.NearUnitDensity.GeometricShrinking
import MongeAmpere.Section.NearUnitDensity.CompactContainment
import MongeAmpere.Convex.ClosureConvexEnvelope
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Lemma 7 (i), (ii): the shape of small sections at the minimum

Lemma 7 (i), (ii) (`w2p:lem:7.i`, `w2p:lem:7.ii`) and the steps `w2p:lem7:step1`–`step3` of part
(ii). Part (iii) is not treated here.

The constants `c = c_{ρ₂}`, `C₁ = C_P(n, ρ₂)`, `μ₇ = c ρ₂²/4` and
`C₇ = n (2C₁/c)^{1/2} + n² + C₁ c^{-3/2}` depend on the constant `C_P` of Lemma M; the results are
stated for every `CP` satisfying the conclusion of Lemma M (`IsModelFamily CP n`).
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- `μ₇ = c ρ₂²/4` (before Lemma 7). -/
noncomputable def lem7μ (CP : ℝ → ℝ) (n : ℕ) : ℝ := sectC CP n * sectRho₂ n ^ 2 / 4

/-- `C₇ = n (2C₁/c)^{1/2} + n² + C₁ c^{-3/2}` (before Lemma 7); `c^{-3/2}` is written
`((c^{1/2})³)⁻¹`. -/
noncomputable def lem7C (CP : ℝ → ℝ) (n : ℕ) : ℝ :=
  n * Real.sqrt (2 * sectC₁ CP n / sectC CP n) + n ^ 2 +
    sectC₁ CP n * (Real.sqrt (sectC CP n) ^ 3)⁻¹

theorem IsModelFamily.sq_le_lem7C [NeZero n] {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) :
    (n : ℝ) ^ 2 ≤ lem7C CP n := by
  have := hCP.c_pos; have := hCP.one_le_C₁
  have : 0 ≤ sectC₁ CP n * (Real.sqrt (sectC CP n) ^ 3)⁻¹ := by positivity
  have : 0 ≤ (n : ℝ) * Real.sqrt (2 * sectC₁ CP n / sectC CP n) := by positivity
  unfold lem7C; linarith

/-- A minimum point of `u` over `closure Ω` is a critical point and lies in `Ω_{2ρ₂}`
(Lemma N(b)). -/
theorem NearUnitSolution.min_point (hn : 2 ≤ n) {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ}
    (h : NearUnitSolution Ω u ε) {xs : E n} (hxs : xs ∈ Ω) (hmin : ∀ x ∈ closure Ω, u xs ≤ u x) :
    gradient u xs = 0 ∧ 2 * sectRho₂ n < infDist xs (frontier Ω) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨?_, ?_⟩
  · have hloc : IsLocalMin u xs :=
      Filter.eventually_of_mem (h.isOpen.mem_nhds hxs) fun x hx => hmin x (subset_closure hx)
    simp [gradient, hloc.fderiv_eq_zero]
  · obtain ⟨y, hy, -, -, -, hle, -⟩ := h.exists_min hn
    refine h.two_mul_sectRho₂_lt hxs ?_
    have := hmin y (subset_closure hy)
    have := sectM₁_pos n
    linarith

/-- **Lemma 7 (i)** (`w2p:lem:7.i`) for a constant `C_P` satisfying the conclusion of Lemma M:
let `(Ω, u)` satisfy `(H_ε)`, `w = w_Ω`, `x_*` the minimum point of `u` and `M = D²w(x_*)`. Then
`det M = 1` and `4c I ≤ M ≤ C₁ I`; moreover `B_{ρ₂}(x_*) ⊆ Ω_{ρ₂}`. Graph dependencies:
`w2p:lem:N.b`, `w2p:eq:unifconv`. -/
theorem model_hessian_at_minimum_bounds (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n)
    {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (h : NearUnitSolution Ω u ε) {w : (E n) → ℝ} (hw : IsModelSolution Ω w)
    {xs : E n} (hxs : xs ∈ Ω) (hmin : ∀ x ∈ closure Ω, u xs ≤ u x) :
    (fderiv ℝ (gradient w) xs).det = 1 ∧
      (∀ v : E n, 4 * sectC CP n * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient w) xs v, v⟫ ∧
        ⟪fderiv ℝ (gradient w) xs v, v⟫ ≤ sectC₁ CP n * ‖v‖ ^ 2) ∧
      ball xs (sectRho₂ n) ⊆ {x ∈ Ω | sectRho₂ n < infDist x (frontier Ω)} := by
  have : NeZero n := ⟨by omega⟩
  have hρ₂ := sectRho₂_pos n
  obtain ⟨-, hd⟩ := h.min_point hn hxs hmin
  have hball : ball xs (sectRho₂ n) ⊆ {x ∈ Ω | sectRho₂ n < infDist x (frontier Ω)} :=
    ball_subset_closedBall.trans
      (closedBall_subset_innerParallel h.isOpen hρ₂ ⟨hxs, by linarith⟩)
  obtain ⟨hwb, -⟩ := (hCP.2 Ω h.isOpen h.convex h.ball_subset h.subset_ball).2 w hw
  exact ⟨hw.2.2.2.1 xs hxs, fun v => model_hessian_bounds h.isOpen hw hwb hρ₂ hCP.one_le_C₁ xs
    (hball (mem_ball_self hρ₂)) v, hball⟩

/-- Consequences of `θ ≤ 1/2` in Lemma 7 (ii): `C₇² ε ≤ μ/4`, hence `ε ≤ μ` and
`η = ε n²/2 ≤ μ/8`. -/
theorem lem7_eps_le [NeZero n] {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {ε μ : ℝ} (hε : 0 < ε)
    (hμ : 0 < μ) (hθ : lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ)) ≤ 1 / 2) :
    ε ≤ μ / 4 ∧ ε * n ^ 2 / 2 ≤ μ / 8 := by
  have hC := hCP.sq_le_lem7C
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
  set C := lem7C CP n
  have hC0 : 0 ≤ C := by linarith
  have h1 : C * Real.sqrt (ε / μ) ≤ 1 / 2 := by
    have := Real.sqrt_nonneg μ
    nlinarith [mul_nonneg hC0 this]
  have h2 : C ^ 2 * (ε / μ) ≤ 1 / 4 := by
    have hs : (C * Real.sqrt (ε / μ)) ^ 2 = C ^ 2 * (ε / μ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    rw [← hs]
    have : 0 ≤ C * Real.sqrt (ε / μ) := by positivity
    nlinarith
  rw [← mul_div_assoc, div_le_iff₀ hμ] at h2
  have hCn : (n : ℝ) ^ 2 ≤ C ^ 2 := by nlinarith
  constructor <;> nlinarith

/-- **Lemma 7 (ii), Step 1** (`w2p:lem7:step1`). In the situation of Lemma 7 (ii), with
`b = ∇w(x_*)`, `M = D²w(x_*)`, `Q(z) = z·Mz/2` and `η = ε n²/2`: `|b| ≤ n (2 C₁ ε)^{1/2}` and,
for `|z| < ρ₂`, `u(x_* + z) - u(x_*) = Q(z) + b·z + e(z)` with `|e(z)| ≤ 2η + C₁|z|³/6`.
Graph dependencies: `w2p:lem:4.d`, `w2p:lemG:step2`, `w2p:lem:model`, `w2p:lem:7.i`. -/
theorem lem7_step1 (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (h : NearUnitSolution Ω u ε) {w : (E n) → ℝ} (hw : IsModelSolution Ω w)
    {xs : E n} (hxs : xs ∈ Ω) (hmin : ∀ x ∈ closure Ω, u xs ≤ u x) {μ : ℝ} (hμ : 0 < μ)
    (hμ₇ : μ ≤ lem7μ CP n)
    (hθ : lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ)) ≤ 1 / 2) :
    ‖gradient w xs‖ ≤ n * Real.sqrt (2 * sectC₁ CP n * ε) ∧
      ∀ z : E n, ‖z‖ < sectRho₂ n →
        |u (xs + z) - u xs -
            (1 / 2 * ⟪fderiv ℝ (gradient w) xs z, z⟫ + ⟪gradient w xs, z⟫)| ≤
          2 * (ε * n ^ 2 / 2) + sectC₁ CP n * ‖z‖ ^ 3 / 6 := by
  have : NeZero n := ⟨by omega⟩
  set ρ₂ := sectRho₂ n
  set C₁ := sectC₁ CP n
  have hρ₂0 : 0 < ρ₂ := sectRho₂_pos n
  have hC₁1 : 1 ≤ C₁ := hCP.one_le_C₁
  have hc0 := hCP.c_pos
  have hc4 := hCP.c_le
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hε0 := h.eps_pos
  obtain ⟨hgu, -⟩ := h.min_point hn hxs hmin
  obtain ⟨-, -, hball⟩ := model_hessian_at_minimum_bounds hn hCP h hw hxs hmin
  obtain ⟨hwb, hw3b⟩ := (hCP.2 Ω h.isOpen h.convex h.ball_subset h.subset_ball).2 w hw
  obtain ⟨-, hη8⟩ := lem7_eps_le hCP hε0 hμ hθ
  set η := ε * n ^ 2 / 2 with hη
  have hη0 : 0 < η := by positivity
  have hPΩ : ball xs ρ₂ ⊆ Ω := fun x hx => (hball hx).1
  have habs := h.abs_sub_model_le hn hw
  refine ⟨?_, ?_⟩
  · -- the argument of Lemma G, Step 2, with `y₁ = x_*`
    have hw2 : ContDiffOn ℝ 2 w (ball xs ρ₂) := (hw.2.1.of_le (by norm_num)).mono hPΩ
    have hwC : ∀ y ∈ ball xs ρ₂, ∀ v : E n, fderiv ℝ (fderiv ℝ w) y v v ≤ C₁ * ‖v‖ ^ 2 :=
      fun y hy v => by
        rw [fderiv_fderiv_eq_inner]
        exact (model_hessian_bounds h.isOpen hw hwb hρ₂0 hC₁1 y (hball hy) v).2
    have hηρ : η ≤ ρ₂ ^ 2 / 64 := by
      have : μ ≤ sectC CP n * ρ₂ ^ 2 / 4 := hμ₇
      nlinarith [sq_nonneg ρ₂]
    have ht : 2 * Real.sqrt (η / C₁) < ρ₂ := by
      have : Real.sqrt (η / C₁) ≤ ρ₂ / 8 := by
        rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by linarith)]
        nlinarith [sq_nonneg ρ₂]
      linarith
    have key := norm_gradient_sub_le h.convexOn hxs (h.differentiableAt hn hxs) isOpen_ball
      hPΩ subset_rfl hw2 hwC habs hη0 (by linarith) ht
    rw [hgu, zero_sub, norm_neg] at key
    refine key.trans (le_of_eq ?_)
    rw [show C₁ * (ε * (n : ℝ) ^ 2 / 2) = (n / 2) ^ 2 * (2 * C₁ * ε) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  · intro z hz
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, xs + t • z ∈ ball xs ρ₂ := fun t ht => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ < ρ₂ := by rw [one_mul]; exact hz
    have hC : ∀ t ∈ Icc (0 : ℝ) 1,
        |fderiv ℝ (fderiv ℝ (fderiv ℝ w)) (xs + t • z) z z z| ≤ C₁ * ‖z‖ ^ 3 := fun t ht =>
      abs_fderiv3_le (le_trans zero_le_one hCP.one_le_C₁) (hw3b ρ₂ hρ₂0 _ (hball (hseg t ht))) z
    have htay := abs_sub_taylor_two_le_of_third_deriv isOpen_ball (hw.2.1.mono hPΩ) hseg hC
    rw [← inner_gradient_left, fderiv_fderiv_eq_inner] at htay
    have hxz : xs + z ∈ Ω := hPΩ (by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩)
    have h1 := habs xs hxs
    have h2 := habs (xs + z) hxz
    rw [abs_le] at h1 h2 htay ⊢
    constructor <;> linarith [htay.1, htay.2]

/-- **Lemma 7 (ii), Step 2** (`w2p:lem7:step2`). In the situation of Lemma 7 (ii), with
`s = (μ/c)^{1/2}`: `s ≤ ρ₂/2` and `|u(x_* + z) - u(x_*) - Q(z)| ≤ θ μ` for `|z| ≤ s`.
Graph dependency: `w2p:lem7:step1`. -/
theorem lem7_step2 (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (h : NearUnitSolution Ω u ε) {w : (E n) → ℝ} (hw : IsModelSolution Ω w)
    {xs : E n} (hxs : xs ∈ Ω) (hmin : ∀ x ∈ closure Ω, u xs ≤ u x) {μ : ℝ} (hμ : 0 < μ)
    (hμ₇ : μ ≤ lem7μ CP n)
    (hθ : lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ)) ≤ 1 / 2) :
    Real.sqrt (μ / sectC CP n) ≤ sectRho₂ n / 2 ∧
      ∀ z : E n, ‖z‖ ≤ Real.sqrt (μ / sectC CP n) →
        |u (xs + z) - u xs - 1 / 2 * ⟪fderiv ℝ (gradient w) xs z, z⟫| ≤
          lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ)) * μ := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hb, he⟩ := lem7_step1 hn hCP h hw hxs hmin hμ hμ₇ hθ
  set ρ₂ := sectRho₂ n
  set C₁ := sectC₁ CP n
  set c := sectC CP n
  have hρ₂0 : 0 < ρ₂ := sectRho₂_pos n
  have hC₁1 : 1 ≤ C₁ := hCP.one_le_C₁
  have hc0 : 0 < c := hCP.c_pos
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hε0 := h.eps_pos
  obtain ⟨hεμ, -⟩ := lem7_eps_le hCP hε0 hμ hθ
  set s := Real.sqrt (μ / c) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = μ / c := Real.sq_sqrt (by positivity)
  have hsρ : s ≤ ρ₂ / 2 := by
    rw [hs, Real.sqrt_le_left (by positivity), div_le_iff₀ hc0]
    have : μ ≤ c * ρ₂ ^ 2 / 4 := hμ₇
    nlinarith
  refine ⟨hsρ, fun z hz => ?_⟩
  have hzρ : ‖z‖ < ρ₂ := by linarith
  have hez := he z hzρ
  set b := gradient w xs
  -- the three error terms
  have hbz : |⟪b, z⟫| ≤ n * Real.sqrt (2 * C₁ / c) * Real.sqrt (ε * μ) := by
    calc |⟪b, z⟫| ≤ ‖b‖ * ‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ (n * Real.sqrt (2 * C₁ * ε)) * s :=
          mul_le_mul hb hz (norm_nonneg _) (by positivity)
      _ = n * Real.sqrt (2 * C₁ / c) * Real.sqrt (ε * μ) := by
          rw [hs, mul_assoc, ← Real.sqrt_mul (by positivity), mul_assoc (n : ℝ),
            ← Real.sqrt_mul (by positivity)]
          congr 2
          field_simp
  have hεn : 2 * (ε * n ^ 2 / 2) ≤ n ^ 2 * Real.sqrt (ε * μ) := by
    have : ε ≤ Real.sqrt (ε * μ) := by
      rw [Real.le_sqrt hε0.le (by positivity)]
      nlinarith
    nlinarith [sq_nonneg (n : ℝ)]
  have hz3 : C₁ * ‖z‖ ^ 3 / 6 ≤ C₁ * (Real.sqrt c ^ 3)⁻¹ * (Real.sqrt μ * μ) := by
    have hsc : s = Real.sqrt μ / Real.sqrt c := by rw [hs, Real.sqrt_div' _ hc0.le]
    have hz3' : ‖z‖ ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hz 3
    have hs3 : s ^ 3 = (Real.sqrt c ^ 3)⁻¹ * (Real.sqrt μ * μ) := by
      rw [hsc, div_pow]
      have : Real.sqrt μ ^ 3 = Real.sqrt μ * μ := by
        rw [pow_succ', Real.sq_sqrt hμ.le]
      rw [this]; ring
    have : 0 ≤ C₁ * s ^ 3 := by positivity
    calc C₁ * ‖z‖ ^ 3 / 6 ≤ C₁ * s ^ 3 / 6 := by gcongr
      _ ≤ C₁ * s ^ 3 := by linarith
      _ = _ := by rw [hs3]; ring
  have hθμ : lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ)) * μ =
      lem7C CP n * (Real.sqrt μ * μ + Real.sqrt (ε * μ)) := by
    have : Real.sqrt (ε / μ) * μ = Real.sqrt (ε * μ) := by
      rw [show ε * μ = ε / μ * μ ^ 2 by field_simp, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hμ.le]
    rw [mul_assoc, add_mul, this]
  rw [hθμ]
  unfold lem7C
  have hA : 0 ≤ (n : ℝ) * Real.sqrt (2 * C₁ / c) := by positivity
  have hB : 0 ≤ C₁ * (Real.sqrt c ^ 3)⁻¹ := by positivity
  have hm := Real.sqrt_nonneg (ε * μ)
  have hm' : 0 ≤ Real.sqrt μ * μ := by positivity
  rw [abs_le] at hez hbz ⊢
  constructor <;>
  nlinarith [mul_nonneg hA hm', mul_nonneg hB hm, mul_nonneg (sq_nonneg (n : ℝ)) hm']

/-- **Lemma 7 (ii), Step 3** (`w2p:lem7:step3`): the inclusions of Lemma 7 (ii). With
`s = (μ/c)^{1/2}`: `closure S_μ(x_*) ⊆ B_s(x_*) ⊆ B_{ρ₂/2}(x_*) ⊆ Ω` and
`{Q < (1-θ)μ} ⊆ S_μ(x_*) - x_* ⊆ {Q < (1+θ)μ}`. Graph dependencies: `w2p:lem7:step2`,
`w2p:lem:7.i`. -/
theorem lem7_step3 (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {Ω : Set (E n)}
    {u : (E n) → ℝ} {ε : ℝ} (h : NearUnitSolution Ω u ε) {w : (E n) → ℝ} (hw : IsModelSolution Ω w)
    {xs : E n} (hxs : xs ∈ Ω) (hmin : ∀ x ∈ closure Ω, u xs ≤ u x) {μ : ℝ} (hμ : 0 < μ)
    (hμ₇ : μ ≤ lem7μ CP n)
    (hθ : lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ)) ≤ 1 / 2) :
    {z : E n | 1 / 2 * ⟪fderiv ℝ (gradient w) xs z, z⟫ <
        (1 - lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ))) * μ} ⊆
      (fun x => x - xs) '' sectionAt Ω u xs μ ∧
    (fun x => x - xs) '' sectionAt Ω u xs μ ⊆
      {z : E n | 1 / 2 * ⟪fderiv ℝ (gradient w) xs z, z⟫ <
        (1 + lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ))) * μ} ∧
    closure (sectionAt Ω u xs μ) ⊆ ball xs (Real.sqrt (μ / sectC CP n)) ∧
    ball xs (Real.sqrt (μ / sectC CP n)) ⊆ ball xs (sectRho₂ n / 2) ∧
    ball xs (sectRho₂ n / 2) ⊆ Ω := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨hsρ, herr⟩ := lem7_step2 hn hCP h hw hxs hmin hμ hμ₇ hθ
  obtain ⟨-, hM, hball⟩ := model_hessian_at_minimum_bounds hn hCP h hw hxs hmin
  obtain ⟨hgu, -⟩ := h.min_point hn hxs hmin
  set ρ₂ := sectRho₂ n
  set c := sectC CP n
  set θ := lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ)) with hθdef
  set M := fderiv ℝ (gradient w) xs
  have hρ₂0 : 0 < ρ₂ := sectRho₂_pos n
  have hc0 : 0 < c := hCP.c_pos
  have hθ0 : 0 ≤ θ := by
    have h1 := hCP.sq_le_lem7C
    have : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    exact mul_nonneg (by linarith) (by positivity)
  set s := Real.sqrt (μ / c) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hss : s ^ 2 = μ / c := Real.sq_sqrt (by positivity)
  have hΩρ : ball xs ρ₂ ⊆ Ω := fun x hx => (hball hx).1
  have hρΩ : ball xs (ρ₂ / 2) ⊆ Ω := (ball_subset_ball (by linarith)).trans hΩρ
  have hsub : ball xs s ⊆ ball xs (ρ₂ / 2) := ball_subset_ball hsρ
  have hQ : ∀ z : E n, 2 * c * ‖z‖ ^ 2 ≤ 1 / 2 * ⟪M z, z⟫ := fun z => by
    have := (hM z).1; linarith
  have hsec : ∀ x, x ∈ sectionAt Ω u xs μ ↔ x ∈ Ω ∧ u x < u xs + μ := fun x => by
    simp [sectionAt, hgu]
  -- on the sphere `|z| = s`, `u(x_* + z) - u(x_*) > μ`
  have hsphere : ∀ z : E n, ‖z‖ = s → μ < u (xs + z) - u xs := fun z hz => by
    have h1 := abs_le.1 (herr z hz.le)
    have h2 := hQ z
    rw [hz, hss, show 2 * c * (μ / c) = 2 * μ by field_simp] at h2
    nlinarith
  -- `closure S_μ(x_*) ⊆ B_s(x_*)`
  have hcl : closure (sectionAt Ω u xs μ) ⊆ ball xs s := by
    intro x hx
    obtain ⟨hxcl, hxu⟩ := closure_sectionAt_subset h.cont xs μ hx
    rw [hgu, inner_zero_left, add_zero] at hxu
    rw [mem_ball, dist_eq_norm]
    by_contra hcon
    push Not at hcon
    set d := ‖x - xs‖
    have hd0 : 0 < d := hs0.trans_le hcon
    set l := s / d with hl
    have hl0 : 0 ≤ l := by positivity
    have hl1 : l ≤ 1 := (div_le_one hd0).2 hcon
    set z := l • (x - xs) with hz
    have hzn : ‖z‖ = s := by
      rw [hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg hl0, hl, div_mul_cancel₀ _ hd0.ne']
    have hconv := h.convexOn_closure.2 (subset_closure hxs) hxcl (by linarith : 0 ≤ 1 - l) hl0
      (by ring)
    rw [show (1 - l) • xs + l • x = xs + z by rw [hz]; module] at hconv
    simp only [smul_eq_mul] at hconv
    have := hsphere z hzn
    nlinarith
  refine ⟨?_, ?_, hcl, hsub, hρΩ⟩
  · intro z hz
    have hz' : 1 / 2 * ⟪M z, z⟫ < (1 - θ) * μ := hz
    have hzs : ‖z‖ < s := by
      have h2 := hQ z
      have : 2 * c * ‖z‖ ^ 2 < μ := by nlinarith
      have : ‖z‖ ^ 2 < s ^ 2 := by rw [hss, lt_div_iff₀ hc0]; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hs0.le this
    have hxz : xs + z ∈ Ω := hρΩ (hsub (by simpa using hzs))
    have h1 := abs_le.1 (herr z hzs.le)
    refine ⟨xs + z, (hsec _).2 ⟨hxz, ?_⟩, by abel⟩
    nlinarith
  · rintro _ ⟨x, hx, rfl⟩
    have hxs' : x ∈ ball xs s := hcl (subset_closure hx)
    rw [mem_ball, dist_eq_norm] at hxs'
    have hu := ((hsec x).1 hx).2
    have h1 := abs_le.1 (herr (x - xs) hxs'.le)
    rw [add_sub_cancel] at h1
    change 1 / 2 * ⟪M (x - xs), x - xs⟫ < (1 + θ) * μ
    nlinarith

/-- **Lemma 7 (ii)** (`w2p:lem:7.ii`) for a constant `C_P` satisfying the conclusion of
Lemma M: let `(Ω, u)` satisfy `(H_ε)`, `w = w_Ω`, `x_*` the minimum point of `u`,
`M = D²w(x_*)`, `Q(z) = z·Mz/2`, `0 < μ ≤ μ₇` and `θ = C₇(μ^{1/2} + (ε/μ)^{1/2}) ≤ 1/2`. Then
`{Q < (1-θ)μ} ⊆ S_μ(x_*) - x_* ⊆ {Q < (1+θ)μ}` and `closure S_μ(x_*) ⊆ B_{ρ₂/2}(x_*) ⊆ Ω`.
Graph dependency: `w2p:lem7:step3`. -/
theorem section_ellipsoid_inclusions (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n)
    {Ω : Set (E n)} {u : (E n) → ℝ} {ε : ℝ} (h : NearUnitSolution Ω u ε) {w : (E n) → ℝ}
    (hw : IsModelSolution Ω w) {xs : E n} (hxs : xs ∈ Ω) (hmin : ∀ x ∈ closure Ω, u xs ≤ u x)
    {μ : ℝ} (hμ : 0 < μ) (hμ₇ : μ ≤ lem7μ CP n)
    (hθ : lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ)) ≤ 1 / 2) :
    {z : E n | 1 / 2 * ⟪fderiv ℝ (gradient w) xs z, z⟫ <
        (1 - lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ))) * μ} ⊆
      (fun x => x - xs) '' sectionAt Ω u xs μ ∧
    (fun x => x - xs) '' sectionAt Ω u xs μ ⊆
      {z : E n | 1 / 2 * ⟪fderiv ℝ (gradient w) xs z, z⟫ <
        (1 + lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ))) * μ} ∧
    closure (sectionAt Ω u xs μ) ⊆ ball xs (sectRho₂ n / 2) ∧ ball xs (sectRho₂ n / 2) ⊆ Ω := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lem7_step3 hn hCP h hw hxs hmin hμ hμ₇ hθ
  exact ⟨h1, h2, h3.trans h4, h5⟩

end MongeAmpere

end
