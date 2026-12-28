/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.InteriorRegularity.LocalHolderClass
public import MongeAmpere.Elliptic.LinearDirichlet.InteriorSchauderScaled
public import MongeAmpere.Dirichlet.Smooth.Continuity.C2AlphaCompactness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Difference quotients and the interior Schauder estimate

Generic difference-quotient step of the interior regularity bootstrap of the
proof of (F7).
`dq u e s x = (u (x + s e) - u x) / s`. If the difference quotients `dq u e s`, `0 < s < s₀`,
solve linear equations `a_s : D²(dq u e s) = F_s` on `B_{3r/4}(x₀)` with uniformly elliptic,
uniformly `C^β` coefficients and uniformly `C^β` right-hand sides, the rescaled interior
Schauder estimate (`exists_hasC2AlphaBound_of_nondivergence_rhs_ball`) bounds them uniformly in
`C^{2,β}(B_{r/2}(x₀))`, and the compactness lemma `exists_limit_of_hasC2AlphaBound` gives
`∂_e u ∈ C^{2,β}(B_{r/4}(x₀))` together with pointwise convergence of `D²(dq u e σ_k)`.

## Main results

* `dq`, `abs_dq_le`, `cAlphaBound_dq`: sup and Hölder bounds of difference quotients;
  `fderiv_fderiv_dq`, `tendsto_dq`.
* `hasC2AlphaBound_mono`, `hasC2AlphaBound_congr_dq`, `hasC2AlphaBound_dq`.
* `coeff_bound_of_cAlphaBound`: the coefficient bound in the form used by the Schauder estimate.
* `exists_dir_of_dq`: the limit step.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The difference quotient `(u (x + s e) - u x) / s`. -/
noncomputable def dq (u : (E n) → ℝ) (e : E n) (s : ℝ) (x : E n) : ℝ :=
  s⁻¹ * (u (x + s • e) - u x)

/-! ### Mean value bounds -/

theorem abs_sub_le_of_dir {φ : (E n) → ℝ} {x e : E n} {s L : ℝ} (hs : 0 ≤ s)
    (hd : ∀ t ∈ Icc 0 s, DifferentiableAt ℝ φ (x + t • e))
    (hb : ∀ t ∈ Icc 0 s, |fderiv ℝ φ (x + t • e) e| ≤ L) :
    |φ (x + s • e) - φ x| ≤ L * s := by
  have hder : ∀ t ∈ Icc 0 s, HasDerivWithinAt (fun t : ℝ => φ (x + t • e))
      (fderiv ℝ φ (x + t • e) e) (Icc 0 s) t := fun t ht => by
    have hl : HasDerivAt (fun t : ℝ => x + t • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add x
    exact ((hd t ht).hasFDerivAt.comp_hasDerivAt t hl).hasDerivWithinAt
  have := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le hder
    (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht) (left_mem_Icc.2 hs)
    (right_mem_Icc.2 hs)
  simpa [Real.norm_eq_abs, abs_of_nonneg hs] using this

theorem mem_ball_of_dir {x₀ x e : E n} {ρ R s t : ℝ} (hx : x ∈ ball x₀ ρ) (ht : t ∈ Icc 0 s)
    (hR : ρ + s * ‖e‖ ≤ R) : x + t • e ∈ ball x₀ R := by
  rw [mem_ball] at hx ⊢
  have h1 : dist (x + t • e) x₀ ≤ dist x x₀ + t * ‖e‖ := by
    calc dist (x + t • e) x₀ ≤ dist (x + t • e) x + dist x x₀ := dist_triangle _ _ _
      _ = t * ‖e‖ + dist x x₀ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      _ = dist x x₀ + t * ‖e‖ := by ring
  have h2 : t * ‖e‖ ≤ s * ‖e‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
  linarith

theorem abs_dq_le {u : (E n) → ℝ} {x₀ e : E n} {ρ R s L : ℝ} (hs : 0 < s)
    (hR : ρ + s * ‖e‖ ≤ R) (hd : ∀ y ∈ ball x₀ R, DifferentiableAt ℝ u y)
    (hb : ∀ y ∈ ball x₀ R, |fderiv ℝ u y e| ≤ L) {x : E n} (hx : x ∈ ball x₀ ρ) :
    |dq u e s x| ≤ L := by
  have h := abs_sub_le_of_dir hs.le (fun t ht => hd _ (mem_ball_of_dir hx ht hR))
    (fun t ht => hb _ (mem_ball_of_dir hx ht hR))
  rw [dq, abs_mul, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs]
  linarith

/-- If `∂_e h ∈ C^α(B_R(x₀))` with norm `≤ K` then `dq h e s ∈ C^α(B_ρ(x₀))` with norm `≤ K`
(`ρ + s |e| ≤ R`). -/
theorem cAlphaBound_dq {h : (E n) → ℝ} {x₀ e : E n} {ρ R s α K : ℝ} (hs : 0 < s)
    (hR : ρ + s * ‖e‖ ≤ R) (hd : ∀ y ∈ ball x₀ R, DifferentiableAt ℝ h y)
    (hK : CAlphaBound (ball x₀ R) (fun y => fderiv ℝ h y e) α K) :
    CAlphaBound (ball x₀ ρ) (dq h e s) α K := by
  intro x hx y hy
  refine ⟨abs_dq_le hs hR hd (fun z hz => hK.abs_le hz) hx, ?_⟩
  set d : E n := y - x with hd_def
  have hxd : ∀ t ∈ Icc 0 s, x + t • e + d = y + t • e := fun t _ => by
    rw [hd_def]; abel
  have hmx : ∀ t ∈ Icc 0 s, x + t • e ∈ ball x₀ R := fun t ht => mem_ball_of_dir hx ht hR
  have hmy : ∀ t ∈ Icc 0 s, x + t • e + d ∈ ball x₀ R := fun t ht => by
    rw [hxd t ht]; exact mem_ball_of_dir hy ht hR
  have hdd : ∀ t ∈ Icc 0 s, DifferentiableAt ℝ (fun z => h (z + d)) (x + t • e) := fun t ht =>
    (differentiableAt_comp_add_right d).2 (hd _ (hmy t ht))
  have hφd : ∀ t ∈ Icc 0 s, DifferentiableAt ℝ (fun z => h z - h (z + d)) (x + t • e) :=
    fun t ht => (hd _ (hmx t ht)).sub (hdd t ht)
  have hφb : ∀ t ∈ Icc 0 s, |fderiv ℝ (fun z => h z - h (z + d)) (x + t • e) e| ≤
      K * dist x y ^ α := fun t ht => by
    rw [fderiv_fun_sub (hd _ (hmx t ht)) (hdd t ht), fderiv_comp_add_right]
    have := (hK _ (hmx t ht) _ (hmy t ht)).2
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hd_def, ← dist_eq_norm, dist_comm] at this
    simpa using this
  have h1 := abs_sub_le_of_dir hs.le hφd hφb
  have e1 : (h (x + s • e) - h (x + s • e + d)) - (h x - h (x + d)) =
      (h (x + s • e) - h x) - (h (y + s • e) - h y) := by
    rw [hxd s (right_mem_Icc.2 hs.le), show x + d = y by rw [hd_def]; abel]
    ring
  rw [e1] at h1
  have e2 : dq h e s x - dq h e s y = s⁻¹ * ((h (x + s • e) - h x) - (h (y + s • e) - h y)) := by
    simp only [dq]; ring
  rw [e2, abs_mul, abs_inv, abs_of_pos hs, inv_mul_le_iff₀ hs]
  linarith

/-! ### `HasC2AlphaBound` helpers -/

theorem hasC2AlphaBound_mono {V V' : Set (E n)} {u : (E n) → ℝ} {α C : ℝ} (hV' : IsOpen V')
    (hsub : V' ⊆ V) (h : MongeAmpere.HasC2AlphaBound V u α C) :
    MongeAmpere.HasC2AlphaBound V' u α C :=
  ⟨hV', h.2.1.mono hsub, fun x hx y hy => h.2.2 x (hsub hx) y (hsub hy)⟩

theorem hasC2AlphaBound_congr_dq {V : Set (E n)} {u w : (E n) → ℝ} {α C : ℝ}
    (h : MongeAmpere.HasC2AlphaBound V u α C) (huw : EqOn u w V) :
    MongeAmpere.HasC2AlphaBound V w α C := by
  have hev : ∀ x ∈ V, w =ᶠ[𝓝 x] u := fun x hx =>
    Filter.eventuallyEq_of_mem (h.1.mem_nhds hx) fun y hy => (huw hy).symm
  have h1 : ∀ x ∈ V, fderiv ℝ w x = fderiv ℝ u x := fun x hx => (hev x hx).fderiv_eq
  have h2 : ∀ x ∈ V, fderiv ℝ (fderiv ℝ w) x = fderiv ℝ (fderiv ℝ u) x := fun x hx => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [h.1.mem_nhds hx] with y hy using h1 y hy
  refine ⟨h.1, h.2.1.congr fun x hx => (huw hx).symm, fun x hx y hy => ?_⟩
  rw [← huw hx, h1 x hx, h2 x hx, h2 y hy]
  exact h.2.2 x hx y hy

theorem norm_sub_le_bilin (A B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) : ‖A - B‖ ≤ ‖A‖ + ‖B‖ :=
  norm_sub_le A B

theorem smul_sub_bilin (c : ℝ) (A B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) :
    c • A - c • B = c • (A - B) :=
  (smul_sub c A B).symm

theorem hasFDerivAt_dq_aux {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : (E n) → F}
    {z e : E n} {s : ℝ} (h1 : DifferentiableAt ℝ g (z + s • e)) (h2 : DifferentiableAt ℝ g z) :
    HasFDerivAt (fun y => s⁻¹ • (g (y + s • e) - g y))
      (s⁻¹ • (fderiv ℝ g (z + s • e) - fderiv ℝ g z)) z := by
  have h3 : HasFDerivAt (fun y => g (y + s • e)) (fderiv ℝ g (z + s • e)) z := by
    exact (hasFDerivAt_comp_add_right (s • e)).2 h1.hasFDerivAt
  exact (h3.sub h2.hasFDerivAt).const_smul s⁻¹

/-- `dq u e s ∈ C^{2,β}(B_ρ(x₀))` if `u ∈ C^{2,β}(B_R(x₀))`, `ρ + s |e| ≤ R`. -/
theorem hasC2AlphaBound_dq {u : (E n) → ℝ} {x₀ e : E n} {ρ R s β C : ℝ} (hs : 0 < s)
    (hR : ρ + s * ‖e‖ ≤ R) (hu : MongeAmpere.HasC2AlphaBound (ball x₀ R) u β C) :
    MongeAmpere.HasC2AlphaBound (ball x₀ ρ) (dq u e s) β (s⁻¹ * (2 * C)) := by
  have hm0 : ∀ z ∈ ball x₀ ρ, z ∈ ball x₀ R := fun z hz => by
    simpa using mem_ball_of_dir (t := 0) hz (left_mem_Icc.2 hs.le) hR
  have hms : ∀ z ∈ ball x₀ ρ, z + s • e ∈ ball x₀ R := fun z hz =>
    mem_ball_of_dir hz (right_mem_Icc.2 hs.le) hR
  have hc : ∀ z ∈ ball x₀ R, ContDiffAt ℝ 2 u z := fun z hz =>
    hu.2.1.contDiffAt (isOpen_ball.mem_nhds hz)
  have hd1 : ∀ z ∈ ball x₀ R, DifferentiableAt ℝ u z := fun z hz =>
    (hc z hz).differentiableAt (by norm_num)
  have hd2 : ∀ z ∈ ball x₀ R, DifferentiableAt ℝ (fderiv ℝ u) z := fun z hz =>
    ((hc z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdq : dq u e s = fun y => s⁻¹ • (u (y + s • e) - u y) := by
    funext y; simp [dq, smul_eq_mul]
  have hF1 : ∀ z ∈ ball x₀ ρ, fderiv ℝ (dq u e s) z =
      s⁻¹ • (fderiv ℝ u (z + s • e) - fderiv ℝ u z) := fun z hz => by
    rw [hdq]; exact (hasFDerivAt_dq_aux (hd1 _ (hms z hz)) (hd1 _ (hm0 z hz))).fderiv
  have hF2 : ∀ z ∈ ball x₀ ρ, fderiv ℝ (fderiv ℝ (dq u e s)) z =
      s⁻¹ • (fderiv ℝ (fderiv ℝ u) (z + s • e) - fderiv ℝ (fderiv ℝ u) z) := fun z hz => by
    have hev : fderiv ℝ (dq u e s) =ᶠ[𝓝 z]
        fun y => s⁻¹ • (fderiv ℝ u (y + s • e) - fderiv ℝ u y) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hF1 y hy
    rw [hev.fderiv_eq]
    exact (hasFDerivAt_dq_aux (hd2 _ (hms z hz)) (hd2 _ (hm0 z hz))).fderiv
  have hcd : ContDiffOn ℝ 2 (dq u e s) (ball x₀ ρ) := by
    rw [hdq]
    refine ContDiffOn.const_smul s⁻¹ (ContDiffOn.sub ?_ (hu.2.1.mono hm0))
    exact hu.2.1.comp (contDiffOn_id.add contDiffOn_const) hms
  have hsi : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
  refine ⟨isOpen_ball, hcd, fun x hx y hy => ?_⟩
  obtain ⟨a0, a1, a2, a3⟩ := hu.2.2 _ (hms x hx) _ (hms y hy)
  obtain ⟨b0, b1, b2, b3⟩ := hu.2.2 _ (hm0 x hx) _ (hm0 y hy)
  rw [hF1 x hx, hF2 x hx, hF2 y hy]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dq, abs_mul, abs_of_nonneg hsi]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hsi
    linarith [(hu.2.2 _ (hm0 x hx) _ (hm0 x hx)).1]
  · rw [norm_smul, Real.norm_of_nonneg hsi]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hsi
    linarith
  · rw [norm_smul_bilin, Real.norm_of_nonneg hsi]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le_bilin _ _).trans ?_) hsi
    linarith
  · rw [smul_sub_bilin, norm_smul_bilin, Real.norm_of_nonneg hsi, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hsi
    have e1 : fderiv ℝ (fderiv ℝ u) (x + s • e) - fderiv ℝ (fderiv ℝ u) x -
        (fderiv ℝ (fderiv ℝ u) (y + s • e) - fderiv ℝ (fderiv ℝ u) y) =
        (fderiv ℝ (fderiv ℝ u) (x + s • e) - fderiv ℝ (fderiv ℝ u) (y + s • e)) -
        (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) := by abel
    rw [e1]
    refine (norm_sub_le_bilin _ _).trans ?_
    rw [show dist (x + s • e) (y + s • e) = dist x y by
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]] at a3
    linarith

/-- Second derivatives of a difference quotient. -/
theorem fderiv_fderiv_dq {u : (E n) → ℝ} {x₀ e : E n} {ρ R s : ℝ} (hs : 0 < s)
    (hR : ρ + s * ‖e‖ ≤ R) (hu : ContDiffOn ℝ 2 u (ball x₀ R)) {x : E n} (hx : x ∈ ball x₀ ρ) :
    fderiv ℝ (fderiv ℝ (dq u e s)) x =
      s⁻¹ • (fderiv ℝ (fderiv ℝ u) (x + s • e) - fderiv ℝ (fderiv ℝ u) x) := by
  have hm0 : ∀ z ∈ ball x₀ ρ, z ∈ ball x₀ R := fun z hz => by
    simpa using mem_ball_of_dir (t := 0) hz (left_mem_Icc.2 hs.le) hR
  have hms : ∀ z ∈ ball x₀ ρ, z + s • e ∈ ball x₀ R := fun z hz =>
    mem_ball_of_dir hz (right_mem_Icc.2 hs.le) hR
  have hc : ∀ z ∈ ball x₀ R, ContDiffAt ℝ 2 u z := fun z hz =>
    hu.contDiffAt (isOpen_ball.mem_nhds hz)
  have hd1 : ∀ z ∈ ball x₀ R, DifferentiableAt ℝ u z := fun z hz =>
    (hc z hz).differentiableAt (by norm_num)
  have hd2 : ∀ z ∈ ball x₀ R, DifferentiableAt ℝ (fderiv ℝ u) z := fun z hz =>
    ((hc z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdq : dq u e s = fun y => s⁻¹ • (u (y + s • e) - u y) := by
    funext y; simp [dq, smul_eq_mul]
  have hev : fderiv ℝ (dq u e s) =ᶠ[𝓝 x]
      fun y => s⁻¹ • (fderiv ℝ u (y + s • e) - fderiv ℝ u y) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [hdq]; exact (hasFDerivAt_dq_aux (hd1 _ (hms y hy)) (hd1 _ (hm0 y hy))).fderiv
  rw [hev.fderiv_eq]
  exact (hasFDerivAt_dq_aux (hd2 _ (hms x hx)) (hd2 _ (hm0 x hx))).fderiv

/-- Difference quotients converge to the directional derivative. -/
theorem tendsto_dq {u : (E n) → ℝ} {x e : E n} (hd : DifferentiableAt ℝ u x) {σ : ℕ → ℝ}
    (hσ : Tendsto σ atTop (𝓝 0)) (hσ0 : ∀ k, σ k ≠ 0) :
    Tendsto (fun k => dq u e (σ k) x) atTop (𝓝 (fderiv ℝ u x e)) := by
  have hl : HasDerivAt (fun t : ℝ => u (x + t • e)) (fderiv ℝ u x e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have h0 : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]; exact hd.hasFDerivAt
    exact h0.comp_hasDerivAt 0 hline
  have hσ' : Tendsto σ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hσ, Eventually.of_forall hσ0⟩
  have h2 := hl.tendsto_slope_zero.comp hσ'
  have h3 : (fun k => dq u e (σ k) x) = (fun t : ℝ => t⁻¹ • (u (x + (0 + t) • e) -
      u (x + (0 : ℝ) • e))) ∘ σ := by
    funext k; simp [dq, smul_eq_mul]
  rw [h3]
  exact h2

/-- A `C^β` bound gives the coefficient bound of the Schauder estimate. -/
theorem coeff_bound_of_cAlphaBound {S : Set (E n)} {f : (E n) → ℝ} {β K : ℝ}
    (h : CAlphaBound S f β K) {x y z : E n} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    |f x| + |f y - f z| / dist y z ^ β ≤ 2 * K := by
  have h1 := h.abs_le hx
  have hK := h.nonneg hx
  have h2 : |f y - f z| / dist y z ^ β ≤ K := by
    rcases (Real.rpow_nonneg (dist_nonneg (x := y) (y := z)) β).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero]; exact hK
    · rw [div_le_iff₀ hpos]; exact (h y hy z hz).2
  linarith

/-! ### The limit step -/

/-- **Difference quotients to derivatives.** Uniform hypotheses of the rescaled interior Schauder
estimate for the difference quotients `dq u e s` (`0 < s < s₀`) give
`∂_e u ∈ C^{2,β}(B_{r/4}(x₀))` and pointwise convergence of `D²(dq u e (σ k))` along a sequence
`σ k ↓ 0`. -/
theorem exists_dir_of_dq [NeZero n] {β θ : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1) (hθ : 0 < θ)
    {u : (E n) → ℝ} {e x₀ : E n} {r s₀ M Ff : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hs₀ : 0 < s₀)
    {a : ℝ → (E n) → Matrix (Fin n) (Fin n) ℝ} {F : ℝ → (E n) → ℝ}
    (hdu : ∀ y ∈ ball x₀ r, DifferentiableAt ℝ u y)
    (hsym : ∀ s ∈ Ioo 0 s₀, ∀ x ∈ ball x₀ (3 / 4 * r), (a s x).IsSymm)
    (hell : ∀ s ∈ Ioo 0 s₀, ∀ x ∈ ball x₀ (3 / 4 * r), ∀ ξ : E n,
      θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a s x i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a s x i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2)
    (hhol : ∀ s ∈ Ioo 0 s₀, ∀ i j, ∀ x ∈ ball x₀ (3 / 4 * r), ∀ y ∈ ball x₀ (3 / 4 * r),
      ∀ z ∈ ball x₀ (3 / 4 * r), |a s x i j| + |a s y i j - a s z i j| / dist y z ^ β ≤ θ⁻¹)
    (hreg : ∀ s ∈ Ioo 0 s₀, ∀ t : ℝ, t < 3 / 4 * r →
      ∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (ball x₀ t) (dq u e s) β C')
    (heq : ∀ s ∈ Ioo 0 s₀, ∀ x ∈ ball x₀ (3 / 4 * r),
      ∑ i, ∑ j, a s x i j * fderiv ℝ (fderiv ℝ (dq u e s)) x (stdE i) (stdE j) = F s x)
    (hF : ∀ s ∈ Ioo 0 s₀, ∀ p ∈ ball x₀ (3 / 4 * r), ∀ q ∈ ball x₀ (3 / 4 * r),
      |F s p - F s q| ≤ Ff * ‖p - q‖ ^ β) (hFf : 0 ≤ Ff)
    (hM : ∀ s ∈ Ioo 0 s₀, ∀ x ∈ ball x₀ (3 / 4 * r), |dq u e s x| ≤ M) :
    (∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (ball x₀ (r / 4)) (fun x => fderiv ℝ u x e) β C')
      ∧ ∃ σ : ℕ → ℝ, (∀ k, σ k ∈ Ioo 0 s₀) ∧ Tendsto σ atTop (𝓝 0) ∧
        ∀ x ∈ ball x₀ (r / 4), Tendsto (fun k => fderiv ℝ (fderiv ℝ (dq u e (σ k))) x) atTop
          (𝓝 (fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ u y e)) x)) := by
  obtain ⟨C, hC⟩ := exists_hasC2AlphaBound_of_nondivergence_rhs_ball (n := n) hβ₀ hβ₁ hθ
  -- the sequence `σ k = s₀ / (k + 2)`
  set σ : ℕ → ℝ := fun k => s₀ / ((k : ℝ) + 2) with hσ
  have hσmem : ∀ k, σ k ∈ Ioo 0 s₀ := fun k => by
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by have := k.cast_nonneg (α := ℝ); linarith
    refine ⟨div_pos hs₀ (by linarith), ?_⟩
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hσlim : Tendsto σ atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  -- uniform `C^{2,β}` bounds on `B_{r/2}(x₀)`
  have hr2 : 0 < r ^ 2 * r ^ β := by positivity
  set C₁ : ℝ := max C 0 * (M + Ff) / (r ^ 2 * r ^ β) with hC₁
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ (hσmem 0) x₀ (mem_ball_self (by positivity)))
  have hrβ : r ^ β ≤ 1 := Real.rpow_le_one hr.le hr1 hβ₀.le
  have hr2le : r ^ 2 * r ^ β ≤ 1 := by
    have : r ^ 2 ≤ 1 := pow_le_one₀ hr.le hr1
    calc r ^ 2 * r ^ β ≤ 1 * 1 := mul_le_mul this hrβ (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hX : ∀ X : ℝ, 0 ≤ X → X ≤ M + Ff → C * X ≤ r ^ 2 * r ^ β * C₁ := fun X hX0 hX1 => by
    rw [hC₁, mul_div_cancel₀ _ hr2.ne']
    calc C * X ≤ max C 0 * X := mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
      _ ≤ max C 0 * (M + Ff) := mul_le_mul_of_nonneg_left hX1 (le_max_right _ _)
  have hXr : 0 ≤ M + r ^ 2 * r ^ β * Ff ∧ M + r ^ 2 * r ^ β * Ff ≤ M + Ff := by
    constructor
    · positivity
    · nlinarith
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  have hbd : ∀ k, MongeAmpere.HasC2AlphaBound (ball x₀ (r / 2)) (dq u e (σ k)) β C₁ := by
    intro k
    have hs := hσmem k
    have key := hC (a (σ k)) (dq u e (σ k)) (F (σ k)) M Ff x₀ r hr hr1 (hsym _ hs) (hell _ hs)
      (hhol _ hs) (hreg _ hs) (heq _ hs) (hF _ hs) hFf (hM _ hs)
    obtain ⟨C', hC'⟩ := hreg _ hs (r / 2) (by linarith)
    refine ⟨isOpen_ball, hC'.2.1, fun x hx y hy => ?_⟩
    obtain ⟨k0, k1, k2, k3⟩ := key x hx y hy
    have hk := hX _ hXr.1 hXr.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h1 : r ^ 2 * r ^ β * C₁ ≤ C₁ := mul_le_of_le_one_left hC₁0 hr2le
      linarith
    · have h1 : r ^ 2 * r ^ β * C₁ ≤ r * C₁ := by
        refine mul_le_mul_of_nonneg_right ?_ hC₁0
        calc r ^ 2 * r ^ β ≤ r ^ 2 := mul_le_of_le_one_right (by positivity) hrβ
          _ ≤ r := by nlinarith
      exact le_of_mul_le_mul_left (by linarith) hr
    · have h1 : r ^ 2 * r ^ β * C₁ ≤ r ^ 2 * C₁ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hrβ) hC₁0
      exact le_of_mul_le_mul_left (a := r ^ 2) (by linarith) (by positivity)
    · have hd := Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) β
      have h1 : C * (M + r ^ 2 * r ^ β * Ff) * dist x y ^ β ≤
          r ^ 2 * r ^ β * (C₁ * dist x y ^ β) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hk hd
      exact le_of_mul_le_mul_left (a := r ^ 2 * r ^ β) (by linarith) hr2
  -- compactness on `B_{r/4}(x₀)`
  have hsub : closure (ball x₀ (r / 4)) ⊆ ball x₀ (r / 2) := by
    rw [closure_ball _ (by positivity : (r / 4) ≠ 0)]
    exact closedBall_subset_ball (by linarith)
  have hwc : ∀ k, ContinuousOn (dq u e (σ k)) (closure (ball x₀ (r / 4))) := fun k =>
    ((hbd k).2.1.continuousOn).mono hsub
  obtain ⟨φ, hφ, v, -, hv, hvu, hv2⟩ := exists_limit_of_hasC2AlphaBound
    (isBounded_ball (x := x₀) (r := r / 4)) (convex_ball _ _) hβ₀ hwc
    fun k => hasC2AlphaBound_mono isOpen_ball (ball_subset_ball (by linarith)) (hbd k)
  -- the limit is `∂_e u`
  have hlim : EqOn v (fun x => fderiv ℝ u x e) (ball x₀ (r / 4)) := by
    intro x hx
    have hxr : x ∈ ball x₀ r := ball_subset_ball (by linarith) hx
    have h1 : Tendsto (fun k => dq u e (σ (φ k)) x) atTop (𝓝 (v x)) :=
      hvu.tendsto_at (subset_closure hx)
    exact tendsto_nhds_unique h1 (tendsto_dq (hdu x hxr) (hσlim.comp hφ.tendsto_atTop)
      fun k => (hσmem (φ k)).1.ne')
  refine ⟨⟨_, hasC2AlphaBound_congr_dq hv hlim⟩, fun k => σ (φ k), fun k => hσmem (φ k),
    hσlim.comp hφ.tendsto_atTop, fun x hx => ?_⟩
  have hev : v =ᶠ[𝓝 x] fun y => fderiv ℝ u y e :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx) hlim
  have hev2 : fderiv ℝ (fderiv ℝ v) x = fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ u y e)) x := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy) hlim).fderiv_eq
  rw [← hev2]
  exact (hv2 x hx).2

end MongeAmpere

end
