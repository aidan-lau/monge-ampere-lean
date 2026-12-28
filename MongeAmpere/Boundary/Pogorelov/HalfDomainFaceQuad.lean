/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.HalfDomainApproximants
public import MongeAmpere.Boundary.Pogorelov.C2AlphaLimit
public import MongeAmpere.Boundary.Pogorelov.HessianLipschitzNearFace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# [S] Thm 6.4: the Pogorelov estimate in a half-domain for viscosity solutions

Source ([S] = O. Savin, JAMS 26 (2013), arXiv 1101.5436, Thm 6.4), for `p = |x'|²/2`; general `p` in
`Boundary/Pogorelov/HalfDomainLinearChange.lean`.

**Statement** (`exists_halfDomain_c2_lipschitz_bound_faceQuad`). There is `c₀ > 0` depending only on
`n, k` such that: if `|e| = 1`, `Ω` is open and convex with
`B_k ∩ {x_n > 0} ⊆ Ω ⊆ B_{1/k} ∩ {x_n > 0}` (`x_n = ⟪x, e⟫`), `v` is convex on `Ω` with
`det D²v = 1` (viscosity, `DetHessianGE`/`LE`) and (Def. 2.5) `v = savinData e` on `∂Ω` (`= |x'|²/2`
on `{|x'|²/2 < 1} ∩ ∂Ω ∩ {x_n = 0}`, `1` on the rest), then on `Ω ∩ B_{c₀}`: `v` is twice
differentiable (`HasGradientAt v (∇v x) x`, `HasFDerivAt ∇v (D²v x) x`), `|v|, |∇v|, ‖D²v‖ ≤ c₀⁻¹`,
`D²v ≥ c₀ Id`, and `‖D²v(x) - D²v(y)‖ ≤ c₀⁻¹ |x - y|` (Lipschitz, which gives `C^{2,β}` for every
`β ≤ 1` on `Ω ∩ B_{c₀}`, `c₀ ≤ 1/2`).

This is [S]'s `‖u‖_{C^{2,β}(B⁺_{c₀})} ≤ c₀⁻¹` on the open set `Ω ∩ B_{c₀}`; since `D²v` is
uniformly Lipschitz there, it extends continuously to `Ω̄ ∩ B_{c₀}` with the same bounds
(`exists_halfDomain_hessian_extension_faceQuad`).

**Proof.** `exists_savinLimit` gives approximants `u_m` in `HalfDomainSetting δ_m (k/2)` with
`u_m → w` (Def. 2.3) and `w = v` (uniqueness, `eqOn_of_hasBdryData`). The a priori bounds
(`neg_le_of_mem_closure`, `le_two`, `norm_gradient_le`, `norm_hessian_le`, `inner_hessian_ge`,
`exists_lipschitz_hessian`) hold uniformly once `δ_m ≤ deltaSmall`, and pass to the limit by
`exists_C2_limit`. The conditional form `exists_halfDomain_c2Alpha_bound_of_hessHolder` takes any
`HessHolderNearFace n (k/2) β` instead of the Lipschitz bound.
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainViscosity

open MongeAmpere InnerProductSpace MongeAmpere.BoundaryViscosity MongeAmpere.HalfDomainPogorelov MongeAmpere.SmoothApproximation

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **`C^{2,β}` near the face, uniformly over half-domain settings** (the form of
`exists_hessian_holder_near_face` and of the bootstrap target in
`Boundary/Pogorelov/HessianHolderNearFace.lean`). -/
@[expose] def HessHolderNearFace (n : ℕ) (k β : ℝ) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
    ∀ (δ : ℝ) (e : EuclideanSpace ℝ (Fin n)) (Ω V : Set (EuclideanSpace ℝ (Fin n)))
      (u : EuclideanSpace ℝ (Fin n) → ℝ), HalfDomainSetting δ k e Ω V u →
      δ ≤ 1 / 2 → δ ≤ deltaSmall n k →
      ∀ x ∈ closure Ω, ‖x‖ ≤ r → ∀ y ∈ closure Ω, ‖y‖ ≤ r →
        ‖hessian u x - hessian u y‖ ≤ C * ‖x - y‖ ^ β

/-- The bootstrap target of `Boundary/Pogorelov/HessianHolderNearFace.lean`'s docstring:
`C^{2,(1+α)/2}` for every `α`. -/
@[expose] def BootstrapTarget (n : ℕ) (k : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 → HessHolderNearFace n k ((1 + α) / 2)

/-- The bootstrap target holds (`exists_hessian_holder_bootstrap`). -/
theorem bootstrapTarget [NeZero n] {k : ℝ} (hk : 0 < k) : BootstrapTarget n k :=
  fun _ hα0 hα1 => exists_hessian_holder_bootstrap (n := n) hk hα0 hα1

/-- The Lipschitz bound gives `HessHolderNearFace n k β` for every `β ∈ [0, 1]`. -/
theorem hessHolderNearFace_of_le_one [NeZero n] {k β : ℝ} (hk : 0 < k) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) : HessHolderNearFace n k β := by
  obtain ⟨C, r, hC, hr0, hr4, hL⟩ := exists_lipschitz_hessian (n := n) hk
  refine ⟨r, C, hr0, hC, fun δ e Ω V u h hδ2 hδs x hx hxr y hy hyr => ?_⟩
  refine (hL δ e Ω V u h hδ2 hδs x hx hxr y hy hyr).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hxy : ‖x - y‖ ≤ 1 := by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ 1 := by linarith
  calc ‖x - y‖ = ‖x - y‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ ‖x - y‖ ^ β := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hxy hβ0 hβ1

/-- A half-domain setting with `δ ≤ 1` has a point. -/
theorem nonempty_of_halfDomainSetting {δ k : ℝ} {e : E} {Ω V : Set E} {u : E → ℝ}
    (h : HalfDomainSetting δ k e Ω V u) (hδ : δ ≤ 1) : Ω.Nonempty := by
  have hk := h.k_pos
  have hk1 := h.k_le_one
  have hδ0 := h.delta_nonneg
  set s : ℝ := k / 2 with hs
  have hsn : ‖s • e‖ = s := by
    rw [norm_smul, h.norm_e, Real.norm_of_nonneg (by positivity), mul_one]
  have hse : ⟪s • e, e⟫_ℝ = s := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, h.norm_e]; ring
  refine ⟨s • e, h.mem_of_lt _ (by rw [hsn]; linarith) ?_⟩
  rw [rhoDelta_def, hsn, hse]
  have : δ / 2 * s ^ 2 ≤ s ^ 2 / 2 := by nlinarith
  nlinarith

/-- `δ_m = halfDelta k m` is eventually below any `d > 0`. -/
theorem eventually_halfDelta_le {k d : ℝ} (hd : 0 < d) : ∀ᶠ m in atTop, halfDelta k m ≤ d := by
  obtain ⟨N, hN⟩ := exists_nat_gt (k ^ 3 / (2 * d))
  refine eventually_atTop.2 ⟨N, fun m hm => ?_⟩
  have hm' : (N : ℝ) ≤ m := Nat.cast_le.2 hm
  rw [halfDelta_def, div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith

theorem halfDelta_le_half {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) (m : ℕ) :
    halfDelta k m ≤ 1 / 2 := by
  rw [halfDelta_def, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : k ^ 3 ≤ 1 := pow_le_one₀ hk.le hk1
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

/-- **[S] Thm 6.4 for `p = |x'|²/2`, conditional form**: from a uniform `C^{2,β}` bound near the
face for half-domain settings with parameter `k/2` (see the module docstring). -/
theorem exists_halfDomain_c2Alpha_bound_of_hessHolder {k β : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (hβ : 0 < β)
    (hH : HessHolderNearFace n (k / 2) β) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧ ∀ (e : E) (Ω : Set E) (v : E → ℝ), ‖e‖ = 1 → IsOpen Ω →
      Convex ℝ Ω → (∀ x : E, ‖x‖ < k → 0 < ⟪x, e⟫_ℝ → x ∈ Ω) → (∀ x ∈ Ω, ‖x‖ < 1 / k) →
      (∀ x ∈ Ω, 0 < ⟪x, e⟫_ℝ) → ConvexOn ℝ Ω v → DetHessianGE Ω v 1 → DetHessianLE Ω v 1 →
      HasBdryData Ω v (fun x => (savinData e x : EReal)) →
      ∀ x ∈ Ω, ‖x‖ < c₀ →
        HasGradientAt v (gradient v x) x ∧ HasFDerivAt (gradient v) (hessian v x) x ∧
        |v x| ≤ c₀⁻¹ ∧ ‖gradient v x‖ ≤ c₀⁻¹ ∧ ‖hessian v x‖ ≤ c₀⁻¹ ∧
        (∀ z : E, c₀ * ‖z‖ ^ 2 ≤ ⟪hessian v x z, z⟫_ℝ) ∧
        ∀ y ∈ Ω, ‖y‖ < c₀ → ‖hessian v x - hessian v y‖ ≤ c₀⁻¹ * ‖x - y‖ ^ β := by
  obtain ⟨rH, CH, hrH, hCH, hHol⟩ := hH
  set κ : ℝ := k / 2 with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by linarith
  have hpog := pogRadius_pos n hκ0
  have hHB := hessBound_pos n hκ0
  have hell := ellipConst_pos n hκ0
  have hds : 0 < deltaSmall n κ := by
    unfold deltaSmall; have := lipConst_pos n hκ0; positivity
  set ρ₀ : ℝ := min (min rH (pogRadius n κ)) (κ / 2) with hρ₀
  have hρ₀0 : 0 < ρ₀ := lt_min (lt_min hrH hpog) (by positivity)
  set Mb : ℝ := max 2 (lowerBound n κ) with hMb
  set B : ℝ := max (max Mb (lipConst n κ)) (max (hessBound n κ) CH) + 1 with hB
  have hB0 : 0 < B := by
    have : (2 : ℝ) ≤ Mb := le_max_left _ _
    have : Mb ≤ max Mb (lipConst n κ) := le_max_left _ _
    have : max Mb (lipConst n κ) ≤ max (max Mb (lipConst n κ)) (max (hessBound n κ) CH) :=
      le_max_left _ _
    linarith
  set c₀ : ℝ := min (min ρ₀ (ellipConst n κ)) (min (1 / B) (1 / 2)) with hc₀
  have hc0 : 0 < c₀ := lt_min (lt_min hρ₀0 hell) (lt_min (by positivity) (by norm_num))
  have hcρ : c₀ ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hcell : c₀ ≤ ellipConst n κ := (min_le_left _ _).trans (min_le_right _ _)
  have hcB : B ≤ c₀⁻¹ := by
    have h1 : c₀ ≤ 1 / B := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hB0] at h1
    rw [← one_div, le_div_iff₀ hc0]; linarith
  have hMbB : Mb ≤ B := by
    have := le_max_left Mb (lipConst n κ)
    have := le_max_left (max Mb (lipConst n κ)) (max (hessBound n κ) CH)
    linarith
  have hLB : lipConst n κ ≤ B := by
    have := le_max_right Mb (lipConst n κ)
    have := le_max_left (max Mb (lipConst n κ)) (max (hessBound n κ) CH)
    linarith
  have hHBB : hessBound n κ ≤ B := by
    have := le_max_left (hessBound n κ) CH
    have := le_max_right (max Mb (lipConst n κ)) (max (hessBound n κ) CH)
    linarith
  have hCHB : CH ≤ B := by
    have := le_max_right (hessBound n κ) CH
    have := le_max_right (max Mb (lipConst n κ)) (max (hessBound n κ) CH)
    linarith
  refine ⟨c₀, hc0, (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro e Ω v he hΩo hΩc hin hout hpos hv hvGE hvLE hvbd
  have hNZ : NeZero n := ⟨by
    rintro rfl
    have h0 : e = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero] at he
    exact zero_ne_one he⟩
  obtain ⟨D, V, u, w, hDu, hw, hwGE, hwLE, hwbd, hconv⟩ :=
    exists_savinLimit he hk hk1 hΩo hΩc hin hout hpos
  have hset : ∀ m, HalfDomainSetting (halfDelta k m) κ e (D m) (V m) (u m) := fun m => (hDu m).1
  have hΩb : Bornology.IsBounded Ω := (isBounded_ball (x := (0 : E)) (r := 1 / k)).subset
    fun x hx => by rw [mem_ball, dist_zero_right]; exact hout x hx
  have hΩne : Ω.Nonempty := by
    have hsn : ‖(k / 2) • e‖ = k / 2 := by
      rw [norm_smul, he, Real.norm_of_nonneg (by positivity), mul_one]
    have hse : ⟪(k / 2) • e, e⟫_ℝ = k / 2 := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
    exact ⟨_, hin _ (by rw [hsn]; linarith) (by rw [hse]; positivity)⟩
  have heq : EqOn v w Ω :=
    eqOn_of_hasBdryData hΩo hΩc hΩb hv hw one_pos hvGE hvLE hwGE hwLE hvbd hwbd
  have hδ2 : ∀ m, halfDelta k m ≤ 1 / 2 := halfDelta_le_half hk hk1
  have hδs : ∀ᶠ m in atTop, halfDelta k m ≤ deltaSmall n κ := eventually_halfDelta_le hds
  have hDo : ∀ m, IsOpen (D m) := fun m => (hset m).isOpen
  have hDc : ∀ m, Convex ℝ (D m) := fun m => (hset m).convex
  have hDne : ∀ m, (D m).Nonempty := fun m =>
    nonempty_of_halfDomainSetting (hset m) (by linarith [hδ2 m])
  have hDb : ∀ m, Bornology.IsBounded (D m) := fun m => (hset m).isBounded
  have hMbd : ∀ m, ∀ z ∈ D m, |u m z| ≤ Mb := fun m z hz => by
    have h1 := (hset m).le_two (subset_closure hz)
    have h2 := (hset m).neg_le_of_mem_closure (hδ2 m) (subset_closure hz)
    rw [abs_le]; constructor
    · linarith [le_max_right 2 (lowerBound n κ)]
    · linarith [le_max_left 2 (lowerBound n κ)]
  set U : Set E := Ω ∩ ball 0 ρ₀ with hU
  have hUo : IsOpen U := hΩo.inter isOpen_ball
  have hsubU : ∀ K, IsCompact K → K ⊆ U → ∀ᶠ m in atTop, K ⊆ D m := fun K hK hKU =>
    eventually_subset_of_graphTendsto hDo hDc hDne hDb hΩo hΩc hΩne hΩb hconv hK
      (hKU.trans inter_subset_left)
  have hnormU : ∀ z ∈ U, ‖z‖ < ρ₀ := fun z hz => by
    have := hz.2; rwa [mem_ball, dist_zero_right] at this
  have hρpog : ρ₀ ≤ pogRadius n κ := (min_le_left _ _).trans (min_le_right _ _)
  have hρH : ρ₀ ≤ rH := (min_le_left _ _).trans (min_le_left _ _)
  have hρκ : ρ₀ ≤ κ / 2 := min_le_right _ _
  obtain ⟨G, H, hGH⟩ := exists_C2_limit (U := U) (D := D) (u := u) (w := w)
    (M := hessBound n κ) (C := CH) (β := β) hUo hHB.le hCH hβ hsubU
    (fun K hK hKU => tendstoUniformlyOn_of_graphTendsto hDo hDc hDne hDb hΩo hΩc hΩne hΩb
      (fun m => (hset m).convexOn_Ω) hw hMbd hconv hK (hKU.trans inter_subset_left))
    (fun m z hz => by
      have hc := (hset m).contDiffAt (subset_closure hz)
      exact ⟨(hc.differentiableAt (by norm_num)).hasGradientAt,
        (differentiableAt_gradient (hc.of_le (by norm_num))).hasFDerivAt⟩)
    (hδs.mono fun m hm z hz => (hset m).norm_hessian_le (hδ2 m) hm (subset_closure hz.1)
      ((hnormU z hz.2).le.trans hρpog))
    (hδs.mono fun m hm z hz y hy => hHol _ _ _ _ _ (hset m) (hδ2 m) hm z (subset_closure hz.1)
      ((hnormU z hz.2).le.trans hρH) y (subset_closure hy.1) ((hnormU y hy.2).le.trans hρH))
  -- identification of the derivatives of `v` on `U`
  have hder : ∀ y ∈ U, gradient v y = G y ∧ HasGradientAt v (G y) y := by
    intro y hy
    have hvw : v =ᶠ[𝓝 y] w := by
      filter_upwards [hΩo.mem_nhds hy.1] with z hz using heq hz
    have h := (hGH y hy).1.congr_of_eventuallyEq hvw
    exact ⟨h.gradient, h⟩
  have hhess : ∀ y ∈ U, hessian v y = H y ∧ HasFDerivAt (gradient v) (H y) y := by
    intro y hy
    have hgG : gradient v =ᶠ[𝓝 y] G := by
      filter_upwards [hUo.mem_nhds hy] with z hz using (hder z hz).1
    have h := (hGH y hy).2.1.congr_of_eventuallyEq hgG
    exact ⟨h.fderiv, h⟩
  have hmemD : ∀ y ∈ U, ∀ᶠ m in atTop, y ∈ D m := fun y hy =>
    (hsubU {y} isCompact_singleton (singleton_subset_iff.2 hy)).mono fun m hm => hm rfl
  intro x hxΩ hxc
  have hxU : x ∈ U := ⟨hxΩ, by rw [mem_ball, dist_zero_right]; linarith⟩
  have hHx := (hGH x hxU).2.2.2
  have hGx := (hGH x hxU).2.2.1
  obtain ⟨hgx, hGa⟩ := hder x hxU
  obtain ⟨hhx, hHa⟩ := hhess x hxU
  have hxr : ‖x‖ < ρ₀ := hnormU x hxU
  refine ⟨by rw [hgx]; exact hGa, by rw [hhx]; exact hHa, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq hxΩ]
    have := abs_le_of_graphTendsto hDo hDc hDne hDb hΩo hΩc hΩne hΩb
      (fun m => (hset m).convexOn_Ω) hw hMbd hconv hxΩ
    linarith
  · rw [hgx]
    have hb : ‖G x‖ ≤ lipConst n κ := by
      refine le_of_tendsto hGx.norm ((hmemD x hxU).mono fun m hm => ?_)
      exact (hset m).norm_gradient_le (hδ2 m) (subset_closure hm) (hxr.le.trans hρκ)
    linarith
  · rw [hhx]
    have hb : ‖H x‖ ≤ hessBound n κ := by
      refine le_of_tendsto hHx.norm (((hmemD x hxU).and hδs).mono fun m hm => ?_)
      exact (hset m).norm_hessian_le (hδ2 m) hm.2 (subset_closure hm.1) (hxr.le.trans hρpog)
    linarith
  · intro z
    rw [hhx]
    have happ : Tendsto (fun m => hessian (u m) x z) atTop (𝓝 (H x z)) :=
      ((ContinuousLinearMap.apply ℝ E z).continuous.tendsto (H x)).comp hHx
    have hb : ellipConst n κ * ‖z‖ ^ 2 ≤ ⟪H x z, z⟫_ℝ := by
      refine ge_of_tendsto (happ.inner tendsto_const_nhds)
        (((hmemD x hxU).and hδs).mono fun m hm => ?_)
      exact (hset m).inner_hessian_ge (hδ2 m) hm.2 (subset_closure hm.1)
        (hxr.le.trans hρpog) z
    have : c₀ * ‖z‖ ^ 2 ≤ ellipConst n κ * ‖z‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcell (by positivity)
    linarith
  · intro y hyΩ hyc
    have hyU : y ∈ U := ⟨hyΩ, by rw [mem_ball, dist_zero_right]; linarith⟩
    rw [hhx, (hhess y hyU).1]
    have hb : ‖H x - H y‖ ≤ CH * ‖x - y‖ ^ β := by
      refine le_of_tendsto (hHx.sub (hGH y hyU).2.2.2).norm
        (((hmemD x hxU).and ((hmemD y hyU).and hδs)).mono fun m hm => ?_)
      exact hHol _ _ _ _ _ (hset m) (hδ2 m) hm.2.2 x (subset_closure hm.1)
        (hxr.le.trans hρH) y (subset_closure hm.2.1) ((hnormU y hyU).le.trans hρH)
    have : CH * ‖x - y‖ ^ β ≤ c₀⁻¹ * ‖x - y‖ ^ β :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
    linarith

/-- **[S] Thm 6.4 for `p = |x'|²/2`** (unconditional; the Lipschitz bound near the face): see the
module docstring. -/
theorem exists_halfDomain_c2_lipschitz_bound_faceQuad [NeZero n] {k : ℝ} (hk : 0 < k)
    (hk1 : k ≤ 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧ ∀ (e : E) (Ω : Set E) (v : E → ℝ), ‖e‖ = 1 → IsOpen Ω →
      Convex ℝ Ω → (∀ x : E, ‖x‖ < k → 0 < ⟪x, e⟫_ℝ → x ∈ Ω) → (∀ x ∈ Ω, ‖x‖ < 1 / k) →
      (∀ x ∈ Ω, 0 < ⟪x, e⟫_ℝ) → ConvexOn ℝ Ω v → DetHessianGE Ω v 1 → DetHessianLE Ω v 1 →
      HasBdryData Ω v (fun x => (savinData e x : EReal)) →
      ∀ x ∈ Ω, ‖x‖ < c₀ →
        HasGradientAt v (gradient v x) x ∧ HasFDerivAt (gradient v) (hessian v x) x ∧
        |v x| ≤ c₀⁻¹ ∧ ‖gradient v x‖ ≤ c₀⁻¹ ∧ ‖hessian v x‖ ≤ c₀⁻¹ ∧
        (∀ z : E, c₀ * ‖z‖ ^ 2 ≤ ⟪hessian v x z, z⟫_ℝ) ∧
        ∀ y ∈ Ω, ‖y‖ < c₀ → ‖hessian v x - hessian v y‖ ≤ c₀⁻¹ * ‖x - y‖ := by
  obtain ⟨c₀, hc0, hc2, h⟩ := exists_halfDomain_c2Alpha_bound_of_hessHolder (n := n) hk hk1 one_pos
    (hessHolderNearFace_of_le_one (by positivity) zero_le_one le_rfl)
  refine ⟨c₀, hc0, hc2, fun e Ω v he hΩo hΩc hin hout hpos hv hGE hLE hbd x hx hxc => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h e Ω v he hΩo hΩc hin hout hpos hv hGE hLE hbd x hx hxc
  refine ⟨h1, h2, h3, h4, h5, h6, fun y hy hyc => ?_⟩
  have := h7 y hy hyc
  rwa [Real.rpow_one] at this

/-- A Lipschitz operator-valued function on `S` has a continuous extension that satisfies the same
Lipschitz bound on `closure S`. -/
private theorem exists_continuous_extension_closure {S : Set E} {f : E → E →L[ℝ] E} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ C * ‖x - y‖) :
    ∃ g : E → E →L[ℝ] E, Continuous g ∧ EqOn g f S ∧
      ∀ x ∈ closure S, ∀ y ∈ closure S, ‖g x - g y‖ ≤ C * ‖x - y‖ := by
  have hL : LipschitzOnWith ⟨C, hC⟩ f S := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [dist_eq_norm, dist_eq_norm]
    exact hf x hx y hy
  obtain ⟨g, hg, hfg⟩ := hL.extend_finite_dimension
  have hgS : LipschitzOnWith ⟨C, hC⟩ g S := fun x hx y hy => by
    rw [← hfg hx, ← hfg hy]
    exact hL hx hy
  have hgcl := (lipschitzOnWith_closure_iff hg.continuous.continuousOn).2 hgS
  refine ⟨g, hg.continuous, hfg.symm, fun x hx y hy => ?_⟩
  have h := hgcl.dist_le_mul x hx y hy
  rwa [dist_eq_norm, dist_eq_norm] at h

/-- **[S] Thm 6.4 for `p = |x'|²/2`, up to the boundary**: under the hypotheses of
`exists_halfDomain_c2_lipschitz_bound_faceQuad`, `D²v` extends from `Ω ∩ B_{c₀}` to a continuous
`H` that satisfies `‖H‖ ≤ c₀⁻¹`, `H ≥ c₀ Id` and `‖H x - H y‖ ≤ c₀⁻¹ |x - y|` on
`closure Ω ∩ B_{c₀}`. -/
theorem exists_halfDomain_hessian_extension_faceQuad [NeZero n] {k : ℝ} (hk : 0 < k)
    (hk1 : k ≤ 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧ ∀ (e : E) (Ω : Set E) (v : E → ℝ), ‖e‖ = 1 → IsOpen Ω →
      Convex ℝ Ω → (∀ x : E, ‖x‖ < k → 0 < ⟪x, e⟫_ℝ → x ∈ Ω) → (∀ x ∈ Ω, ‖x‖ < 1 / k) →
      (∀ x ∈ Ω, 0 < ⟪x, e⟫_ℝ) → ConvexOn ℝ Ω v → DetHessianGE Ω v 1 → DetHessianLE Ω v 1 →
      HasBdryData Ω v (fun x => (savinData e x : EReal)) →
      ∃ H : E → E →L[ℝ] E, Continuous H ∧ (∀ x ∈ Ω, ‖x‖ < c₀ → H x = hessian v x) ∧
        ∀ x ∈ closure Ω, ‖x‖ < c₀ → ‖H x‖ ≤ c₀⁻¹ ∧
          (∀ z : E, c₀ * ‖z‖ ^ 2 ≤ ⟪H x z, z⟫_ℝ) ∧
          ∀ y ∈ closure Ω, ‖y‖ < c₀ → ‖H x - H y‖ ≤ c₀⁻¹ * ‖x - y‖ := by
  obtain ⟨c₀, hc0, hc2, h⟩ := exists_halfDomain_c2_lipschitz_bound_faceQuad (n := n) hk hk1
  refine ⟨c₀, hc0, hc2, fun e Ω v he hΩo hΩc hin hout hpos hv hGE hLE hbd => ?_⟩
  have hmain : ∀ x ∈ Ω, ‖x‖ < c₀ → ‖hessian v x‖ ≤ c₀⁻¹ ∧
      (∀ z : E, c₀ * ‖z‖ ^ 2 ≤ ⟪hessian v x z, z⟫_ℝ) ∧
      ∀ y ∈ Ω, ‖y‖ < c₀ → ‖hessian v x - hessian v y‖ ≤ c₀⁻¹ * ‖x - y‖ := fun x hx hxc =>
    (h e Ω v he hΩo hΩc hin hout hpos hv hGE hLE hbd x hx hxc).2.2.2.2
  obtain ⟨G, hGc, hGeq, hGL⟩ := exists_continuous_extension_closure (S := ball 0 c₀ ∩ Ω)
    (inv_nonneg.2 hc0.le) fun x hx y hy =>
      (hmain x hx.2 (mem_ball_zero_iff.1 hx.1)).2.2 y hy.2 (mem_ball_zero_iff.1 hy.1)
  have hcl : ∀ x ∈ closure Ω, ‖x‖ < c₀ → x ∈ closure (ball 0 c₀ ∩ Ω) := fun x hx hxc =>
    isOpen_ball.inter_closure ⟨mem_ball_zero_iff.2 hxc, hx⟩
  refine ⟨G, hGc, fun x hx hxc => hGeq ⟨mem_ball_zero_iff.2 hxc, hx⟩, fun x hx hxc =>
    ⟨?_, fun z => ?_, fun y hy hyc => hGL x (hcl x hx hxc) y (hcl y hy hyc)⟩⟩
  · refine closure_minimal (t := {x | ‖G x‖ ≤ c₀⁻¹}) (fun y hy => ?_)
      (isClosed_le hGc.norm continuous_const) (hcl x hx hxc)
    change ‖G y‖ ≤ c₀⁻¹
    rw [hGeq hy]
    exact (hmain y hy.2 (mem_ball_zero_iff.1 hy.1)).1
  · refine closure_minimal (t := {x | c₀ * ‖z‖ ^ 2 ≤ ⟪G x z, z⟫_ℝ}) (fun y hy => ?_)
      (isClosed_le continuous_const ((hGc.clm_apply continuous_const).inner continuous_const))
      (hcl x hx hxc)
    change c₀ * ‖z‖ ^ 2 ≤ ⟪G y z, z⟫_ℝ
    rw [hGeq hy]
    exact (hmain y hy.2 (mem_ball_zero_iff.1 hy.1)).2.1 z

end MongeAmpere.HalfDomainViscosity

end
