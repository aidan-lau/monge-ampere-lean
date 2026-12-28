/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Global.QuadraticForms
public import MongeAmpere.Section.GeometricShrinking

/-!
# Separation of deep tangent planes from the boundary

`exists_gap` supplies the separation premise of `exists_deep_interior_holder`
(`Boundary/Global/DeepInteriorEstimate.lean`): if `u` is convex on `Ω̄`, `C²` in `Ω`, and
`D²u ≥ c₀ I` in the boundary strip `{dist(·, ∂Ω) ≤ t₀}`, then for `dist(y, ∂Ω) ≥ δ` and `z ∈ ∂Ω`,
`u y + Du(y)(z - y) + κ ≤ u z`, with `κ > 0` depending only on `Ω, t₀, c₀, δ`.

Proof. Let `D ≥ diam Ω̄`, `λ = min(1/2, t₀/(2D))`, `e = y - z`, `m = z + λ e`,
`h = (λδ/2) e/‖e‖`. The ball `B_{λδ}(m)` lies in `Ω` (`ball_subset_of_combo`), and the segment
`[m - h, m + h]` lies in the strip, so the second difference of `u` at `m` in the direction `h`
is at least `c₀ (λδ/2)²` (`le_secondDiff`). The points `m ± h` lie on `[z, y]`, so by convexity
and the tangent plane at `y`, this second difference is at most `(2 - 2λ) w(z)` with
`w = u - u y - Du(y)(· - y)`. Hence `w(z) ≥ κ = c₀ (λδ/2)²/4`.
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace MongeAmpere.GlobalRegularity

open MongeAmpere.SectionShrinking

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- For `Ω` open and convex, `z ∈ Ω̄`, `dist(y, ∂Ω) ≥ δ` and `0 < λ ≤ 1`, the ball of radius
`λδ` about `z + λ(y - z)` lies in `Ω`. -/
theorem ball_subset_of_combo {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) {y z : E d}
    (hz : z ∈ closure Ω) (hy : y ∈ Ω) {δ : ℝ} (hyδ : δ ≤ infDist y (frontier Ω)) {lam : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    ball (z + lam • (y - z)) (lam * δ) ⊆ Ω := by
  intro p hp
  rw [mem_ball, dist_eq_norm] at hp
  set q := p - (z + lam • (y - z)) with hqdef
  set y' := y + lam⁻¹ • q with hy'def
  have hy' : y' ∈ Ω := by
    refine mem_of_dist_lt_infDist_frontier hΩo hy (lt_of_lt_of_le ?_ hyδ)
    rw [hy'def, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hlam.le), inv_mul_lt_iff₀ hlam]
    exact hp
  have hp' : p = (1 - lam) • z + lam • y' := by
    rw [hy'def, smul_add, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, hqdef]
    module
  have := hΩc.combo_closure_interior_mem_interior hz (by rwa [hΩo.interior_eq])
    (sub_nonneg.2 hlam1) hlam (by ring)
  rwa [hΩo.interior_eq, ← hp'] at this

/-- Convexity along the segment `[z, y]`: `u(z + s(y - z)) ≤ u y + (1 - s)(u z - u y)`. -/
theorem le_of_mem_segment_aux {C : Set (E d)} {u : (E d) → ℝ} (hu : ConvexOn ℝ C u) {y z : E d}
    (hy : y ∈ C) (hz : z ∈ C) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    u (z + s • (y - z)) ≤ u y + (1 - s) * (u z - u y) := by
  have h := hu.2 hz hy (sub_nonneg.2 hs.2) hs.1 (by ring)
  have e : (1 - s) • z + s • y = z + s • (y - z) := by module
  rw [e, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- **Separation of deep tangent planes from the boundary.** -/
theorem exists_gap {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hΩb : Bornology.IsBounded Ω) {t₀ c₀ δ : ℝ} (ht₀ : 0 < t₀) (hc₀ : 0 < c₀) (hδ : 0 < δ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ u : (E d) → ℝ, ConvexOn ℝ (closure Ω) u → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, infDist x (frontier Ω) ≤ t₀ → ∀ v, c₀ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ u) x v v) →
      ∀ y ∈ Ω, δ ≤ infDist y (frontier Ω) → ∀ z ∈ frontier Ω,
        u y + fderiv ℝ u y (z - y) + κ ≤ u z := by
  obtain ⟨R, hR⟩ := hΩb.subset_ball (0 : E d)
  set D := 2 * max R 0 + 1 with hDdef
  have hD : 0 < D := by positivity
  have hdiam : ∀ x ∈ closure Ω, ∀ x' ∈ closure Ω, ‖x - x'‖ ≤ D := by
    intro x hx x' hx'
    have h1 : closure Ω ⊆ closedBall 0 R :=
      closure_minimal (hR.trans ball_subset_closedBall) isClosed_closedBall
    have h2 := mem_closedBall_zero_iff.1 (h1 hx)
    have h3 := mem_closedBall_zero_iff.1 (h1 hx')
    have h4 := norm_sub_le x x'
    have h5 := le_max_left R 0
    linarith
  set lam := min (1 / 2) (t₀ / (2 * D)) with hlamdef
  have hlam : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam2 : lam ≤ 1 / 2 := min_le_left _ _
  have hlamD : lam * D ≤ t₀ / 2 := by
    have h1 : lam ≤ t₀ / (2 * D) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set q := lam * δ / 2 with hqdef
  have hq : 0 < q := by positivity
  refine ⟨c₀ * q ^ 2 / 4, by positivity, ?_⟩
  intro u hu hu2 hhess y hy hyδ z hz
  have hzc : z ∈ closure Ω := frontier_subset_closure hz
  set e := y - z with hedef
  have hℓ : δ ≤ ‖e‖ := hyδ.trans ((infDist_le_dist_of_mem hz).trans_eq (dist_eq_norm y z))
  have hℓD : ‖e‖ ≤ D := hdiam y (subset_closure hy) z hzc
  have hℓpos : 0 < ‖e‖ := hδ.trans_le hℓ
  set a := q / ‖e‖ with hadef
  have ha0 : 0 ≤ a := by positivity
  have hae : a * ‖e‖ = q := div_mul_cancel₀ q hℓpos.ne'
  have ha : a ≤ lam / 2 := by
    rw [hadef, div_le_iff₀ hℓpos, hqdef]
    nlinarith
  set h := a • e with hhdef
  set m := z + lam • e with hmdef
  have hnh : ‖h‖ = q := by rw [hhdef, norm_smul, Real.norm_of_nonneg ha0, hae]
  have hball := ball_subset_of_combo hΩo hΩc hzc hy hyδ hlam (by linarith)
  have hseg : ∀ τ ∈ Icc (-1 : ℝ) 1, m + τ • h ∈ Ω := by
    intro τ hτ
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hnh, Real.norm_eq_abs]
    have h1 : |τ| * q ≤ q := mul_le_of_le_one_left hq.le (abs_le.2 ⟨hτ.1, hτ.2⟩)
    linarith
  have hc : ∀ τ ∈ Icc (-1 : ℝ) 1, c₀ * ‖h‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ u) (m + τ • h) h h := by
    intro τ hτ
    refine hhess _ (hseg τ hτ) ?_ h
    refine (infDist_le_dist_of_mem hz).trans ?_
    rw [dist_eq_norm]
    have e1 : m + τ • h - z = lam • e + τ • h := by rw [hmdef]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hnh, Real.norm_of_nonneg hlam.le, Real.norm_eq_abs]
    have h1 : |τ| * q ≤ q := mul_le_of_le_one_left hq.le (abs_le.2 ⟨hτ.1, hτ.2⟩)
    have h2 : lam * ‖e‖ ≤ lam * D := mul_le_mul_of_nonneg_left hℓD hlam.le
    have h3 : lam * δ ≤ lam * D := mul_le_mul_of_nonneg_left (hℓ.trans hℓD) hlam.le
    linarith
  have h2 := le_secondDiff hΩo hu2 hseg hc
  rw [hnh] at h2
  -- upper bounds from convexity on `[z, y]` and the tangent plane at `y`
  have hp : m + h = z + (lam + a) • (y - z) := by rw [hmdef, hhdef, add_smul]; abel
  have hm : m - h = z + (lam - a) • (y - z) := by rw [hmdef, hhdef, sub_smul]; abel
  have e1 := le_of_mem_segment_aux hu (subset_closure hy) hzc (s := lam + a)
    ⟨by linarith, by linarith⟩
  have e2 := le_of_mem_segment_aux hu (subset_closure hy) hzc (s := lam - a)
    ⟨by linarith, by linarith⟩
  rw [← hp] at e1
  rw [← hm] at e2
  have hdiff : DifferentiableAt ℝ u y :=
    (hu2.differentiableOn (by norm_num)).differentiableAt (hΩo.mem_nhds hy)
  have hmΩ : m ∈ Ω := hball (mem_ball_self (by positivity))
  have e3 := le_of_convexOn_fderiv hΩo hu hy hdiff m (subset_closure hmΩ)
  have hmy : m - y = (lam - 1) • e := by rw [hmdef, hedef]; module
  have hzy : z - y = (-1 : ℝ) • e := by rw [hedef]; module
  rw [hmy, map_smul, smul_eq_mul] at e3
  rw [hzy, map_smul, smul_eq_mul]
  by_contra hlt
  replace hlt := not_le.1 hlt
  set L := fderiv ℝ u y e with hLdef
  have h4 : (2 - 2 * lam) * (u z - u y + L) ≤ (2 - 2 * lam) * (c₀ * q ^ 2 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : 0 < c₀ * q ^ 2 := by positivity
  nlinarith

end MongeAmpere.GlobalRegularity

end
