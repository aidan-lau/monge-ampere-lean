/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.SmoothApprox.UniformlyConvexApproximants
public import MongeAmpere.Statements.Classical.ExistsUniqueSmoothDirichlet
import MongeAmpere.Dirichlet.Smooth.Domain.SmoothExtension

/-!
# Smooth Dirichlet solutions on the approximants, in the form `HalfDomainSetting`

Source ([S] = O. Savin, JAMS 26 (2013), arXiv 1101.5436, Thm 6.4 proof and Rem. 6.3). The
approximating solutions must satisfy `HalfDomainPogorelov.HalfDomainSetting` (`u = g` on the face in
`B₁`, `min(1, g) ≤ u ≤ 2` on `∂Ω`, `C⁴` on an open `V ⊇ Ω̄`).

## Main results

* `exists_dirichlet_extension`: (F7) (`MongeAmpere.existsUnique_smooth_dirichlet`, reused
  verbatim) on a domain of its class, with the solution replaced by a `C^m` extension to an open
  neighbourhood of the closure (the `MongeAmpere` library's
  `exists_contDiffOn_extension_of_contDiffOn_closure_ext`,
  `Dirichlet/Smooth/Domain/SmoothExtension.lean`), still `C^∞` on the closure and unique there. This
  bridges CNS's closure smoothness to the `C⁴`-on-`V` form.
* `halfDomainSetting_of_dirichlet`: for an (F7) domain `D` with `B_k ∩ B^δ ⊆ D ⊆ B_{1/k} ∩ B^δ`
  and smooth data `g` with `g = |x'|²/2` on `∂D ∩ ∂B^δ ∩ B₁` and `min(1, |x'|²/2) ≤ g ≤ 2` on
  `∂D`, the solution of `det D²u = 1`, `u = g` on `∂D` satisfies `HalfDomainSetting δ k e D V u`.
* `capData`: the smooth data `g = q - smoothRamp(q - 1)`, `q = |x'|²/2` (`= q` where `q ≤ 1`,
  in `[1, 2]` where `q ≥ 1`): Savin's data `p` on the face and `≈ 1` elsewhere, smoothed.
* `exists_halfDomainApprox`: the packaged approximation of [S] Thm 6.4: for a convex `Ω` with
  `B_k⁺ ⊆ Ω ⊆ B_{1/k}`, `δ > 0` and `ε ∈ (0, 1/k]`, an (F7) domain `D` with
  `Ω ∩ B^δ ⊆ D ⊆ B^δ`, `D` within `ε` of `Ω`, and the solution `u` with data `capData`
  satisfying `HalfDomainSetting δ (k/2) e D V u`.

## Deviations

* The approximants are not chosen to converge to a prescribed boundary datum of `Ω` (e.g. [S]'s
  `1` off the face); `halfDomainSetting_of_dirichlet` takes any admissible smooth data, and
  `capData` is one choice. The passage to the limit (a viscosity solution on `Ω`) is
  `exists_halfDomainLimit` in `SmoothApprox/HalfDomainLimit.lean`; the approximation with the data
  of [S] is `exists_savinLimit` in `Pogorelov/HalfDomainApproximants.lean`.
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace ContDiff

namespace MongeAmpere.SmoothApproximation

open MongeAmpere MongeAmpere.HalfDomainPogorelov

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### (F7) with an extension to a neighbourhood of the closure -/

/-- **(F7) with a `C^m` extension.** On a domain `D` of the class of (F7), for `Λ > 0`, smooth
data `g` and `m : ℕ`, there is `u` that is `C^m` on an open `V ⊇ D̄`, `C^∞` and convex on `D̄`,
with `det D²u = Λ` in `D`, `u = g` on `∂D`, and unique on `D̄` among `C^∞(D̄)` convex solutions. -/
theorem exists_dirichlet_extension [NeZero n] {D : Set E}
    (hD : MongeAmpere.IsSmoothUniformlyConvexDomain D) {Λ : ℝ} (hΛ : 0 < Λ) {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (m : ℕ) :
    ∃ (V : Set E) (u : E → ℝ), IsOpen V ∧ closure D ⊆ V ∧ ContDiffOn ℝ m u V ∧
      ContDiffOn ℝ ∞ u (closure D) ∧ ConvexOn ℝ (closure D) u ∧
      (∀ x ∈ D, (hessian u x).det = Λ) ∧ (∀ x ∈ frontier D, u x = g x) ∧
      ∀ w : E → ℝ, ContDiffOn ℝ ∞ w (closure D) → ConvexOn ℝ (closure D) w →
        (∀ x ∈ D, (hessian w x).det = Λ) → (∀ x ∈ frontier D, w x = g x) →
        EqOn w u (closure D) := by
  obtain ⟨w, hw, hconv, hdet, hbd, huniq⟩ :=
    MongeAmpere.existsUnique_smooth_dirichlet hD hΛ hg
  have hwm : ContDiffOn ℝ m w (closure D) := hw.of_le (by exact_mod_cast le_top)
  obtain ⟨V, u, hV, hDV, hu, hEq⟩ := exists_contDiffOn_extension_of_contDiffOn_closure_ext hD hwm
  refine ⟨V, u, hV, hDV, hu, hw.congr fun x hx => hEq hx, hconv.congr hEq.symm, ?_, ?_, ?_⟩
  · intro x hx
    have hloc : u =ᶠ[𝓝 x] w :=
      Filter.eventuallyEq_of_mem (hD.1.mem_nhds hx) fun y hy => hEq (subset_closure hy)
    rw [hessian_congr hloc]
    exact hdet x hx
  · intro x hx
    rw [hEq (frontier_subset_closure hx)]
    exact hbd x hx
  · intro w' hw' hc' hd' hb' x hx
    rw [huniq w' hw' hc' hd' hb' hx, hEq hx]

/-! ### The `HalfDomainSetting` interface -/

private theorem neZero_of_norm_eq_one {e : E} (he : ‖e‖ = 1) : NeZero n :=
  ⟨by
    rintro rfl
    have h0 : e = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero] at he
    exact zero_ne_one he⟩

/-- **Approximating solutions in the form `HalfDomainSetting`**. Let `D` be in the class of (F7)
with `B_k ∩ B^δ ⊆ D ⊆ B_{1/k} ∩ B^δ` (`0 < k ≤ 1`, `δ ≥ 0`, `|e| = 1`) and let `g` be smooth with
`g = |x'|²/2` on `∂D ∩ ∂B^δ ∩ B₁` and `min(1, |x'|²/2) ≤ g ≤ 2` on `∂D`. The solution `u` of
`det D²u = 1` in `D`, `u = g` on `∂D` ((F7), extended to an open `V ⊇ D̄`) satisfies
`HalfDomainSetting δ k e D V u`; it is `C^∞` on `D̄` and unique there. -/
theorem halfDomainSetting_of_dirichlet {δ k : ℝ} {e : E} {D : Set E}
    (hD : MongeAmpere.IsSmoothUniformlyConvexDomain D) (he : ‖e‖ = 1) (hδ : 0 ≤ δ)
    (hk : 0 < k) (hk1 : k ≤ 1) (hin : ∀ x : E, ‖x‖ < k → rhoDelta δ e x < 0 → x ∈ D)
    (hout : ∀ x ∈ D, ‖x‖ < 1 / k) (hρ : ∀ x ∈ D, rhoDelta δ e x < 0) {g : E → ℝ}
    (hg : ContDiff ℝ ∞ g)
    (hface : ∀ x ∈ frontier D, rhoDelta δ e x = 0 → ‖x‖ < 1 → g x = faceQuad e x)
    (hlower : ∀ x ∈ frontier D, min 1 (faceQuad e x) ≤ g x)
    (hupper : ∀ x ∈ frontier D, g x ≤ 2) :
    ∃ (V : Set E) (u : E → ℝ), HalfDomainSetting δ k e D V u ∧
      ContDiffOn ℝ ∞ u (closure D) ∧ (∀ x ∈ frontier D, u x = g x) ∧
      ∀ w : E → ℝ, ContDiffOn ℝ ∞ w (closure D) → ConvexOn ℝ (closure D) w →
        (∀ x ∈ D, (hessian w x).det = 1) → (∀ x ∈ frontier D, w x = g x) →
        EqOn w u (closure D) := by
  have := neZero_of_norm_eq_one he
  obtain ⟨V, u, hV, hDV, hu4, hu, hconv, hdet, hbd, huniq⟩ :=
    exists_dirichlet_extension hD one_pos hg 4
  refine ⟨V, u, ?_, hu, hbd, huniq⟩
  exact
    { norm_e := he
      delta_nonneg := hδ
      k_pos := hk
      k_le_one := hk1
      isOpen := hD.1
      convex := hD.2.2.2.1
      mem_of_lt := hin
      norm_lt := hout
      rhoDelta_neg := hρ
      isOpen_V := hV
      closure_subset := hDV
      contDiffOn := by exact_mod_cast hu4
      convexOn := hconv
      det_eq := hdet
      face := fun x hx h0 h1 => by rw [hbd x hx]; exact hface x hx h0 h1
      lower := fun x hx => by rw [hbd x hx]; exact hlower x hx
      upper := fun x hx => by rw [hbd x hx]; exact hupper x hx }

/-! ### Savin-type data -/

/-- The smooth data `g = q - smoothRamp(q - 1)` with `q = |x'|²/2` (`faceQuad`): `g = q` where
`q ≤ 1`, and `1 ≤ g ≤ 2` where `q ≥ 1`. -/
@[expose] noncomputable def capData (e x : E) : ℝ :=
  faceQuad e x - smoothRamp (faceQuad e x - 1)

theorem capData_def (e x : E) : capData e x = faceQuad e x - smoothRamp (faceQuad e x - 1) := rfl

theorem contDiff_faceQuad (e : E) : ContDiff ℝ ∞ (faceQuad e) := by
  have h : faceQuad e = fun x => (‖x‖ ^ 2 - ⟪x, e⟫_ℝ ^ 2) / 2 := funext (faceQuad_def e)
  rw [h]
  exact ((contDiff_norm_sq ℝ).sub ((contDiff_id.inner ℝ contDiff_const).pow 2)).div_const 2

theorem contDiff_capData (e : E) : ContDiff ℝ ∞ (capData e) := by
  have h : capData e = fun x => faceQuad e x - smoothRamp (faceQuad e x - 1) :=
    funext (capData_def e)
  rw [h]
  exact (contDiff_faceQuad e).sub
    (contDiff_smoothRamp.comp ((contDiff_faceQuad e).sub contDiff_const))

/-- `s - smoothRamp s ≤ 1` for all `s`. -/
private theorem sub_smoothRamp_le_one (s : ℝ) : s - smoothRamp s ≤ 1 := by
  have h1 : 0 ≤ smoothRamp 1 := smoothRamp_nonneg 1
  rcases le_total s 1 with hs | hs
  · have := monotone_sub_smoothRamp hs
    simp only at this
    linarith
  · rw [smoothRamp_of_one_le hs]; linarith

/-- `0 ≤ s - smoothRamp s` for `s ≥ 0`. -/
private theorem sub_smoothRamp_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ s - smoothRamp s := by
  have := monotone_sub_smoothRamp hs
  simp only [smoothRamp_zero, sub_zero] at this
  exact this

theorem capData_eq_of_le {e x : E} (h : faceQuad e x ≤ 1) : capData e x = faceQuad e x := by
  rw [capData_def, smoothRamp_of_nonpos (by linarith), sub_zero]

theorem capData_le_two (e x : E) : capData e x ≤ 2 := by
  rcases le_total (faceQuad e x) 1 with h | h
  · rw [capData_eq_of_le h]; linarith
  · have := sub_smoothRamp_le_one (faceQuad e x - 1)
    rw [capData_def]; linarith

theorem min_le_capData (e x : E) : min 1 (faceQuad e x) ≤ capData e x := by
  rcases le_total (faceQuad e x) 1 with h | h
  · rw [capData_eq_of_le h]; exact min_le_right _ _
  · have := sub_smoothRamp_nonneg (show 0 ≤ faceQuad e x - 1 by linarith)
    rw [capData_def]
    exact (min_le_left _ _).trans (by linarith)

/-- On `B₁`, `capData = |x'|²/2` (since `|x'|²/2 ≤ |x|²/2 < 1`). -/
theorem capData_eq_faceQuad_of_norm_lt_one {e x : E} (hx : ‖x‖ < 1) :
    capData e x = faceQuad e x := by
  refine capData_eq_of_le ((faceQuad_le e x).trans ?_)
  have : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  linarith

/-! ### The packaged approximation for [S] Thm 6.4 -/

/-- **Approximating problems for [S] Thm 6.4**. Let `|e| = 1`, `0 < k ≤ 1`, and let `Ω` be open and
convex with `B_k ∩ {⟪x, e⟫ > 0} ⊆ Ω ⊆ B_{1/k}`. For `δ > 0` and `0 < ε ≤ 1/k` there are a domain `D`
in the class of (F7) with `Ω ∩ B^δ ⊆ D ⊆ B^δ` and `D` within `ε` of `Ω`, and `u` with
`HalfDomainSetting δ (k/2) e D V u`: `u` solves `det D²u = 1` in `D` with `u = capData e` on `∂D`,
is `C⁴` on an open `V ⊇ D̄` and `C^∞` on `D̄`. -/
theorem exists_halfDomainApprox {k δ ε : ℝ} {e : E} {Ω : Set E} (he : ‖e‖ = 1) (hk : 0 < k)
    (hk1 : k ≤ 1) (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hin : ∀ x : E, ‖x‖ < k → 0 < ⟪x, e⟫_ℝ → x ∈ Ω) (hout : ∀ x ∈ Ω, ‖x‖ < 1 / k)
    (hδ : 0 < δ) (hε : 0 < ε) (hεk : ε ≤ 1 / k) :
    ∃ (D V : Set E) (u : E → ℝ), MongeAmpere.IsSmoothUniformlyConvexDomain D ∧
      HalfDomainSetting δ (k / 2) e D V u ∧
      (∀ x ∈ Ω, rhoDelta δ e x < 0 → x ∈ D) ∧ (∀ x ∈ D, ∃ y ∈ Ω, ‖x - y‖ < ε) ∧
      ContDiffOn ℝ ∞ u (closure D) ∧ ∀ x ∈ frontier D, u x = capData e x := by
  -- `B_{k/2}((k/2) e) ⊆ Ω`
  set p : E := (k / 2) • e with hp
  have hpe : ⟪p, e⟫_ℝ = k / 2 := by
    rw [hp, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
  have hpn : ‖p‖ = k / 2 := by
    rw [hp, norm_smul, he, Real.norm_of_nonneg (by positivity)]; ring
  have hball : ball p (k / 2) ⊆ Ω := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    refine hin y ?_ ?_
    · calc ‖y‖ = ‖(y - p) + p‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - p‖ + ‖p‖ := norm_add_le _ _
        _ < k := by rw [hpn]; linarith
    · have h1 : ⟪y, e⟫_ℝ = ⟪y - p, e⟫_ℝ + ⟪p, e⟫_ℝ := by rw [← inner_add_left, sub_add_cancel]
      have h2 : -‖y - p‖ ≤ ⟪y - p, e⟫_ℝ := by
        have := neg_abs_le ⟪y - p, e⟫_ℝ
        have h3 := abs_real_inner_le_norm (y - p) e
        rw [he, mul_one] at h3
        linarith
      rw [h1, hpe]; linarith
  have hR : Ω ⊆ ball 0 (1 / k) := fun x hx => by
    rw [mem_ball, dist_zero_right]; exact hout x hx
  -- a point of `Ω ∩ B^δ`
  have hne : ∃ x ∈ Ω, rhoDelta δ e x < 0 := by
    set s : ℝ := k / (2 * (1 + δ)) with hs
    have hs0 : 0 < s := by positivity
    have hsk : s < k := by
      rw [hs, div_lt_iff₀ (by positivity)]; nlinarith
    have hsδ : δ * s < 2 := by
      rw [hs, mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    have hsn : ‖s • e‖ = s := by rw [norm_smul, he, Real.norm_of_nonneg hs0.le, mul_one]
    have hse : ⟪s • e, e⟫_ℝ = s := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
    refine ⟨s • e, hin _ (by rw [hsn]; exact hsk) (by rw [hse]; exact hs0), ?_⟩
    rw [rhoDelta_def, hsn, hse]
    nlinarith
  obtain ⟨D, hD, hΩD, hρD, hnear⟩ :=
    exists_faceApprox hΩo hΩc (by positivity : (0 : ℝ) < k / 2) hball hR hδ hε e hne
  have hin' : ∀ x : E, ‖x‖ < k / 2 → rhoDelta δ e x < 0 → x ∈ D := by
    intro x hx hρ
    refine hΩD x (hin x (by linarith) ?_) hρ
    rw [rhoDelta_def] at hρ
    have : 0 ≤ δ / 2 * ‖x‖ ^ 2 := by positivity
    linarith
  have hout' : ∀ x ∈ D, ‖x‖ < 1 / (k / 2) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hnear x hx
    have hyk := hout y hy
    have h2 : 1 / (k / 2) = 2 * (1 / k) := by field_simp
    rw [h2]
    calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ < 2 * (1 / k) := by linarith
  obtain ⟨V, u, hset, hu, hbd, -⟩ := halfDomainSetting_of_dirichlet hD he hδ.le
    (by positivity) (by linarith) hin' hout' hρD (contDiff_capData e)
    (fun x _ _ hx1 => capData_eq_faceQuad_of_norm_lt_one hx1)
    (fun x _ => min_le_capData e x) (fun x _ => capData_le_two e x)
  exact ⟨D, V, u, hD, hset, hΩD, hnear, hu, hbd⟩

end MongeAmpere.SmoothApproximation

end
