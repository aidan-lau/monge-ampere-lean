/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.IterationStep

/-!
# The premise of Savin's Lemma 7.6: boundary data on a section

Source: O. Savin, JAMS 26 (2013), arXiv 1101.5436, proof of Lemma 7.6, p. 35 ("by Theorem 6.4"),
and Thm 6.4 (pp. 26–27).

Savin applies Thm 6.4 to the section `S = {w < t} ∩ B⁺_{1/8}` of a solution `w` that is close to
`P = quadP A` and equals `P` on the face. Here we compute the Def. 2.5 data of `w` on `S`:

  `w = min(t, P)` on the face part of `∂S`,  `w = t` on the rest of `∂S`

(`secData`), provided `S` stays away from the sphere `‖x‖ = r` (`hasBdryData_sect`). Tools:

* `hasBdryData_of_hasBdryValues`: Def. 2.1 data of a convex function are its Def. 2.5 data;
* `hasBdryData_comp_smul`: Def. 2.5 under `x ↦ L x`, `t ↦ c t` (as
  `LocalizationClass.hasBdryData_comp`, any dimension);
* `bdryValue_sect_eq`: the boundary values of `w` on `S`.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryPointwise

open MongeAmpere MongeAmpere.BoundaryViscosity

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Def. 2.1 versus Def. 2.5, and linear changes of variables -/

/-- For a convex function, Definition 2.1 boundary data are Definition 2.5 boundary data: the
closed convex hull of the data graph lies in the (convex, closed) closure of the upper graph. -/
theorem hasBdryData_of_hasBdryValues {D : Set E} {u : E → ℝ} {φ : E → EReal}
    (hu : ConvexOn ℝ D u) (hval : HasBdryValues D u φ) : HasBdryData D u φ := by
  unfold HasBdryValues at hval
  unfold HasBdryData envelopeGraph
  refine le_antisymm ?_ ?_
  · rw [hval]
    exact subset_inter subset_closedConvexHull (fun p hp => ⟨hp.1, mem_univ _⟩)
  · rintro p ⟨hp, hpf⟩
    have hsub : closedConvexHull ℝ (dataGraph D φ) ⊆ closure (upperGraph D u) := by
      refine closedConvexHull_min ?_ (hu.convex_epigraph.closure) isClosed_closure
      rw [← hval]
      exact inter_subset_left
    exact ⟨hsub hp, hpf⟩

theorem preimage_closedConvexHull_prod (Φ : (E × ℝ) ≃L[ℝ] (E × ℝ)) (S : Set (E × ℝ)) :
    closedConvexHull ℝ (Φ ⁻¹' S) = Φ ⁻¹' closedConvexHull ℝ S := by
  rw [closedConvexHull_eq_closure_convexHull, closedConvexHull_eq_closure_convexHull,
    ← Φ.image_symm_eq_preimage, ← Φ.image_symm_eq_preimage, Φ.symm.image_closure]
  congr 1
  exact ((Φ.symm : (E × ℝ) →ₗ[ℝ] (E × ℝ)).image_convexHull S).symm

/-- **Definition 2.5 under linear changes of variables**: if `u = ψ` on `∂D`, then
`c u(L ·) = c ψ(L ·)` on `∂(L⁻¹ D)`. -/
theorem hasBdryData_comp_smul {D : Set E} {u ψ : E → ℝ} (L : E ≃L[ℝ] E) {c : ℝ}
    (hc : 0 < c) (hu : HasBdryData D u (fun z => (ψ z : EReal))) :
    HasBdryData (L ⁻¹' D) (fun x => c * u (L x)) (fun x => ((c * ψ (L x) : ℝ) : EReal)) := by
  set Φ : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
    L.prodCongr (ContinuousLinearEquiv.smulLeft (Units.mk0 c⁻¹ (inv_ne_zero hc.ne'))) with hΦ
  have hfr : frontier (L ⁻¹' D) = L ⁻¹' frontier D := (L.toHomeomorph.preimage_frontier D).symm
  have hU : upperGraph (L ⁻¹' D) (fun x => c * u (L x)) = Φ ⁻¹' upperGraph D u := by
    ext ⟨x, t⟩
    change (L x ∈ D ∧ c * u (L x) ≤ t) ↔ (L x ∈ D ∧ u (L x) ≤ c⁻¹ * t)
    rw [le_inv_mul_iff₀ hc]
  have hdat : dataGraph (L ⁻¹' D) (fun x => ((c * ψ (L x) : ℝ) : EReal)) =
      Φ ⁻¹' dataGraph D (fun z => (ψ z : EReal)) := by
    ext ⟨x, t⟩
    change (x ∈ frontier (L ⁻¹' D) ∧ ((c * ψ (L x) : ℝ) : EReal) ≤ (t : EReal)) ↔
      (L x ∈ frontier D ∧ ((ψ (L x) : ℝ) : EReal) ≤ ((c⁻¹ * t : ℝ) : EReal))
    rw [hfr, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, le_inv_mul_iff₀ hc]
    rfl
  have hbox : frontier (L ⁻¹' D) ×ˢ (univ : Set ℝ) = Φ ⁻¹' (frontier D ×ˢ univ) := by
    ext ⟨x, t⟩
    change (x ∈ frontier (L ⁻¹' D) ∧ t ∈ univ) ↔ (L x ∈ frontier D ∧ c⁻¹ * t ∈ univ)
    rw [hfr]
    simp
  unfold HasBdryData bdryGraph envelopeGraph at hu ⊢
  rw [hU, hdat, hbox, ← Φ.preimage_closure, preimage_closedConvexHull_prod, ← preimage_inter,
    ← preimage_inter, hu]

/-! ### Boundary data on a section -/

/-- The data of `w` on the section `{w < t}`: `min(t, P)` on the face `{x_n = 0}`, `t` off it. -/
@[expose] noncomputable def secData (e : E) (A : E →L[ℝ] E) (t : ℝ) (z : E) : ℝ :=
  if ⟪z, e⟫ = 0 then min t (quadP A z) else t

/-- **Boundary values on a section.** Let `w` be convex on `B⁺_r`, with `w = P` on the face in
the sense of `bdryValue`, and let `S = {w < t}` lie in `{‖x‖² ≤ R2}` with `R2 < r²`. Then at
every `z ∈ ∂S`, the `liminf` of `w` along `S` is `secData e A t z`. -/
theorem bdryValue_sect_eq {e : E} {r t R2 : ℝ} (hr : 0 < r) (hR2 : R2 < r ^ 2)
    {A : E →L[ℝ] E} {w : E → ℝ} (hw : ConvexOn ℝ (halfBall e r) w)
    (hface : ∀ z : E, ⟪z, e⟫ = 0 → ‖z‖ < r → bdryValue (halfBall e r) w z = (quadP A z : EReal))
    (hsmall : ∀ x ∈ halfBall e r, w x < t → ‖x‖ ^ 2 ≤ R2) {z : E}
    (hz : z ∈ frontier {x | x ∈ halfBall e r ∧ w x < t}) :
    bdryValue {x | x ∈ halfBall e r ∧ w x < t} w z = (secData e A t z : EReal) := by
  set H := halfBall e r with hH
  set S := {x | x ∈ H ∧ w x < t} with hS
  have hHo : IsOpen H := halfBall_isOpen e r
  have hwc : ContinuousOn w H := hw.continuousOn hHo
  have hSo : IsOpen S := hwc.isOpen_inter_preimage hHo isOpen_Iio
  have hSH : S ⊆ H := fun x hx => hx.1
  rw [hSo.frontier_eq] at hz
  obtain ⟨hzc, hzS⟩ := hz
  have : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hzc
  have hzR : ‖z‖ ^ 2 ≤ R2 := by
    have hcl : closure S ⊆ {x : E | ‖x‖ ^ 2 ≤ R2} :=
      closure_minimal (fun x hx => hsmall x hx.1 hx.2)
        (isClosed_le (by fun_prop) continuous_const)
    exact hcl hzc
  have hzr : ‖z‖ < r := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg z]
  have hzn : 0 ≤ ⟪z, e⟫ := by
    have hcl : closure S ⊆ {x : E | 0 ≤ ⟪x, e⟫} :=
      closure_minimal (fun x hx => by exact (show (0 : ℝ) < ⟪x, e⟫ from hx.1.2).le)
        (isClosed_le continuous_const (by fun_prop))
    exact hcl hzc
  have hle_t : bdryValue S w z ≤ (t : EReal) := by
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact_mod_cast hx.2.le
  unfold secData
  by_cases hze : ⟪z, e⟫ = 0
  · simp only [hze, ↓reduceIte]
    have hP := hface z hze hzr
    have hge : (quadP A z : EReal) ≤ bdryValue S w z := by
      have := bdryValue_anti_set hSH w z
      rwa [hP] at this
    rcases lt_or_ge (quadP A z) t with hlt | hge'
    · rw [min_eq_right hlt.le]
      refine le_antisymm ?_ hge
      refine EReal.le_of_forall_lt_iff_le.1 fun q hq => ?_
      have hq' : quadP A z < q := by exact_mod_cast hq
      have hb : quadP A z < min q t := lt_min hq' hlt
      have hfr : ∃ᶠ x in 𝓝[H] z, (w x : EReal) < ((min q t : ℝ) : EReal) := by
        refine frequently_lt_of_liminf_lt (h := ?_)
        change bdryValue H w z < _
        rw [hP]
        exact_mod_cast hb
      have hfrS : ∃ᶠ x in 𝓝[S] z, (w x : EReal) ≤ (q : EReal) := by
        rw [Filter.frequently_iff] at hfr ⊢
        intro U hU
        obtain ⟨O, hOo, hzO, hOU⟩ := mem_nhdsWithin.1 hU
        obtain ⟨x, ⟨hxH, hxO⟩, hxb⟩ := hfr (inter_mem_nhdsWithin H (hOo.mem_nhds hzO))
        have hxb' : w x < min q t := by exact_mod_cast hxb
        refine ⟨x, hOU ⟨hxO, hxH, hxb'.trans_le (min_le_right _ _)⟩, ?_⟩
        exact_mod_cast hxb'.le.trans (min_le_left _ _)
      exact liminf_le_of_frequently_le' hfrS
    · rw [min_eq_left hge']
      exact le_antisymm hle_t ((EReal.coe_le_coe_iff.2 hge').trans hge)
  · simp only [hze, ↓reduceIte]
    have hzH : z ∈ H := ⟨mem_ball_zero_iff.2 hzr, lt_of_le_of_ne hzn (Ne.symm hze)⟩
    have hca : ContinuousAt w z := hwc.continuousAt (hHo.mem_nhds hzH)
    have htend : Tendsto w (𝓝[S] z) (𝓝 (w z)) := hca.tendsto.mono_left nhdsWithin_le_nhds
    have hwz : w z = t := by
      refine le_antisymm ?_ (not_lt.1 fun h => hzS ⟨hzH, h⟩)
      exact le_of_tendsto htend (by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact hx.2.le)
    have h := ((continuous_coe_real_ereal.tendsto (w z)).comp htend).liminf_eq
    rw [hwz] at h
    exact h

/-- **Def. 2.5 data on a section** (Savin p. 35): under the hypotheses of `bdryValue_sect_eq`,
`w = secData e A t` on `∂S`, `S = {w < t} ∩ B⁺_r`. -/
theorem hasBdryData_sect {e : E} {r t R2 : ℝ} (hr : 0 < r) (hR2 : R2 < r ^ 2)
    {A : E →L[ℝ] E} {w : E → ℝ} (hw : ConvexOn ℝ (halfBall e r) w)
    (hface : ∀ z : E, ⟪z, e⟫ = 0 → ‖z‖ < r → bdryValue (halfBall e r) w z = (quadP A z : EReal))
    (hsmall : ∀ x ∈ halfBall e r, w x < t → ‖x‖ ^ 2 ≤ R2) :
    HasBdryData {x | x ∈ halfBall e r ∧ w x < t} w (fun z => (secData e A t z : EReal)) :=
  hasBdryData_of_hasBdryValues (hw.subset (fun _ hx => hx.1) (hw.convex_lt t))
    (hasBdryValues_iff.2 fun _ hz => bdryValue_sect_eq hr hR2 hw hface hsmall hz)

end MongeAmpere.BoundaryPointwise

end
