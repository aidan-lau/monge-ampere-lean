/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.IterationBarrier
public import MongeAmpere.Viscosity.Basic

/-!
# Boundary values of the comparison function `w` (Savin Lemma 7.6)

Source: Savin, arXiv 1101.5436, Lemma 7.6, p. 34–35 ("from the definition of `w` and (7.7)
we also obtain (7.9)"). The comparison function `w` solves `det D²w = 1` in a half ball `H`
with data `G` in the sense of [S] Def. 2.5 (`HasBdryData`). We record the facts about its boundary
values used in (7.8)–(7.10):

* `bdryValue_mono_fun`, `bdryValue_anti_set`: monotonicity of `liminf` boundary values;
* `bdryLE_of_convex_le_data`: a continuous convex `ψ ≤ G` on `∂H` lies below `w` on `∂H`
  (the Def. 2.5 envelope dominates convex minorants of the data);
* `bdryValue_le_data`: `w ≤ G` on `∂H`;
* `data_le_bdryValue_of_sphere`: at points of `∂H` on a sphere `|z| = R` with `H ⊆ B_R`,
  `w ≥ G` (affine barriers and continuity of `G`), so `w = G` there;
* `bdryValue_sub_le_data`: on a convex open `Ω' ⊆ H`, `liminf_{Ω'} w ≤ G` at `z ∈ Ω̄' ∩ ∂H`
  (convexity along segments);
* `detHessianGE_smul_add`, `detHessianLE_smul_add`: scaling `c u + d` (MA Lemma A);
* `softThr`, `cutoff8`: the continuous truncations used to build `G`.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryPointwise

open MongeAmpere MongeAmpere.BoundaryViscosity

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Monotonicity of boundary values -/

theorem bdryValue_mono_fun {Ω : Set E} {u u' : E → ℝ} (h : ∀ x ∈ Ω, u x ≤ u' x) (z : E) :
    bdryValue Ω u z ≤ bdryValue Ω u' z :=
  liminf_le_liminf (eventually_nhdsWithin_of_forall fun x hx => by exact_mod_cast h x hx)

theorem bdryValue_anti_set {Ω Ω' : Set E} (h : Ω' ⊆ Ω) (u : E → ℝ) (z : E) :
    bdryValue Ω u z ≤ bdryValue Ω' u z :=
  liminf_le_liminf_of_le (nhdsWithin_mono z h)

/-- `bdryValue` of a function continuous on `Ω̄`, at a point of `Ω̄`. -/
theorem bdryValue_eq_of_continuous {Ω : Set E} {u : E → ℝ} (hu : Continuous u) {z : E}
    (hz : z ∈ closure Ω) : bdryValue Ω u z = (u z : EReal) :=
  bdryValue_eq_of_continuousOn hu.continuousOn hz

/-! ### Def. 2.5 data versus convex minorants -/

/-- **Convex minorants of the data lie below `w` on `∂H`**: if `w = G` on `∂H` in the sense of
Def. 2.5 and `ψ` is continuous, convex, `ψ ≤ G` on `∂H`, then `ψ|_{∂H} ≤ w|_{∂H}`. -/
theorem bdryLE_of_convex_le_data {H : Set E} {w G ψ : E → ℝ}
    (hw : HasBdryData H w fun x => (G x : EReal)) (hψc : Continuous ψ)
    (hψ : ConvexOn ℝ univ ψ) (hle : ∀ z ∈ frontier H, ψ z ≤ G z) : BdryLE H ψ w := by
  unfold BdryLE
  rw [hw]
  rintro ⟨z, t⟩ ⟨hp, hzt⟩
  have hepi : closedConvexHull ℝ (dataGraph H fun x => (G x : EReal)) ⊆
      {p : E × ℝ | ψ p.1 ≤ p.2} := by
    refine closedConvexHull_min ?_ ?_ ?_
    · rintro ⟨x, s⟩ ⟨hx, hxs⟩
      have : G x ≤ s := by simpa using hxs
      exact (hle x hx).trans this
    · have := hψ.convex_epigraph
      intro p hp q hq a b ha hb hab
      have h := this ⟨mem_univ p.1, hp⟩ ⟨mem_univ q.1, hq⟩ ha hb hab
      exact h.2
    · exact isClosed_le (hψc.comp continuous_fst) continuous_snd
  have hzt' : ψ z ≤ t := hepi hp
  rw [mem_bdryGraph_iff]
  refine ⟨hzt.1, ?_⟩
  rw [bdryValue_eq_of_continuous hψc (frontier_subset_closure hzt.1)]
  exact_mod_cast hzt'

/-- `w ≤ G` on `∂H` for Def. 2.5 data. -/
theorem bdryValue_le_data {H : Set E} {w G : E → ℝ} (hw : HasBdryData H w fun x => (G x : EReal))
    {z : E} (hz : z ∈ frontier H) : bdryValue H w z ≤ (G z : EReal) := by
  have hmem : (z, G z) ∈ bdryGraph H w := by
    rw [hw]
    exact ⟨subset_closedConvexHull ⟨hz, le_rfl⟩, ⟨hz, mem_univ _⟩⟩
  exact (mem_bdryGraph_iff.1 hmem).2

/-- `(z, G z) ∈ Ū` for `z ∈ ∂H` and Def. 2.5 data. -/
theorem mem_closure_upperGraph_data {H : Set E} {w G : E → ℝ}
    (hw : HasBdryData H w fun x => (G x : EReal)) {z : E} (hz : z ∈ frontier H) :
    (z, G z) ∈ closure (upperGraph H w) :=
  mem_closure_upperGraph_iff.2 (bdryValue_le_data hw hz)

/-- A real lower bound for an `EReal` by `t ≤ x` for all `t < a`. -/
theorem ereal_le_of_forall_lt {a : ℝ} {x : EReal} (h : ∀ t : ℝ, t < a → (t : EReal) ≤ x) :
    (a : EReal) ≤ x := by
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hxs, hsa⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have h1 := h s (by exact_mod_cast hsa)
  exact absurd (h1.trans_lt hxs) (lt_irrefl _)

/-- **`w = G` on the round part of `∂H`**: if `H ⊆ B_R(0)` and `|z| = R`, `z ∈ ∂H`, then
`G z ≤ liminf w` (affine minorants `G z - η + M(⟪x, z⟫ - R²)` of the data). -/
theorem data_le_bdryValue_of_sphere {H : Set E} {w G : E → ℝ}
    (hw : HasBdryData H w fun x => (G x : EReal)) (hG : Continuous G) {R : ℝ} (hR : 0 < R)
    (hHR : H ⊆ closedBall 0 R) {z : E} (hz : z ∈ frontier H) (hzR : ‖z‖ = R) :
    (G z : EReal) ≤ bdryValue H w z := by
  have hfr : frontier H ⊆ closedBall 0 R :=
    frontier_subset_closure.trans (closure_minimal hHR isClosed_closedBall)
  obtain ⟨m, hm⟩ : ∃ m, ∀ x ∈ closedBall (0 : E) R, m ≤ G x := by
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
      ⟨z, mem_closedBall_zero_iff.2 hzR.le⟩ hG.continuousOn
    exact ⟨G x, fun y hy => hx hy⟩
  refine ereal_le_of_forall_lt fun t ht => ?_
  set η := G z - t with hη
  have hη0 : 0 < η := by linarith
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuous_iff.1 hG z η hη0
  set M := (|G z| + |m| + 1) * 2 / δ ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  set ψ : E → ℝ := fun x => G z - η + M * (⟪x, z⟫ - R ^ 2) with hψ
  have hψc : Continuous ψ := by rw [hψ]; fun_prop
  have hψconv : ConvexOn ℝ univ ψ := by
    have : ConcaveOn ℝ univ ψ ∧ ConvexOn ℝ univ ψ := by
      constructor <;>
      · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
        simp only [hψ, smul_eq_mul, inner_add_left, real_inner_smul_left]
        have : a * (G z - η + M * (⟪x, z⟫ - R ^ 2)) + b * (G z - η + M * (⟪y, z⟫ - R ^ 2)) =
            (a + b) * (G z - η) + M * (a * ⟪x, z⟫ + b * ⟪y, z⟫ - (a + b) * R ^ 2) := by ring
        rw [this, hab]; simp
    exact this.2
  have hkey : ∀ x ∈ closedBall (0 : E) R, ⟪x, z⟫ - R ^ 2 ≤ -(‖x - z‖ ^ 2 / 2) := by
    intro x hx
    have h1 : ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, z⟫ + ‖z‖ ^ 2 := norm_sub_sq_real x z
    have h2 : ‖x‖ ≤ R := mem_closedBall_zero_iff.1 hx
    rw [hzR] at h1
    nlinarith [norm_nonneg x]
  have hle : ∀ x ∈ frontier H, ψ x ≤ G x := by
    intro x hx
    have hxB := hfr hx
    have hk := hkey x hxB
    by_cases hxz : dist x z < δ
    · have h1 := hδG x hxz
      rw [Real.dist_eq, abs_lt] at h1
      have : M * (⟪x, z⟫ - R ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hM0 (by nlinarith [sq_nonneg ‖x - z‖])
      simp only [hψ]; linarith
    · push Not at hxz
      rw [dist_eq_norm] at hxz
      have h1 : M * (⟪x, z⟫ - R ^ 2) ≤ -(|G z| + |m| + 1) := by
        have h2 : δ ^ 2 ≤ ‖x - z‖ ^ 2 := pow_le_pow_left₀ hδ.le hxz 2
        have h3 : M * (⟪x, z⟫ - R ^ 2) ≤ M * (-(‖x - z‖ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hk hM0
        have h4 : M * (-(‖x - z‖ ^ 2 / 2)) ≤ M * (-(δ ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hM0
        have h5 : M * (-(δ ^ 2 / 2)) = -(|G z| + |m| + 1) := by
          rw [hM]; field_simp
        linarith
      have h6 := hm x hxB
      simp only [hψ]
      linarith [le_abs_self (G z), neg_abs_le m]
  have hbd := bdryLE_iff.1 (bdryLE_of_convex_le_data hw hψc hψconv hle) z hz
  rw [bdryValue_eq_of_continuous hψc (frontier_subset_closure hz)] at hbd
  have hψz : ψ z = t := by
    simp only [hψ, real_inner_self_eq_norm_sq, hzR, sub_self, mul_zero, add_zero]; ring
  rwa [hψz] at hbd

/-- **Segment bound** (Savin p. 34–35, (7.9) on `∂B⁺_{1/8} ∩ Ω_v`): for `Ω' ⊆ H` open convex and
`z ∈ Ω̄' ∩ ∂H`, `liminf_{y → z, y ∈ Ω'} w y ≤ G z`. -/
theorem bdryValue_sub_le_data {H Ω' : Set E} {w G : E → ℝ}
    (hw : HasBdryData H w fun x => (G x : EReal)) (hHo : IsOpen H) (hHc : Convex ℝ H)
    (hwc : ConvexOn ℝ H w) (hΩ'o : IsOpen Ω') (hΩ'c : Convex ℝ Ω') (hΩ'H : Ω' ⊆ H) {z : E}
    (hz : z ∈ closure Ω') (hzH : z ∈ frontier H) : bdryValue Ω' w z ≤ (G z : EReal) := by
  rw [← mem_closure_upperGraph_iff]
  obtain ⟨x₀, hx₀⟩ : Ω'.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    rw [h0, closure_empty] at hz
    exact hz
  have hp := mem_closure_upperGraph_data hw hzH
  set f : ℝ → E × ℝ := fun s => (s • x₀ + (1 - s) • z, s * w x₀ + (1 - s) * G z) with hf
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (z, G z)) := by
    have hc : Continuous f := by rw [hf]; fun_prop
    have := hc.tendsto 0
    simp only [hf, zero_smul, sub_zero, one_smul, zero_add, zero_mul, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc (0 : ℝ) 1 :=
    Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hev] with s hs
  refine ⟨combo_mem hΩ'o hΩ'c hx₀ hz hs.1 hs.2, ?_⟩
  exact apply_combo_le_of_mem_closure_upperGraph hHo hHc hwc (hΩ'H hx₀) hs.1 hs.2 hp

/-! ### Scaling of viscosity inequalities -/

theorem detHessianGE_smul_add {U : Set E} {u : E → ℝ} {a : ℝ} (h : DetHessianGE U u a) {c : ℝ}
    (hc : 0 < c) (d : ℝ) : DetHessianGE U (fun x => c * u x + d) (a * c ^ n) := by
  have key := h.affine_image (ContinuousLinearEquiv.refl ℝ E) 0 0 d hc
  have himg : (fun x => (ContinuousLinearEquiv.refl ℝ E) x + 0) '' U = U := by simp
  have hdet : ((ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E)).det = 1 := by
    simp [ContinuousLinearMap.det]
  rw [himg, hdet, one_pow, div_one] at key
  convert key using 2 with x
  simp

theorem detHessianLE_smul_add {U : Set E} {u : E → ℝ} {a : ℝ} (h : DetHessianLE U u a) {c : ℝ}
    (hc : 0 < c) (d : ℝ) : DetHessianLE U (fun x => c * u x + d) (a * c ^ n) := by
  have key := h.affine_image (ContinuousLinearEquiv.refl ℝ E) 0 0 d hc
  have himg : (fun x => (ContinuousLinearEquiv.refl ℝ E) x + 0) '' U = U := by simp
  have hdet : ((ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E)).det = 1 := by
    simp [ContinuousLinearMap.det]
  rw [himg, hdet, one_pow, div_one] at key
  convert key using 2 with x
  simp

/-! ### Truncations -/

/-- Soft thresholding at level `θ`: `0` on `[-θ, θ]`, `t ∓ θ` outside. -/
@[expose] noncomputable def softThr (θ t : ℝ) : ℝ := max (t - θ) 0 + min (t + θ) 0

theorem continuous_softThr (θ : ℝ) : Continuous (softThr θ) := by
  unfold softThr; fun_prop

theorem abs_softThr_sub_le {θ : ℝ} (hθ : 0 ≤ θ) (t : ℝ) : |softThr θ t - t| ≤ θ := by
  unfold softThr
  rcases le_total t (-θ) with h | h
  · rw [max_eq_right (by linarith), min_eq_left (by linarith), abs_le]; constructor <;> linarith
  · rcases le_total t θ with h' | h'
    · rw [max_eq_right (by linarith), min_eq_right (by linarith), abs_le]
      constructor <;> linarith
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), abs_le]
      constructor <;> linarith

theorem softThr_eq_zero {θ t : ℝ} (h : |t| ≤ θ) : softThr θ t = 0 := by
  rw [abs_le] at h
  unfold softThr
  rw [max_eq_right (by linarith), min_eq_right (by linarith)]; simp

theorem abs_softThr_le {θ s t : ℝ} (hθ : 0 ≤ θ) (hs : 0 ≤ s) (h : |t| ≤ θ + s) :
    |softThr θ t| ≤ s := by
  rw [abs_le] at h
  unfold softThr
  rcases le_total (t - θ) 0 with h1 | h1 <;> rcases le_total (t + θ) 0 with h2 | h2
  · rw [max_eq_right h1, min_eq_left h2, abs_le]; constructor <;> linarith
  · rw [max_eq_right h1, min_eq_right h2]; simpa using hs
  · rw [max_eq_left h1, min_eq_left h2, abs_le]; constructor <;> linarith
  · rw [max_eq_left h1, min_eq_right h2, abs_le]; constructor <;> linarith

/-- The cutoff `χ(x) = min 1 (max 0 (2 - 8|x|))`: `1` on `B̄_{1/8}`, `0` off `B_{1/4}`. -/
@[expose] noncomputable def cutoff8 (x : E) : ℝ := min 1 (max 0 (2 - 8 * ‖x‖))

theorem continuous_cutoff8 : Continuous (cutoff8 (n := n)) := by
  unfold cutoff8; fun_prop

theorem cutoff8_nonneg (x : E) : 0 ≤ cutoff8 x :=
  le_min zero_le_one (le_max_left _ _)

theorem cutoff8_le_one (x : E) : cutoff8 x ≤ 1 := min_le_left _ _

theorem cutoff8_eq_one {x : E} (hx : ‖x‖ ≤ 1 / 8) : cutoff8 x = 1 := by
  unfold cutoff8
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

theorem cutoff8_eq_zero {x : E} (hx : 1 / 4 ≤ ‖x‖) : cutoff8 x = 0 := by
  unfold cutoff8
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

end MongeAmpere.BoundaryPointwise

end
