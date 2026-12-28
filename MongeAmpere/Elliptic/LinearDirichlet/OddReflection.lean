/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.TangentialDecay
public import MongeAmpere.Elliptic.LinearDirichlet.Interpolation
public import MongeAmpere.Elliptic.Schauder.Interior.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Odd reflection across the flat boundary

Step L5c of the linear Schauder theory used in the continuity method for (F7).
For a unit vector `e`, `R = reflE e` is the reflection `x ↦ x - 2 ⟪x, e⟫ e` and
`reflExt e σ F` is `F` on `{t > 0}`, `σ ∘ F ∘ R` on `{t < 0}` and the limit from above on
`T = {t = 0}` (`t = ⟪x, e⟫`). If `F` is `β`-Hölder on the half ball `B₁ ∩ {t > 0}`, `σ` is
`1`-Lipschitz and the reflection is compatible with the limits on `T`, then `reflExt e σ F`
is `β`-Hölder on `B₁` with twice the constant (pairs on opposite sides pass through the point
of `T` on their segment). Applied to `v`, `Dv`, `D²v` with the odd reflections `-·`,
`L ↦ -L ∘ R`, `B ↦ -B (R ·) (R ·)`, and glued across `T` by
`hasFDerivAt_of_tendsto_offHyperplane`, this gives the odd reflection of a `C^{2,α}` function
vanishing on `T` with `Δv → 0` at `T`. Compatibility on `T`: tangential derivatives of
functions vanishing on `T` vanish (`eq_zero_of_tendsto_tangential`, a one-dimensional mean
value argument at height `ε → 0`), and `D²v(e, e) = Δv - (tangential trace) → 0`.

## Main results

* `norm_reflExt_sub_le`, `norm_reflExt_le`: Hölder and sup bounds of reflected extensions.
* `eq_zero_of_tendsto_tangential`: tangential derivatives vanish on `T`.
* `sum_apply_stdE_of_tangent`, `sum_apply_reflE_stdE`: trace identities.
* `hasC2AlphaBound_reflExt`: the odd reflection is `C^{2,α}` on `B₁` (constant `2 A`).
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The reflection `x ↦ x - 2 ⟪x, e⟫ e` in the hyperplane `{⟪x, e⟫ = 0}`. -/
noncomputable def reflE (e : E n) : (E n) →L[ℝ] (E n) :=
  ContinuousLinearMap.id ℝ (E n) - (2 : ℝ) • (innerSL ℝ e).smulRight e

theorem reflE_apply (e x : E n) : reflE e x = x - (2 * inner ℝ x e) • e := by
  simp [reflE, real_inner_comm, smul_smul]

theorem inner_reflE {e : E n} (he : ‖e‖ = 1) (x : E n) :
    inner ℝ (reflE e x) e = - inner ℝ x e := by
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [reflE_apply, inner_sub_left, real_inner_smul_left, hee]; ring

theorem reflE_reflE {e : E n} (he : ‖e‖ = 1) (x : E n) : reflE e (reflE e x) = x := by
  rw [reflE_apply (x := reflE e x), inner_reflE he, reflE_apply]
  rw [sub_eq_iff_eq_add]
  rw [show (2 * -inner ℝ x e) • e = -((2 * inner ℝ x e) • e) by rw [← neg_smul]; ring_nf]
  abel

theorem norm_reflE {e : E n} (he : ‖e‖ = 1) (x : E n) : ‖reflE e x‖ = ‖x‖ := by
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have h : ‖reflE e x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, reflE_apply]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hee, real_inner_comm e x]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem reflE_eq_self {e x : E n} (hx : inner ℝ x e = 0) : reflE e x = x := by
  rw [reflE_apply, hx]; simp

theorem opNorm_reflE_le {e : E n} (he : ‖e‖ = 1) : ‖reflE e‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [norm_reflE he, one_mul]

/-- The open upper half space `{⟪x, e⟫ > 0}`. -/
def upperH (e : E n) : Set (E n) := {x | 0 < inner ℝ x e}

theorem isOpen_upperH (e : E n) : IsOpen (upperH e) :=
  isOpen_lt continuous_const (continuous_id.inner continuous_const)

theorem halfBall_eq (e : E n) : unitHalfBall e = ball 0 1 ∩ upperH e := rfl

theorem nhdsWithin_halfBall {e z : E n} (hz : z ∈ ball (0 : E n) 1) :
    𝓝[unitHalfBall e] z = 𝓝[upperH e] z := by
  rw [halfBall_eq, inter_comm]
  exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz))

theorem neBot_upperH {e z : E n} (he : e ≠ 0) (hz : 0 ≤ inner ℝ z e) :
    (𝓝[upperH e] z).NeBot := by
  have := mem_closure_halfSpace he (mem_ball_self (zero_lt_one' ℝ) : z ∈ ball z 1) hz
  exact (mem_closure_iff_nhdsWithin_neBot.1 this).mono (nhdsWithin_mono _ inter_subset_right)

/-- The reflected extension: `F` on `{t > 0}`, `σ ∘ F ∘ reflE e` on `{t < 0}`, the limit from
above on `{t = 0}`. -/
noncomputable def reflExt {G : Type*} [NormedAddCommGroup G] (e : E n) (σ : G → G)
    (F : (E n) → G) (x : E n) : G :=
  if 0 < inner ℝ x e then F x
  else if inner ℝ x e < 0 then σ (F (reflE e x))
  else limUnder (𝓝[upperH e] x) F

section Glue

variable {G : Type*} [NormedAddCommGroup G] {e : E n} {σ : G → G}
  {F : (E n) → G} {H β : ℝ}

theorem reflExt_of_pos (hx : 0 < inner ℝ x e) : reflExt e σ F x = F x := by
  simp [reflExt, hx]

theorem reflExt_of_neg (hx : inner ℝ x e < 0) : reflExt e σ F x = σ (F (reflE e x)) := by
  simp [reflExt, hx, hx.not_gt]

theorem tendsto_reflExt [CompleteSpace G] (he : ‖e‖ = 1) (hβ : 0 < β)
    (hF : ∀ x ∈ unitHalfBall e, ∀ y ∈ unitHalfBall e, ‖F x - F y‖ ≤ H * ‖x - y‖ ^ β)
    {z : E n} (hz : z ∈ ball (0 : E n) 1) (hze : 0 ≤ inner ℝ z e) :
    Tendsto F (𝓝[upperH e] z) (𝓝 (reflExt e σ F z)) := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hcl : z ∈ closure (unitHalfBall e) := mem_closure_halfSpace he0 hz hze
  obtain ⟨L, hL⟩ := exists_tendsto_of_holder hβ hF hcl
  rw [nhdsWithin_halfBall hz] at hL
  rcases hze.lt_or_eq with hpos | hzero
  · rw [reflExt_of_pos hpos]
    have : F z = L := tendsto_nhds_unique (tendsto_pure_nhds F z)
      (hL.mono_left (pure_le_nhdsWithin hpos))
    rw [this]; exact hL
  · have h1 : ¬ 0 < inner ℝ z e := by rw [← hzero]; exact lt_irrefl 0
    have h2 : ¬ inner ℝ z e < 0 := by rw [← hzero]; exact lt_irrefl 0
    simp only [reflExt, h1, h2, ite_false]
    exact tendsto_nhds_limUnder ⟨L, hL⟩

/-- Passing a Hölder-type bound to a limit from above. -/
theorem norm_sub_le_of_tendsto_upperH {z : E n} (hz : 0 ≤ inner ℝ z e) (he : e ≠ 0) {a b : G}
    {y : E n} (hβ : 0 < β) (hF : Tendsto F (𝓝[upperH e] z) (𝓝 a))
    (hb : ∀ᶠ x in 𝓝[upperH e] z, ‖F x - b‖ ≤ H * ‖x - y‖ ^ β) :
    ‖a - b‖ ≤ H * ‖z - y‖ ^ β := by
  have := neBot_upperH he hz
  have h1 : Tendsto (fun x => ‖F x - b‖) (𝓝[upperH e] z) (𝓝 ‖a - b‖) :=
    (hF.sub_const b).norm
  have h2 : Tendsto (fun x : E n => H * ‖x - y‖ ^ β) (𝓝[upperH e] z) (𝓝 (H * ‖z - y‖ ^ β)) := by
    have hc : Continuous fun x : E n => H * ‖x - y‖ ^ β :=
      continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
        fun _ => Or.inr hβ.le)
    exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto h1 h2 hb

theorem eventually_mem_halfBall {z : E n} (hz : z ∈ ball (0 : E n) 1) :
    ∀ᶠ x in 𝓝[upperH e] z, x ∈ unitHalfBall e := by
  rw [← nhdsWithin_halfBall hz]; exact self_mem_nhdsWithin

/-- Hölder bound on the closed upper part. -/
theorem norm_reflExt_sub_le_upper [CompleteSpace G] (he : ‖e‖ = 1) (hβ : 0 < β)
    (hF : ∀ x ∈ unitHalfBall e, ∀ y ∈ unitHalfBall e, ‖F x - F y‖ ≤ H * ‖x - y‖ ^ β)
    {x y : E n} (hx : x ∈ ball (0 : E n) 1) (hxe : 0 ≤ inner ℝ x e)
    (hy : y ∈ ball (0 : E n) 1) (hye : 0 ≤ inner ℝ y e) :
    ‖reflExt e σ F x - reflExt e σ F y‖ ≤ H * ‖x - y‖ ^ β := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  -- first `y' ∈ halfBall e`
  have step : ∀ y' ∈ unitHalfBall e, ‖reflExt e σ F x - F y'‖ ≤ H * ‖x - y'‖ ^ β := by
    intro y' hy'
    refine norm_sub_le_of_tendsto_upperH hxe he0 hβ (tendsto_reflExt he hβ hF hx hxe) ?_
    filter_upwards [eventually_mem_halfBall hx] with x' hx'
    exact hF x' hx' y' hy'
  have h := norm_sub_le_of_tendsto_upperH (F := F) (H := H) (a := reflExt e σ F y)
    (b := reflExt e σ F x) (y := x) hye he0 hβ (tendsto_reflExt he hβ hF hy hye) ?_
  · rw [norm_sub_rev, norm_sub_rev y x] at h; exact h
  · filter_upwards [eventually_mem_halfBall hy] with y' hy'
    rw [norm_sub_rev, norm_sub_rev y' x]; exact step y' hy'

theorem reflExt_of_nonpos (he : ‖e‖ = 1) {x : E n} (hx : inner ℝ x e ≤ 0)
    (hcompat : inner ℝ x e = 0 → σ (reflExt e σ F x) = reflExt e σ F x) :
    reflExt e σ F x = σ (reflExt e σ F (reflE e x)) := by
  rcases hx.lt_or_eq with hneg | hzero
  · rw [reflExt_of_neg hneg, reflExt_of_pos (by rw [inner_reflE he]; linarith)]
  · rw [reflE_eq_self hzero, hcompat hzero]

/-- **Hölder bound for the reflected extension** (both sides, constant `2 H`). -/
theorem norm_reflExt_sub_le [CompleteSpace G] (he : ‖e‖ = 1) (hβ : 0 < β) (hH : 0 ≤ H)
    (hF : ∀ x ∈ unitHalfBall e, ∀ y ∈ unitHalfBall e, ‖F x - F y‖ ≤ H * ‖x - y‖ ^ β)
    (hσ : ∀ g g', ‖σ g - σ g'‖ ≤ ‖g - g'‖)
    (hcompat : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 → σ (reflExt e σ F z) = reflExt e σ F z)
    {x y : E n} (hx : x ∈ ball (0 : E n) 1) (hy : y ∈ ball (0 : E n) 1) :
    ‖reflExt e σ F x - reflExt e σ F y‖ ≤ 2 * H * ‖x - y‖ ^ β := by
  have hRb : ∀ {w : E n}, w ∈ ball (0 : E n) 1 → reflE e w ∈ ball (0 : E n) 1 := fun hw => by
    rw [mem_ball, dist_zero_right, norm_reflE he]; rwa [mem_ball, dist_zero_right] at hw
  have hR : ∀ w w' : E n, ‖reflE e w - reflE e w'‖ = ‖w - w'‖ := fun w w' => by
    rw [← map_sub, norm_reflE he]
  have hlow : ∀ {w w' : E n}, w ∈ ball (0 : E n) 1 → inner ℝ w e ≤ 0 →
      w' ∈ ball (0 : E n) 1 → inner ℝ w' e ≤ 0 →
      ‖reflExt e σ F w - reflExt e σ F w'‖ ≤ H * ‖w - w'‖ ^ β := by
    intro w w' hw hwe hw' hw'e
    rw [reflExt_of_nonpos he hwe (hcompat w hw), reflExt_of_nonpos he hw'e (hcompat w' hw')]
    refine (hσ _ _).trans ?_
    rw [← hR w w']
    exact norm_reflExt_sub_le_upper he hβ hF (hRb hw) (by rw [inner_reflE he]; linarith)
      (hRb hw') (by rw [inner_reflE he]; linarith)
  have hHp : H * ‖x - y‖ ^ β ≤ 2 * H * ‖x - y‖ ^ β := by
    have : 0 ≤ H * ‖x - y‖ ^ β := by positivity
    linarith
  -- opposite sides, through a point of the hyperplane on the segment
  have hopp : ∀ {w w' : E n}, w ∈ ball (0 : E n) 1 → 0 ≤ inner ℝ w e →
      w' ∈ ball (0 : E n) 1 → inner ℝ w' e ≤ 0 →
      ‖reflExt e σ F w - reflExt e σ F w'‖ ≤ 2 * H * ‖w - w'‖ ^ β := by
    intro w w' hw hwe hw' hw'e
    set a := inner ℝ w e
    set b := inner ℝ w' e
    rcases (show 0 ≤ a - b by linarith).lt_or_eq with hab | hab
    · set z : E n := (-b / (a - b)) • w + (a / (a - b)) • w' with hz
      have hzs : z ∈ segment ℝ w w' := ⟨-b / (a - b), a / (a - b), div_nonneg (by linarith) hab.le,
        div_nonneg hwe hab.le, by field_simp; ring, rfl⟩
      have hzb : z ∈ ball (0 : E n) 1 := (convex_ball 0 1).segment_subset hw hw' hzs
      have hze : inner ℝ z e = 0 := by
        rw [hz, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        field_simp; ring
      have h1 : ‖z - w‖ ≤ ‖w - w'‖ := by
        rw [norm_sub_rev w w']; exact norm_sub_le_of_mem_segment hzs
      have h2 : ‖z - w'‖ ≤ ‖w - w'‖ := by
        rw [segment_symm] at hzs; exact norm_sub_le_of_mem_segment hzs
      calc ‖reflExt e σ F w - reflExt e σ F w'‖
          ≤ ‖reflExt e σ F w - reflExt e σ F z‖ + ‖reflExt e σ F z - reflExt e σ F w'‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ H * ‖w - z‖ ^ β + H * ‖z - w'‖ ^ β :=
            add_le_add (norm_reflExt_sub_le_upper he hβ hF hw hwe hzb hze.ge)
              (hlow hzb hze.le hw' hw'e)
        _ ≤ H * ‖w - w'‖ ^ β + H * ‖w - w'‖ ^ β := by
            rw [norm_sub_rev w z]
            gcongr
        _ = 2 * H * ‖w - w'‖ ^ β := by ring
    · have : 0 ≤ inner ℝ w' e := by linarith
      have := norm_reflExt_sub_le_upper (σ := σ) he hβ hF hw hwe hw' this
      have : 0 ≤ H * ‖w - w'‖ ^ β := by positivity
      linarith
  rcases le_total 0 (inner ℝ x e) with hxe | hxe <;>
    rcases le_total 0 (inner ℝ y e) with hye | hye
  · exact (norm_reflExt_sub_le_upper he hβ hF hx hxe hy hye).trans hHp
  · exact hopp hx hxe hy hye
  · rw [norm_sub_rev, norm_sub_rev x y]; exact hopp hy hye hx hxe
  · exact (hlow hx hxe hy hye).trans hHp

/-- Sup bound for the reflected extension. -/
theorem norm_reflExt_le [CompleteSpace G] (he : ‖e‖ = 1) (hβ : 0 < β)
    (hF : ∀ x ∈ unitHalfBall e, ∀ y ∈ unitHalfBall e, ‖F x - F y‖ ≤ H * ‖x - y‖ ^ β)
    (hσ : ∀ g g', ‖σ g - σ g'‖ ≤ ‖g - g'‖) (hσ0 : σ 0 = 0) {M : ℝ}
    (hM : ∀ x ∈ unitHalfBall e, ‖F x‖ ≤ M)
    (hcompat : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 → σ (reflExt e σ F z) = reflExt e σ F z)
    {x : E n} (hx : x ∈ ball (0 : E n) 1) : ‖reflExt e σ F x‖ ≤ M := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hup : ∀ {w : E n}, w ∈ ball (0 : E n) 1 → 0 ≤ inner ℝ w e → ‖reflExt e σ F w‖ ≤ M := by
    intro w hw hwe
    have := neBot_upperH he0 hwe
    refine le_of_tendsto (tendsto_reflExt he hβ hF hw hwe).norm ?_
    filter_upwards [eventually_mem_halfBall hw] with x' hx'
    exact hM x' hx'
  rcases le_total 0 (inner ℝ x e) with hxe | hxe
  · exact hup hx hxe
  · rw [reflExt_of_nonpos he hxe (hcompat x hx)]
    have := hσ (reflExt e σ F (reflE e x)) 0
    rw [hσ0, sub_zero, sub_zero] at this
    refine this.trans (hup ?_ (by rw [inner_reflE he]; linarith))
    rw [mem_ball, dist_zero_right, norm_reflE he]; rwa [mem_ball, dist_zero_right] at hx

end Glue

/-- **Tangential derivatives vanish on the flat part**: if `g → 0` at every point of the flat
part `T = B₁ ∩ {t = 0}` (from above) and `D g y τ → ℓ` at `z ∈ T` for a tangential `τ`, then
`ℓ = 0`. -/
theorem eq_zero_of_tendsto_tangential {e : E n} (he : ‖e‖ = 1) {g : (E n) → ℝ}
    {D : (E n) → (E n) →L[ℝ] ℝ} (hD : ∀ y ∈ unitHalfBall e, HasFDerivAt g (D y) y)
    (h0 : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 → Tendsto g (𝓝[upperH e] z) (𝓝 0))
    {z : E n} (hz : z ∈ ball (0 : E n) 1) (hze : inner ℝ z e = 0) {τ : E n}
    (hτ : inner ℝ τ e = 0) {ℓ : ℝ} (hℓ : Tendsto (fun y => D y τ) (𝓝[upperH e] z) (𝓝 ℓ)) :
    ℓ = 0 := by
  by_contra hne
  have hδ : 0 < |ℓ| / 2 := by positivity
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhdsWithin_iff.1
    (hℓ.eventually (Metric.ball_mem_nhds ℓ hδ))
  have hz1 : ‖z‖ < 1 := by rwa [mem_ball, dist_zero_right] at hz
  set r' := min r (1 - ‖z‖) with hr'
  have hr'0 : 0 < r' := lt_min hr (by linarith)
  set s := r' / (2 * (‖τ‖ + 1)) with hs
  have hs0 : 0 < s := by positivity
  have hsτ : s * ‖τ‖ < r' / 2 := by
    rw [hs, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg τ]
  have hsub : ∀ w : E n, ‖w‖ < r' → z + w ∈ ball z r ∩ ball (0 : E n) 1 := by
    intro w hw
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hw.trans_le (min_le_left _ _)
    · rw [mem_ball, dist_zero_right]
      calc ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le _ _
        _ < 1 := by have := min_le_right r (1 - ‖z‖); linarith
  -- the mean value inequality at height `ε`
  have key : ∀ ε : ℝ, 0 < ε → ε < r' / 2 →
      |g (z + s • τ + ε • e) - g (z + ε • e) - s * ℓ| ≤ |ℓ| / 2 * s := by
    intro ε hε hεr
    set φ : ℝ → ℝ := fun u => g (z + ε • e + u • τ) - u * ℓ with hφ
    have hmem : ∀ u ∈ Icc (0 : ℝ) s, z + ε • e + u • τ ∈ unitHalfBall e ∩ ball z r := by
      intro u hu
      have hw : ‖ε • e + u • τ‖ < r' := by
        calc ‖ε • e + u • τ‖ ≤ ‖ε • e‖ + ‖u • τ‖ := norm_add_le _ _
          _ = ε + u * ‖τ‖ := by
            rw [norm_smul, norm_smul, he, Real.norm_of_nonneg hε.le,
              Real.norm_of_nonneg hu.1, mul_one]
          _ < r' := by nlinarith [hu.2, norm_nonneg τ]
      obtain ⟨h1, h2⟩ := hsub _ hw
      rw [← add_assoc] at h1 h2
      refine ⟨⟨h2, ?_⟩, h1⟩
      change 0 < inner ℝ (z + ε • e + u • τ) e
      rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, hze, hτ,
        hee]
      linarith
    have hderiv : ∀ u ∈ Icc (0 : ℝ) s,
        HasDerivWithinAt φ (D (z + ε • e + u • τ) τ - ℓ) (Icc 0 s) u := by
      intro u hu
      have hc : HasDerivAt (fun u : ℝ => z + ε • e + u • τ) τ u := by
        simpa using ((hasDerivAt_id u).smul_const τ).const_add (z + ε • e)
      have := (hD _ (hmem u hu).1).comp_hasDerivAt u hc
      have h2 : HasDerivAt (fun u : ℝ => u * ℓ) ℓ u := by
        simpa using (hasDerivAt_id u).mul_const ℓ
      exact (this.sub h2).hasDerivWithinAt
    have hbound : ∀ u ∈ Icc (0 : ℝ) s, ‖D (z + ε • e + u • τ) τ - ℓ‖ ≤ |ℓ| / 2 := by
      intro u hu
      have := hrs ⟨(hmem u hu).2, (hmem u hu).1.2⟩
      have h' : dist (D (z + ε • e + u • τ) τ) ℓ < |ℓ| / 2 := this
      rw [Real.dist_eq] at h'
      rw [Real.norm_eq_abs]; exact h'.le
    have := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (left_mem_Icc.2 hs0.le) (right_mem_Icc.2 hs0.le)
    simp only [hφ, zero_smul, add_zero, zero_mul, sub_zero, Real.norm_eq_abs,
      abs_of_pos hs0] at this
    have e1 : z + ε • e + s • τ = z + s • τ + ε • e := by abel
    rw [e1] at this
    convert this using 2
    ring
  -- let `ε → 0`
  have hT : ∀ p : E n, p ∈ ball (0 : E n) 1 → inner ℝ p e = 0 →
      Tendsto (fun ε : ℝ => g (p + ε • e)) (𝓝[>] 0) (𝓝 0) := by
    intro p hp hpe
    refine (h0 p hp hpe).comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun ε : ℝ => p + ε • e := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      change 0 < inner ℝ (p + ε • e) e
      rw [inner_add_left, real_inner_smul_left, hpe, hee]
      simpa using hε
  have hzs : z + s • τ ∈ ball (0 : E n) 1 := (hsub (s • τ) (by
    rw [norm_smul, Real.norm_of_nonneg hs0.le]; linarith)).2
  have hzse : inner ℝ (z + s • τ) e = 0 := by
    rw [inner_add_left, real_inner_smul_left, hze, hτ]; ring
  have hlim : Tendsto (fun ε : ℝ => |g (z + s • τ + ε • e) - g (z + ε • e) - s * ℓ|) (𝓝[>] 0)
      (𝓝 |0 - 0 - s * ℓ|) :=
    (((hT _ hzs hzse).sub (hT z hz hze)).sub_const _).abs
  have hle : |0 - 0 - s * ℓ| ≤ |ℓ| / 2 * s := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hr'0)] with ε hε
    exact key ε hε.1 hε.2
  rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_pos hs0] at hle
  have : |ℓ| ≤ |ℓ| / 2 := by nlinarith
  have : |ℓ| = 0 := by linarith [abs_nonneg ℓ]
  exact hne (abs_eq_zero.1 this)

section Algebra

variable {e : E n}

theorem reflE_self (he : ‖e‖ = 1) : reflE e e = -e := by
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [reflE_apply, hee]; module

theorem inner_tangent_part (he : ‖e‖ = 1) (h : E n) : inner ℝ (h - inner ℝ h e • e) e = 0 := by
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [inner_sub_left, real_inner_smul_left, hee]; ring

theorem eq_tangent_add (h : E n) : h = (h - inner ℝ h e • e) + inner ℝ h e • e := by abel

/-- A linear form vanishing on tangential vectors is odd-compatible: `-L (R h) = L h`. -/
theorem neg_apply_reflE_of_tangent (he : ‖e‖ = 1) {L : (E n) →L[ℝ] ℝ}
    (hL : ∀ τ : E n, inner ℝ τ e = 0 → L τ = 0) (h : E n) : -L (reflE e h) = L h := by
  have hτ := hL _ (inner_tangent_part he h)
  conv_rhs => rw [eq_tangent_add (e := e) h]
  conv_lhs => rw [eq_tangent_add (e := e) h]
  rw [map_add, map_smul, reflE_eq_self (inner_tangent_part he h), reflE_self he]
  simp only [map_add, map_smul, map_neg, smul_eq_mul, hτ]
  ring

/-- A bilinear form vanishing on pairs of tangential vectors and on `(e, e)` is
odd-compatible: `-B (R h) (R k) = B h k`. -/
theorem neg_apply_reflE_reflE_of_tangent (he : ‖e‖ = 1) {B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ}
    (hB : ∀ τ σ : E n, inner ℝ τ e = 0 → inner ℝ σ e = 0 → B τ σ = 0) (hBe : B e e = 0)
    (h k : E n) : -B (reflE e h) (reflE e k) = B h k := by
  have h0 := hB _ _ (inner_tangent_part he h) (inner_tangent_part he k)
  conv_rhs => rw [eq_tangent_add (e := e) h, eq_tangent_add (e := e) k]
  conv_lhs => rw [eq_tangent_add (e := e) h, eq_tangent_add (e := e) k]
  rw [map_add, map_smul, reflE_eq_self (inner_tangent_part he h), reflE_self he,
    map_add (reflE e), map_smul (reflE e), reflE_eq_self (inner_tangent_part he k),
    reflE_self he]
  simp only [map_add, map_smul, map_neg, add_apply,
    smul_apply, neg_apply, smul_eq_mul, h0, hBe]
  ring

theorem inner_stdE (e : E n) (i : Fin n) : inner ℝ (stdE i) e = e i := by
  simp [stdE, EuclideanSpace.inner_single_left]

theorem sum_smul_stdE (e : E n) : ∑ i, e i • stdE i = e := by
  ext j
  simp [stdE, Pi.single_apply]

theorem sum_sq_coord (he : ‖e‖ = 1) : ∑ i, e i * e i = 1 := by
  have : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [← this, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq]

/-- If `B` vanishes on tangential pairs then its trace is `B e e`. -/
theorem sum_apply_stdE_of_tangent (he : ‖e‖ = 1) {B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ}
    (hB : ∀ τ σ : E n, inner ℝ τ e = 0 → inner ℝ σ e = 0 → B τ σ = 0) :
    ∑ i, B (stdE i) (stdE i) = B e e := by
  have key : ∀ i, B (stdE i) (stdE i) = e i * B (stdE i - e i • e) e +
      e i * B e (stdE i - e i • e) + e i * e i * B e e := by
    intro i
    have h0 := hB _ _ (inner_tangent_part he (stdE i)) (inner_tangent_part he (stdE i))
    rw [inner_stdE] at h0
    conv_lhs => rw [eq_tangent_add (e := e) (stdE i)]
    simp only [inner_stdE, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul, h0]
    ring
  have hsum : ∑ i, e i • (stdE i - e i • e) = 0 := by
    simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, sum_smul_stdE, ← Finset.sum_smul,
      sum_sq_coord he, one_smul, sub_self]
  have h1 : ∑ i, e i * B (stdE i - e i • e) e = 0 := by
    have := congrArg (fun v => B v e) hsum
    simpa [map_sum, map_smul] using this
  have h2 : ∑ i, e i * B e (stdE i - e i • e) = 0 := by
    have := congrArg (fun v => B e v) hsum
    simpa [map_sum, map_smul] using this
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_add_distrib, h1,
    h2, ← Finset.sum_mul, sum_sq_coord he]
  ring

/-- The trace is invariant under the reflection. -/
theorem sum_apply_reflE_stdE (he : ‖e‖ = 1) (B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) :
    ∑ i, B (reflE e (stdE i)) (reflE e (stdE i)) = ∑ i, B (stdE i) (stdE i) := by
  have key : ∀ i, B (reflE e (stdE i)) (reflE e (stdE i)) = B (stdE i) (stdE i) -
      2 * (e i * B (stdE i) e) - 2 * (e i * B e (stdE i)) + 4 * (e i * e i) * B e e := by
    intro i
    rw [reflE_apply, inner_stdE]
    simp only [map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul]
    ring
  have h1 : ∑ i, e i * B (stdE i) e = B e e := by
    have := congrArg (fun v => B v e) (sum_smul_stdE e)
    simpa [map_sum, map_smul] using this
  have h2 : ∑ i, e i * B e (stdE i) = B e e := by
    have := congrArg (fun v => B e v) (sum_smul_stdE e)
    simpa [map_sum, map_smul] using this
  have h3 : ∑ i, 4 * (e i * e i) * B e e = 4 * B e e := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_sq_coord he, mul_one]
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, h3, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
  ring

/-- Sums against an eigenvector: `∑ᵢ (∑ⱼ aᵢⱼ eⱼ) Fᵢ = c ∑ᵢ eᵢ Fᵢ`. -/
theorem sum_sum_mul_eigen {a : Fin n → Fin n → ℝ} {c : ℝ} {e : E n}
    (hae : ∀ i, ∑ j, a i j * e j = c * e i) (F : Fin n → ℝ) :
    ∑ i, ∑ j, a i j * e j * F i = c * ∑ i, e i * F i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, hae i]; ring

theorem sum_sum_mul_eigen' {a : Fin n → Fin n → ℝ} {c : ℝ} {e : E n}
    (ha : ∀ i j, a i j = a j i) (hae : ∀ i, ∑ j, a i j * e j = c * e i) (F : Fin n → ℝ) :
    ∑ i, ∑ j, a i j * e i * F j = c * ∑ j, e j * F j := by
  rw [Finset.sum_comm]
  have hae' : ∀ j, ∑ i, a j i * e i = c * e j := hae
  convert sum_sum_mul_eigen (a := fun j i => a j i) hae' F using 1
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [ha]

/-- If `a` is symmetric with eigenvector `e` (`a e = c e`) and `B` vanishes on tangential
pairs, then `∑ a_ij B(eᵢ, eⱼ) = c B(e, e)`. -/
theorem sum_mul_apply_stdE_of_tangent (he : ‖e‖ = 1) {a : Fin n → Fin n → ℝ} {c : ℝ}
    (ha : ∀ i j, a i j = a j i) (hae : ∀ i, ∑ j, a i j * e j = c * e i)
    {B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ}
    (hB : ∀ τ σ : E n, inner ℝ τ e = 0 → inner ℝ σ e = 0 → B τ σ = 0) :
    ∑ i, ∑ j, a i j * B (stdE i) (stdE j) = c * B e e := by
  set τ : Fin n → E n := fun i => stdE i - e i • e with hτ
  have hτe : ∀ i, inner ℝ (τ i) e = 0 := fun i => by
    have := inner_tangent_part he (stdE i); rwa [inner_stdE] at this
  have key : ∀ i j, a i j * B (stdE i) (stdE j) = a i j * e j * B (τ i) e +
      a i j * e i * B e (τ j) + a i j * e j * (e i * B e e) := by
    intro i j
    have h0 := hB _ _ (hτe i) (hτe j)
    have hi : stdE i = τ i + e i • e := by simp [τ]
    have hj : stdE j = τ j + e j • e := by simp [τ]
    rw [hi, hj]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h0]
    ring
  have hsum : ∑ i, e i • τ i = 0 := by
    simp only [τ, smul_sub, smul_smul, Finset.sum_sub_distrib, sum_smul_stdE, ← Finset.sum_smul,
      sum_sq_coord he, one_smul, sub_self]
  have h1 : ∑ i, e i * B (τ i) e = 0 := by
    have := congrArg (fun v => B v e) hsum
    simpa [map_sum, map_smul] using this
  have h2 : ∑ i, e i * B e (τ i) = 0 := by
    have := congrArg (fun v => B e v) hsum
    simpa [map_sum, map_smul] using this
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
  simp only [Finset.sum_add_distrib]
  rw [sum_sum_mul_eigen hae, sum_sum_mul_eigen' ha hae, sum_sum_mul_eigen hae, h1, h2]
  simp only [← mul_assoc, ← Finset.sum_mul, sum_sq_coord he]
  ring

/-- If `a` is symmetric with eigenvector `e`, then `∑ a_ij B(R eᵢ, R eⱼ) = ∑ a_ij B(eᵢ, eⱼ)`. -/
theorem sum_mul_apply_reflE_stdE (he : ‖e‖ = 1) {a : Fin n → Fin n → ℝ} {c : ℝ}
    (ha : ∀ i j, a i j = a j i) (hae : ∀ i, ∑ j, a i j * e j = c * e i)
    (B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) :
    ∑ i, ∑ j, a i j * B (reflE e (stdE i)) (reflE e (stdE j)) =
      ∑ i, ∑ j, a i j * B (stdE i) (stdE j) := by
  have key : ∀ i j, a i j * B (reflE e (stdE i)) (reflE e (stdE j)) =
      a i j * B (stdE i) (stdE j) + (-2) * (a i j * e j * B (stdE i) e) +
      (-2) * (a i j * e i * B e (stdE j)) + 4 * (a i j * e j * (e i * B e e)) := by
    intro i j
    rw [reflE_apply, reflE_apply, inner_stdE, inner_stdE]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    ring
  have h1 : ∑ i, e i * B (stdE i) e = B e e := by
    have := congrArg (fun v => B v e) (sum_smul_stdE e)
    simpa [map_sum, map_smul] using this
  have h2 : ∑ i, e i * B e (stdE i) = B e e := by
    have := congrArg (fun v => B e v) (sum_smul_stdE e)
    simpa [map_sum, map_smul] using this
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_sum_mul_eigen hae, sum_sum_mul_eigen' ha hae, sum_sum_mul_eigen hae, h1, h2]
  simp only [← mul_assoc, ← Finset.sum_mul, sum_sq_coord he]
  ring

end Algebra

section Main

variable {e : E n}

/-- Precomposition with the reflection on linear forms. -/
noncomputable def precR (e : E n) : ((E n) →L[ℝ] ℝ) →L[ℝ] ((E n) →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (E n) (E n) ℝ).flip (reflE e)

/-- The odd reflection of a first derivative: `L ↦ -(L ∘ R)`. -/
noncomputable def refl1 (e : E n) : ((E n) →L[ℝ] ℝ) →L[ℝ] ((E n) →L[ℝ] ℝ) := -precR e

/-- The odd reflection of a second derivative: `B ↦ -B (R ·) (R ·)`. -/
noncomputable def refl2 (e : E n) (B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) :
    (E n) →L[ℝ] (E n) →L[ℝ] ℝ :=
  -((precR e).comp (B.comp (reflE e)))

theorem refl1_apply (L : (E n) →L[ℝ] ℝ) (h : E n) : refl1 e L h = -L (reflE e h) := rfl

theorem refl2_apply (B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) (h k : E n) :
    refl2 e B h k = -B (reflE e h) (reflE e k) := rfl

theorem norm_refl1_apply_le (he : ‖e‖ = 1) (L : (E n) →L[ℝ] ℝ) : ‖refl1 e L‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => by
    rw [refl1_apply, norm_neg]
    refine (L.le_opNorm _).trans ?_
    rw [norm_reflE he]

theorem norm_refl2_apply_le (he : ‖e‖ = 1) (B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) :
    ‖refl2 e B‖ ≤ ‖B‖ :=
  ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg B) fun h k => by
    rw [refl2_apply, norm_neg]
    refine (B.le_opNorm₂ _ _).trans ?_
    rw [norm_reflE he, norm_reflE he]

theorem continuousOn_of_holder {G : Type*} [NormedAddCommGroup G] {s : Set (E n)}
    {F : (E n) → G} {C β : ℝ} (hβ : 0 < β)
    (h : ∀ x ∈ s, ∀ y ∈ s, ‖F x - F y‖ ≤ C * ‖x - y‖ ^ β) : ContinuousOn F s := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun y : E n => C * ‖y - x‖ ^ β :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
      fun _ => Or.inr hβ.le)
  have h0 : Tendsto (fun y : E n => C * ‖y - x‖ ^ β) (𝓝[s] x) (𝓝 0) := by
    have := hc.continuousAt (x := x)
    rw [ContinuousAt, sub_self, norm_zero, Real.zero_rpow hβ.ne', mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact h y hy x hx

/-- **Gluing across the hyperplane**: derivatives off `{t = 0}` with a continuous candidate on
the ball give derivatives everywhere on the ball. -/
theorem hasFDerivAt_of_offHyperplane {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (he : ‖e‖ = 1) {F : (E n) → G} {F' : (E n) → (E n) →L[ℝ] G}
    (hFc : ContinuousOn F (ball 0 1)) (hF'c : ContinuousOn F' (ball 0 1))
    (hoff : ∀ x ∈ ball (0 : E n) 1, inner ℝ x e ≠ 0 → HasFDerivAt F (F' x) x)
    {x : E n} (hx : x ∈ ball (0 : E n) 1) : HasFDerivAt F (F' x) x := by
  by_cases hxe : inner ℝ x e ≠ 0
  · exact hoff x hx hxe
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hx1 : ‖x‖ < 1 := by rwa [mem_ball, dist_zero_right] at hx
  have hsub : ball x (1 - ‖x‖) ⊆ ball (0 : E n) 1 := by
    intro y hy
    rw [mem_ball, dist_eq_norm] at hy
    rw [mem_ball, dist_zero_right]
    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ < 1 := by linarith
  refine hasFDerivAt_of_tendsto_offHyperplane he0 (by linarith) (hFc.mono hsub)
    (fun y hy hye => (hoff y (hsub hy) hye).differentiableAt) ?_
  have h1 : Tendsto F' (𝓝[{y | inner ℝ y e ≠ 0}] x) (𝓝 (F' x)) :=
    ((hF'c x hx).continuousAt (isOpen_ball.mem_nhds hx)).tendsto.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hx), self_mem_nhdsWithin]
    with y hy hye
  exact (hoff y hy hye).fderiv.symm

theorem contDiffOn_two_of_hasFDerivAt {s : Set (E n)} (hs : IsOpen s) {F : (E n) → ℝ}
    {F1 : (E n) → (E n) →L[ℝ] ℝ} {F2 : (E n) → (E n) →L[ℝ] (E n) →L[ℝ] ℝ}
    (h0 : ∀ x ∈ s, HasFDerivAt F (F1 x) x) (h1 : ∀ x ∈ s, HasFDerivAt F1 (F2 x) x)
    (h2 : ContinuousOn F2 s) : ContDiffOn ℝ 2 F s := by
  have e1 : EqOn (fderiv ℝ F) F1 s := fun x hx => (h0 x hx).fderiv
  have e2 : EqOn (fderiv ℝ F1) F2 s := fun x hx => (h1 x hx).fderiv
  have hF1 : ContDiffOn ℝ 1 F1 s := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.2 (h2.congr e2)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hs]
  exact ⟨fun x hx => (h0 x hx).differentiableAt.differentiableWithinAt, by simp,
    hF1.congr e1⟩

theorem refl2_sub (B B' : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) :
    refl2 e B - refl2 e B' = refl2 e (B - B') := by
  ext h k
  simp only [sub_apply, refl2_apply]
  ring

/-- **Odd reflection (L5c)**. If `v ∈ C^{2,α}` on the half ball (`HasC2AlphaBound` with
constant `A`), `v → 0` and `a : D²v → 0` at the flat part `T = B₁ ∩ {⟪x, e⟫ = 0}` for a
constant symmetric matrix `a` with `a e = c e`, `c ≠ 0` (e.g. `a = I`), then the odd
reflection `v̄ = reflExt e (-·) v` (`v` on `{t > 0}`, `-v ∘ R` on `{t < 0}`, `0` on `T`) is
`C^{2,α}` on the whole ball with constant `2 A`, and `D²v̄ = reflExt e (refl2 e) D²v`. -/
theorem hasC2AlphaBound_reflExt (he : ‖e‖ = 1) {v : (E n) → ℝ} {α A : ℝ} (hα₀ : 0 < α)
    (hv : MongeAmpere.HasC2AlphaBound (unitHalfBall e) v α A)
    (h0 : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 → Tendsto v (𝓝[upperH e] z) (𝓝 0))
    {a : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (ha : ∀ i j, a i j = a j i)
    (hae : ∀ i, ∑ j, a i j * e j = c * e i) (hc : c ≠ 0)
    (h2 : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 →
      Tendsto (fun y => ∑ i, ∑ j, a i j * fderiv ℝ (fderiv ℝ v) y (stdE i) (stdE j))
        (𝓝[upperH e] z) (𝓝 0)) :
    MongeAmpere.HasC2AlphaBound (ball 0 1) (reflExt e (fun c : ℝ => -c) v) α (2 * A) ∧
      (∀ x ∈ ball (0 : E n) 1, fderiv ℝ (fderiv ℝ (reflExt e (fun c : ℝ => -c) v)) x =
        reflExt e (refl2 e) (fderiv ℝ (fderiv ℝ v)) x) ∧
      ∀ M : ℝ, (∀ x ∈ unitHalfBall e, |v x| ≤ M) →
        ∀ x ∈ ball (0 : E n) 1, |reflExt e (fun c : ℝ => -c) v x| ≤ M := by
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  obtain ⟨hPo, hvc, hvb⟩ := hv
  set P := unitHalfBall e
  set W0 := reflExt e (fun c : ℝ => -c) v with hW0
  set W1 := reflExt e (refl1 e) (fderiv ℝ v) with hW1
  set W2 := reflExt e (refl2 e) (fderiv ℝ (fderiv ℝ v)) with hW2
  have hmid : (1 / 2 : ℝ) • e ∈ P := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, he]; norm_num
    · change 0 < inner ℝ ((1 / 2 : ℝ) • e) e
      rw [real_inner_smul_left, hee]; norm_num
  have hA : 0 ≤ A := (abs_nonneg _).trans (hvb _ hmid _ hmid).1
  have hvd : ∀ y ∈ P, HasFDerivAt v (fderiv ℝ v y) y := fun y hy =>
    ((hvc.differentiableOn (by norm_num)).differentiableAt (hPo.mem_nhds hy)).hasFDerivAt
  have hDvc : ContDiffOn ℝ 1 (fderiv ℝ v) P := hvc.fderiv_of_isOpen hPo (by norm_num)
  have hDvd : ∀ y ∈ P, HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) y) y := fun y hy =>
    ((hDvc.differentiableOn (by norm_num)).differentiableAt (hPo.mem_nhds hy)).hasFDerivAt
  have hPc : Convex ℝ P := convex_unitHalfBall e
  -- Hölder bounds on the half ball
  have H0 : ∀ x ∈ P, ∀ y ∈ P, ‖v x - v y‖ ≤ A * ‖x - y‖ ^ (1 : ℝ) := by
    intro x hx y hy
    rw [Real.rpow_one]
    exact hPc.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hvd z hz).differentiableAt)
      (fun z hz => (hvb z hz z hz).2.1) hy hx
  have H1 : ∀ x ∈ P, ∀ y ∈ P, ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ A * ‖x - y‖ ^ (1 : ℝ) := by
    intro x hx y hy
    rw [Real.rpow_one]
    exact norm_fderiv_sub_le_of_hess hPo hPc hvc (fun z hz => (hvb z hz z hz).2.2.1) hx hy
  have H2 : ∀ x ∈ P, ∀ y ∈ P,
      ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ ≤ A * ‖x - y‖ ^ α := by
    intro x hx y hy
    rw [← dist_eq_norm x y]; exact (hvb x hx y hy).2.2.2
  -- values on the flat part
  have T0 : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 → W0 z = 0 := fun z hz hze => by
    have := neBot_upperH he0 hze.ge
    exact tendsto_nhds_unique (tendsto_reflExt he one_pos H0 hz hze.ge) (h0 z hz hze)
  have T1t : ∀ z ∈ ball (0 : E n) 1, 0 ≤ inner ℝ z e →
      Tendsto (fderiv ℝ v) (𝓝[upperH e] z) (𝓝 (W1 z)) := fun z hz hze =>
    tendsto_reflExt he one_pos H1 hz hze
  have T2t : ∀ z ∈ ball (0 : E n) 1, 0 ≤ inner ℝ z e →
      Tendsto (fderiv ℝ (fderiv ℝ v)) (𝓝[upperH e] z) (𝓝 (W2 z)) := fun z hz hze =>
    tendsto_reflExt he hα₀ H2 hz hze
  have T1 : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 → ∀ τ : E n, inner ℝ τ e = 0 →
      W1 z τ = 0 := fun z hz hze τ hτ =>
    eq_zero_of_tendsto_tangential he hvd h0 hz hze hτ
      (((ContinuousLinearMap.apply ℝ ℝ τ).continuous.tendsto _).comp (T1t z hz hze.ge))
  have T2 : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 → ∀ τ σ : E n, inner ℝ τ e = 0 →
      inner ℝ σ e = 0 → W2 z τ σ = 0 := by
    intro z hz hze τ σ hτ hσ
    have hD : ∀ y ∈ P, HasFDerivAt (fun y => fderiv ℝ v y σ)
        ((fderiv ℝ v y).comp (0 : (E n) →L[ℝ] (E n)) +
          (fderiv ℝ (fderiv ℝ v) y).flip σ) y :=
      fun y hy => (hDvd y hy).clm_apply (hasFDerivAt_const σ y)
    refine eq_zero_of_tendsto_tangential he hD ?_ hz hze hτ ?_
    · intro z' hz' hz'e
      have := ((ContinuousLinearMap.apply ℝ ℝ σ).continuous.tendsto _).comp
        (T1t z' hz' hz'e.ge)
      rwa [ContinuousLinearMap.apply_apply, T1 z' hz' hz'e σ hσ] at this
    · have := ((ContinuousLinearMap.apply ℝ ℝ σ).continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ _ τ).continuous.tendsto _).comp (T2t z hz hze.ge))
      refine this.congr fun y => ?_
      simp
  have T2e : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 → W2 z e e = 0 := by
    intro z hz hze
    have := neBot_upperH he0 hze.ge
    have hlim : Tendsto (fun y => ∑ i, ∑ j, a i j * fderiv ℝ (fderiv ℝ v) y (stdE i) (stdE j))
        (𝓝[upperH e] z) (𝓝 (∑ i, ∑ j, a i j * W2 z (stdE i) (stdE j))) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      exact (((ContinuousLinearMap.apply ℝ ℝ (stdE j)).continuous.tendsto _).comp
        (((ContinuousLinearMap.apply ℝ _ (stdE i)).continuous.tendsto _).comp
          (T2t z hz hze.ge))).const_mul _
    have := tendsto_nhds_unique hlim (h2 z hz hze)
    rw [sum_mul_apply_stdE_of_tangent he ha hae (T2 z hz hze)] at this
    exact (mul_eq_zero.1 this).resolve_left hc
  -- compatibility of the reflections on the flat part
  have C0 : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 → -W0 z = W0 z := fun z hz hze => by
    rw [T0 z hz hze, neg_zero]
  have C1 : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 → refl1 e (W1 z) = W1 z :=
    fun z hz hze => by
      ext h
      rw [refl1_apply]
      exact neg_apply_reflE_of_tangent he (T1 z hz hze) h
  have C2 : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 → refl2 e (W2 z) = W2 z :=
    fun z hz hze => by
      ext h k
      rw [refl2_apply]
      exact neg_apply_reflE_reflE_of_tangent he (T2 z hz hze) (T2e z hz hze) h k
  -- Hölder bounds and sup bounds on the ball
  have hσ0 : ∀ g g' : ℝ, ‖-g - -g'‖ ≤ ‖g - g'‖ := fun g g' => by
    rw [show -g - -g' = -(g - g') by ring, norm_neg]
  have hσ1 : ∀ g g' : (E n) →L[ℝ] ℝ, ‖refl1 e g - refl1 e g'‖ ≤ ‖g - g'‖ := fun g g' => by
    rw [← map_sub]; exact norm_refl1_apply_le he _
  have hσ2 : ∀ g g' : (E n) →L[ℝ] (E n) →L[ℝ] ℝ, ‖refl2 e g - refl2 e g'‖ ≤ ‖g - g'‖ :=
    fun g g' => by rw [refl2_sub]; exact norm_refl2_apply_le he _
  have G0 := fun x (hx : x ∈ ball (0 : E n) 1) y (hy : y ∈ ball (0 : E n) 1) =>
    norm_reflExt_sub_le he one_pos hA H0 hσ0 C0 hx hy
  have G1 := fun x (hx : x ∈ ball (0 : E n) 1) y (hy : y ∈ ball (0 : E n) 1) =>
    norm_reflExt_sub_le he one_pos hA H1 hσ1 C1 hx hy
  have G2 := fun x (hx : x ∈ ball (0 : E n) 1) y (hy : y ∈ ball (0 : E n) 1) =>
    norm_reflExt_sub_le he hα₀ hA H2 hσ2 C2 hx hy
  have B0 := fun x (hx : x ∈ ball (0 : E n) 1) =>
    norm_reflExt_le he one_pos H0 hσ0 neg_zero (fun y hy => (hvb y hy y hy).1) C0 hx
  have B1 := fun x (hx : x ∈ ball (0 : E n) 1) =>
    norm_reflExt_le he one_pos H1 hσ1 (map_zero _) (fun y hy => (hvb y hy y hy).2.1) C1 hx
  have B2 := fun x (hx : x ∈ ball (0 : E n) 1) =>
    norm_reflExt_le he hα₀ H2 hσ2 (by ext; simp [refl2_apply])
      (fun y hy => (hvb y hy y hy).2.2.1) C2 hx
  have W0c : ContinuousOn W0 (ball 0 1) := continuousOn_of_holder one_pos G0
  have W1c : ContinuousOn W1 (ball 0 1) := continuousOn_of_holder one_pos G1
  have W2c : ContinuousOn W2 (ball 0 1) := continuousOn_of_holder hα₀ G2
  -- derivatives off the hyperplane
  have hRP : ∀ {x : E n}, x ∈ ball (0 : E n) 1 → inner ℝ x e < 0 → reflE e x ∈ P :=
    fun {x} hx hxe => by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right, norm_reflE he]
        rwa [mem_ball, dist_zero_right] at hx
      · change 0 < inner ℝ (reflE e x) e
        rw [inner_reflE he]; linarith
  have hneg_open : IsOpen {y : E n | inner ℝ y e < 0} :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have D0 : ∀ x ∈ ball (0 : E n) 1, inner ℝ x e ≠ 0 → HasFDerivAt W0 (W1 x) x := by
    intro x hx hxe
    rcases hxe.lt_or_gt with hneg | hpos
    · have hev : W0 =ᶠ[𝓝 x] fun y => -v (reflE e y) := by
        filter_upwards [hneg_open.mem_nhds hneg] with y hy
        exact reflExt_of_neg hy
      rw [hW1, reflExt_of_neg hneg]
      refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
      have := ((hvd _ (hRP hx hneg)).comp x (reflE e).hasFDerivAt).neg
      have heq : refl1 e (fderiv ℝ v (reflE e x)) =
          -((fderiv ℝ v (reflE e x)).comp (reflE e)) := by
        ext h; rw [refl1_apply]; rfl
      rw [heq]; exact this
    · have hev : W0 =ᶠ[𝓝 x] v := by
        filter_upwards [(isOpen_upperH e).mem_nhds hpos] with y hy
        exact reflExt_of_pos hy
      rw [hW1, reflExt_of_pos hpos]
      exact (hvd x ⟨hx, hpos⟩).congr_of_eventuallyEq hev
  have D1 : ∀ x ∈ ball (0 : E n) 1, inner ℝ x e ≠ 0 → HasFDerivAt W1 (W2 x) x := by
    intro x hx hxe
    rcases hxe.lt_or_gt with hneg | hpos
    · have hev : W1 =ᶠ[𝓝 x] fun y => refl1 e (fderiv ℝ v (reflE e y)) := by
        filter_upwards [hneg_open.mem_nhds hneg] with y hy
        exact reflExt_of_neg hy
      rw [hW2, reflExt_of_neg hneg]
      refine HasFDerivAt.congr_of_eventuallyEq ?_ hev
      have := (refl1 e).hasFDerivAt.comp x ((hDvd _ (hRP hx hneg)).comp x
        (reflE e).hasFDerivAt)
      have heq : refl2 e (fderiv ℝ (fderiv ℝ v) (reflE e x)) =
          (refl1 e).comp ((fderiv ℝ (fderiv ℝ v) (reflE e x)).comp (reflE e)) := by
        ext h k; rw [refl2_apply]; rfl
      rw [heq]; exact this
    · have hev : W1 =ᶠ[𝓝 x] fderiv ℝ v := by
        filter_upwards [(isOpen_upperH e).mem_nhds hpos] with y hy
        exact reflExt_of_pos hy
      rw [hW2, reflExt_of_pos hpos]
      exact (hDvd x ⟨hx, hpos⟩).congr_of_eventuallyEq hev
  have D0' : ∀ x ∈ ball (0 : E n) 1, HasFDerivAt W0 (W1 x) x := fun x hx =>
    hasFDerivAt_of_offHyperplane he W0c W1c D0 hx
  have D1' : ∀ x ∈ ball (0 : E n) 1, HasFDerivAt W1 (W2 x) x := fun x hx =>
    hasFDerivAt_of_offHyperplane he W1c W2c D1 hx
  have hD2 : ∀ x ∈ ball (0 : E n) 1, fderiv ℝ (fderiv ℝ W0) x = W2 x := by
    intro x hx
    have hev : fderiv ℝ W0 =ᶠ[𝓝 x] W1 := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact (D0' y hy).fderiv
    rw [hev.fderiv_eq]; exact (D1' x hx).fderiv
  refine ⟨⟨isOpen_ball, contDiffOn_two_of_hasFDerivAt isOpen_ball D0' D1' W2c,
    fun x hx y hy => ⟨?_, ?_, ?_, ?_⟩⟩, hD2, fun M hM x hx => ?_⟩
  · have := B0 x hx
    rw [Real.norm_eq_abs] at this
    linarith
  · rw [(D0' x hx).fderiv]; linarith [B1 x hx]
  · rw [hD2 x hx]; linarith [B2 x hx]
  · rw [hD2 x hx, hD2 y hy, dist_eq_norm]; exact G2 x hx y hy
  · have := norm_reflExt_le he one_pos H0 hσ0 neg_zero (M := M) hM C0 hx
    rwa [Real.norm_eq_abs] at this

end Main

end MongeAmpere

end
