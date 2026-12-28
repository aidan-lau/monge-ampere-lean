/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Passing uniform `C^{2,β}` bounds to a limit

Source ([S] = O. Savin, JAMS 26 (2013), arXiv 1101.5436, end of the proof of Thm 6.4: "We let
`m → ∞` and obtain (6.1)").

`exists_C2_limit`: let `U` be open, `D_m` convex, `u_m` twice differentiable on `D_m`
(`∇u_m`, `D²u_m = hessian u_m`), with `‖D²u_m‖ ≤ M` and `‖D²u_m(x) - D²u_m(y)‖ ≤ C|x - y|^β`
on `D_m ∩ U` for large `m`, every compact `K ⊆ U` eventually inside `D_m`, and `u_m → w`
uniformly on compact subsets of `U`. Then `∇u_m` and `D²u_m` converge pointwise on `U` to some
`G`, `H`, and `w` has gradient `G` and `G` has derivative `H` on `U`.

The argument is elementary (no Arzelà–Ascoli): Taylor's formula with the uniform bounds for
`u_m - u_{m'}` shows that `∇u_m(x)` and `D²u_m(x)` are Cauchy (`norm_le_of_taylor1`,
`opNorm_le_of_sphere`), and the two Taylor estimates pass to the limit (`hasFDerivAt_of_le`).
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainViscosity

open MongeAmpere InnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Points of a segment are no farther from its start than its end. -/
theorem norm_sub_le_of_mem_segment {x y z : E} (hz : z ∈ segment ℝ x y) :
    ‖z - x‖ ≤ ‖y - x‖ := by
  rw [segment_eq_image'] at hz
  obtain ⟨t, ht, rfl⟩ := hz
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- **First-order Taylor bound**: `|f(y) - f(x) - ⟪∇f(x), y - x⟫| ≤ M |y - x|²` if
`‖D²f‖ ≤ M` on a convex set containing `x, y`. -/
theorem taylor1 {S : Set E} (hS : Convex ℝ S) {f : E → ℝ} {g : E → E}
    {A : E → E →L[ℝ] E} {M : ℝ} (hf : ∀ z ∈ S, HasGradientAt f (g z) z)
    (hg : ∀ z ∈ S, HasFDerivAt g (A z) z) (hA : ∀ z ∈ S, ‖A z‖ ≤ M) {x y : E} (hx : x ∈ S)
    (hy : y ∈ S) : |f y - f x - ⟪g x, y - x⟫_ℝ| ≤ M * ‖y - x‖ ^ 2 := by
  have hseg : segment ℝ x y ⊆ S := hS.segment_subset hx hy
  have hgz : ∀ z ∈ S, ‖g z - g x‖ ≤ M * ‖z - x‖ := fun z hz =>
    hS.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun w hw => (hg w hw).hasFDerivWithinAt)
      hA hx hz
  have hl : ∀ z : E, HasFDerivAt (fun z : E => ⟪g x, z⟫_ℝ) (toDual ℝ E (g x)) z := fun z => by
    have h := (toDual ℝ E (g x)).hasFDerivAt (x := z)
    have he : (⇑(toDual ℝ E (g x)) : E → ℝ) = fun z => ⟪g x, z⟫_ℝ :=
      funext fun z => toDual_apply_apply
    rwa [he] at h
  have hφ : ∀ z ∈ segment ℝ x y, HasFDerivWithinAt (fun z => f z - ⟪g x, z⟫_ℝ)
      (toDual ℝ E (g z) - toDual ℝ E (g x)) (segment ℝ x y) z := fun z hz =>
    (((hf z (hseg hz)).hasFDerivAt).sub (hl z)).hasFDerivWithinAt
  have hbd : ∀ z ∈ segment ℝ x y, ‖toDual ℝ E (g z) - toDual ℝ E (g x)‖ ≤ M * ‖y - x‖ := by
    intro z hz
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact (hgz z (hseg hz)).trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz)
      ((norm_nonneg _).trans (hA x hx)))
  have key := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hφ hbd
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [Real.norm_eq_abs] at key
  have he : f y - ⟪g x, y⟫_ℝ - (f x - ⟪g x, x⟫_ℝ) = f y - f x - ⟪g x, y - x⟫_ℝ := by
    rw [inner_sub_right]; ring
  rw [he] at key
  calc _ ≤ M * ‖y - x‖ * ‖y - x‖ := key
    _ = M * ‖y - x‖ ^ 2 := by ring

/-- **Second-order Taylor bound for the gradient**: `|g(y) - g(x) - A(x)(y - x)| ≤
C |y - x|^β |y - x|` if `Dg = A` is `β`-Hölder with constant `C` on a convex set. -/
theorem taylor2 {S : Set E} (hS : Convex ℝ S) {g : E → E} {A : E → E →L[ℝ] E} {C β : ℝ}
    (hC : 0 ≤ C) (hβ : 0 ≤ β) (hg : ∀ z ∈ S, HasFDerivAt g (A z) z)
    (hA : ∀ z ∈ S, ∀ z' ∈ S, ‖A z - A z'‖ ≤ C * ‖z - z'‖ ^ β) {x y : E} (hx : x ∈ S)
    (hy : y ∈ S) : ‖g y - g x - A x (y - x)‖ ≤ C * ‖y - x‖ ^ β * ‖y - x‖ := by
  have hseg : segment ℝ x y ⊆ S := hS.segment_subset hx hy
  have hψ : ∀ z ∈ segment ℝ x y, HasFDerivWithinAt (fun z => g z - A x z) (A z - A x)
      (segment ℝ x y) z := fun z hz =>
    ((hg z (hseg hz)).sub (A x).hasFDerivAt).hasFDerivWithinAt
  have hbd : ∀ z ∈ segment ℝ x y, ‖A z - A x‖ ≤ C * ‖y - x‖ ^ β := fun z hz =>
    (hA z (hseg hz) x hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le_of_mem_segment hz) hβ) hC)
  have key := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hψ hbd
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have he : g y - A x y - (g x - A x x) = g y - g x - A x (y - x) := by
    rw [map_sub]; abel
  rwa [he] at key

/-- A vector is small if `f` is small on a ball and has a first-order Taylor bound with this
vector as gradient: `|g| ≤ 2ε/s + M s`. -/
theorem norm_le_of_taylor1 {B : Set E} {f : E → ℝ} {g x : E} {M ε s : ℝ} (hM : 0 ≤ M)
    (hs : 0 < s) (hball : closedBall x s ⊆ B)
    (hT : ∀ y ∈ B, |f y - f x - ⟪g, y - x⟫_ℝ| ≤ M * ‖y - x‖ ^ 2)
    (hf : ∀ y ∈ B, |f y| ≤ ε) : ‖g‖ ≤ 2 * ε / s + M * s := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hf x (hball (mem_closedBall_self hs.le)))
  rcases eq_or_ne g 0 with hg | hg
  · rw [hg, norm_zero]; positivity
  have hgn : 0 < ‖g‖ := norm_pos_iff.2 hg
  set y : E := x + (s / ‖g‖) • g with hy
  have hyx : y - x = (s / ‖g‖) • g := by rw [hy]; abel
  have hyn : ‖y - x‖ = s := by
    rw [hyx, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hgn.ne']
  have hyB : y ∈ B := hball (by rw [mem_closedBall, dist_eq_norm, hyn])
  have hin : ⟪g, y - x⟫_ℝ = s * ‖g‖ := by
    rw [hyx, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have h1 := hT y hyB
  rw [hin, hyn] at h1
  have h2 := hf y hyB
  have h3 := hf x (hball (mem_closedBall_self hs.le))
  have key : s * ‖g‖ ≤ 2 * ε + M * s ^ 2 := by
    have := abs_le.1 h1
    have := abs_le.1 h2
    have := abs_le.1 h3
    linarith
  have hr : (2 * ε / s + M * s) * s = 2 * ε + M * s ^ 2 := by
    rw [add_mul, div_mul_cancel₀ _ hs.ne']; ring
  refine le_of_mul_le_mul_right ?_ hs
  rw [hr]; linarith

/-- An operator bounded by `K` on the sphere of radius `t` has norm `≤ K / t`. -/
theorem opNorm_le_of_sphere {A : E →L[ℝ] E} {t K : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    (h : ∀ v : E, ‖v‖ = t → ‖A v‖ ≤ K) : ‖A‖ ≤ K / t := by
  refine A.opNorm_le_bound (div_nonneg hK ht.le) fun z => ?_
  rcases eq_or_ne z 0 with hz | hz
  · rw [hz, map_zero, norm_zero, mul_zero]
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 := h ((t / ‖z‖) • z) (by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hzn.ne'])
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
  have h2 : t * ‖A z‖ ≤ K * ‖z‖ := by
    have := mul_le_mul_of_nonneg_right h1 hzn.le
    have e : t / ‖z‖ * ‖A z‖ * ‖z‖ = t * ‖A z‖ := by
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hzn.ne']
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ ht]
  linarith

/-- **Differentiability from a Taylor bound** with a remainder `K |y - x|^γ |y - x|`, `γ > 0`. -/
theorem hasFDerivAt_of_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {L : E →L[ℝ] F} {x : E} {K γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ)
    (h : ∀ y, ‖y - x‖ < ρ → ‖f y - f x - L (y - x)‖ ≤ K * ‖y - x‖ ^ γ * ‖y - x‖) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hT : Tendsto (fun v : E => (|K| + 1) * ‖v‖ ^ γ) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun v : E => ‖v‖) (𝓝 0) (𝓝 0) := by
      exact tendsto_norm_zero
    have h2 : Tendsto (fun r : ℝ => r ^ γ) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 γ (Or.inr hγ.le)).tendsto
      rwa [Real.zero_rpow hγ.ne'] at this
    simpa using (h2.comp h1).const_mul (|K| + 1)
  filter_upwards [hT.eventually (gt_mem_nhds hc), ball_mem_nhds (0 : E) hρ] with v hv hvρ
  rw [mem_ball, dist_zero_right] at hvρ
  have hy := h (x + v) (by rwa [add_sub_cancel_left])
  rw [add_sub_cancel_left] at hy
  have hpow : 0 ≤ ‖v‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  calc ‖f (x + v) - f x - L v‖ ≤ K * ‖v‖ ^ γ * ‖v‖ := hy
    _ ≤ (|K| + 1) * ‖v‖ ^ γ * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hpow) (norm_nonneg _)
        linarith [le_abs_self K]
    _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hv.le (norm_nonneg _)

end MongeAmpere.HalfDomainViscosity

end
