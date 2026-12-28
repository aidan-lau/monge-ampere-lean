/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.TaylorLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# The `C^{2,β}` limit theorem

`exists_C2_limit`, stated in `Boundary/Pogorelov/TaylorLimit.lean`'s docstring: uniform bounds on
`D²u_m` and its `β`-Hölder seminorm, plus locally uniform convergence `u_m → w`, give pointwise
convergence of `∇u_m` and `D²u_m` on `U` to the gradient `G` of `w` and the derivative `H` of `G`.
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainViscosity

open MongeAmpere InnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Limits of uniformly `C^{2,β}` functions** (see the module docstring). -/
theorem exists_C2_limit {U : Set E} (hUo : IsOpen U) {D : ℕ → Set E} {u : ℕ → E → ℝ}
    {w : E → ℝ} {M C β : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) (hβ : 0 < β)
    (hsub : ∀ K, IsCompact K → K ⊆ U → ∀ᶠ m in atTop, K ⊆ D m)
    (hunif : ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn u w atTop K)
    (hdiff : ∀ m, ∀ x ∈ D m, HasGradientAt (u m) (gradient (u m) x) x ∧
      HasFDerivAt (gradient (u m)) (hessian (u m) x) x)
    (hH : ∀ᶠ m in atTop, ∀ x ∈ D m ∩ U, ‖hessian (u m) x‖ ≤ M)
    (hHol : ∀ᶠ m in atTop, ∀ x ∈ D m ∩ U, ∀ y ∈ D m ∩ U,
      ‖hessian (u m) x - hessian (u m) y‖ ≤ C * ‖x - y‖ ^ β) :
    ∃ (G : E → E) (H : E → E →L[ℝ] E), ∀ x ∈ U,
      HasGradientAt w (G x) x ∧ HasFDerivAt G (H x) x ∧
      Tendsto (fun m => gradient (u m) x) atTop (𝓝 (G x)) ∧
      Tendsto (fun m => hessian (u m) x) atTop (𝓝 (H x)) := by
  -- local data: a ball around each point of `U` on which the bounds hold for large `m`
  have hloc : ∀ x ∈ U, ∃ ρ : ℝ, 0 < ρ ∧ closedBall x ρ ⊆ U ∧ ∃ N : ℕ, ∀ m ≥ N,
      closedBall x ρ ⊆ D m ∧ (∀ z ∈ closedBall x ρ, ‖hessian (u m) z‖ ≤ M) ∧
      ∀ z ∈ closedBall x ρ, ∀ z' ∈ closedBall x ρ,
        ‖hessian (u m) z - hessian (u m) z'‖ ≤ C * ‖z - z'‖ ^ β := by
    intro x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo x hx
    have hcb : closedBall x (r / 2) ⊆ U :=
      (closedBall_subset_ball (half_lt_self hr)).trans hball
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hsub _ (isCompact_closedBall x (r / 2)) hcb).and
      (hH.and hHol))
    refine ⟨r / 2, half_pos hr, hcb, N, fun m hm => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN m hm
    exact ⟨h1, fun z hz => h2 z ⟨h1 hz, hcb hz⟩,
      fun z hz z' hz' => h3 z ⟨h1 hz, hcb hz⟩ z' ⟨h1 hz', hcb hz'⟩⟩
  -- Taylor estimates for differences on the ball
  have hdiffT : ∀ x ∈ U, ∀ ρ : ℝ, ∀ N : ℕ, (∀ m ≥ N,
      closedBall x ρ ⊆ D m ∧ (∀ z ∈ closedBall x ρ, ‖hessian (u m) z‖ ≤ M) ∧
      ∀ z ∈ closedBall x ρ, ∀ z' ∈ closedBall x ρ,
        ‖hessian (u m) z - hessian (u m) z'‖ ≤ C * ‖z - z'‖ ^ β) →
      ∀ m ≥ N, ∀ m' ≥ N, (∀ z ∈ closedBall x ρ, ∀ y ∈ closedBall x ρ,
        |(u m y - u m' y) - (u m z - u m' z) -
          ⟪gradient (u m) z - gradient (u m') z, y - z⟫_ℝ| ≤ 2 * M * ‖y - z‖ ^ 2) ∧
      (∀ z ∈ closedBall x ρ, ∀ y ∈ closedBall x ρ,
        ‖(gradient (u m) y - gradient (u m') y) - (gradient (u m) z - gradient (u m') z) -
          (hessian (u m) z - hessian (u m') z) (y - z)‖ ≤
          2 * C * ‖y - z‖ ^ β * ‖y - z‖) := by
    intro x _ ρ N hN m hm m' hm'
    obtain ⟨hD, hB, hHo⟩ := hN m hm
    obtain ⟨hD', hB', hHo'⟩ := hN m' hm'
    have hg : ∀ z ∈ closedBall x ρ, HasFDerivAt (fun z => gradient (u m) z - gradient (u m') z)
        (hessian (u m) z - hessian (u m') z) z := fun z hz =>
      (hdiff m z (hD hz)).2.sub (hdiff m' z (hD' hz)).2
    refine ⟨fun z hz y hy => ?_, fun z hz y hy => ?_⟩
    · refine taylor1 (convex_closedBall x ρ) (f := fun z => u m z - u m' z)
        (fun z hz => ?_) hg (fun z hz => ?_) hz hy
      · rw [hasGradientAt_iff_hasFDerivAt, map_sub]
        exact (hdiff m z (hD hz)).1.hasFDerivAt.sub (hdiff m' z (hD' hz)).1.hasFDerivAt
      · calc ‖hessian (u m) z - hessian (u m') z‖
            ≤ ‖hessian (u m) z‖ + ‖hessian (u m') z‖ := norm_sub_le _ _
          _ ≤ 2 * M := by linarith [hB z hz, hB' z hz]
    · refine taylor2 (convex_closedBall x ρ) (by positivity) hβ.le hg (fun a ha b hb => ?_) hz hy
      have e : hessian (u m) a - hessian (u m') a - (hessian (u m) b - hessian (u m') b) =
          (hessian (u m) a - hessian (u m) b) - (hessian (u m') a - hessian (u m') b) := by abel
      rw [e]
      calc _ ≤ ‖hessian (u m) a - hessian (u m) b‖ + ‖hessian (u m') a - hessian (u m') b‖ :=
            norm_sub_le _ _
        _ ≤ 2 * C * ‖a - b‖ ^ β := by linarith [hHo a ha b hb, hHo' a ha b hb]
  -- uniform smallness of `u_m - u_{m'}` on compact sets
  have hsmall : ∀ x ∈ U, ∀ ρ : ℝ, closedBall x ρ ⊆ U → ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ m' ≥ N,
      ∀ y ∈ closedBall x ρ, |u m y - u m' y| ≤ ε := by
    intro x _ ρ hρU ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1
      (hunif _ (isCompact_closedBall x ρ) hρU) (ε / 2) (half_pos hε))
    refine ⟨N, fun m hm m' hm' y hy => ?_⟩
    have h1 := hN m hm y hy
    have h2 := hN m' hm' y hy
    rw [Real.dist_eq] at h1 h2
    have := abs_sub_lt_iff.1 h1; have := abs_sub_lt_iff.1 h2
    rw [abs_le]; constructor <;> linarith
  -- gradients: uniform Cauchy bound on the half ball
  have hgrad : ∀ x ∈ U, ∃ ρ : ℝ, 0 < ρ ∧ ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ m' ≥ N,
      ∀ z ∈ closedBall x (ρ / 2), ‖gradient (u m) z - gradient (u m') z‖ ≤ ε := by
    intro x hx
    obtain ⟨ρ, hρ, hρU, N₀, hN₀⟩ := hloc x hx
    refine ⟨ρ, hρ, fun ε hε => ?_⟩
    set s : ℝ := min (ρ / 2) (ε / (4 * M + 1)) with hs
    have hs0 : 0 < s := lt_min (half_pos hρ) (by positivity)
    have hsM : s * (4 * M + 1) ≤ ε := by
      have := min_le_right (ρ / 2) (ε / (4 * M + 1))
      rwa [← hs, le_div_iff₀ (by positivity)] at this
    obtain ⟨N₁, hN₁⟩ := hsmall x hx ρ hρU (ε * s / 4) (by positivity)
    refine ⟨max N₀ N₁, fun m hm m' hm' z hz => ?_⟩
    have hT := hdiffT x hx ρ N₀ hN₀ m (le_of_max_le_left hm) m' (le_of_max_le_left hm')
    have hzb : closedBall z s ⊆ closedBall x ρ := by
      refine closedBall_subset_closedBall' ?_
      rw [mem_closedBall] at hz
      have := min_le_left (ρ / 2) (ε / (4 * M + 1))
      linarith
    have hz' : z ∈ closedBall x ρ := hzb (mem_closedBall_self hs0.le)
    have key := norm_le_of_taylor1 (B := closedBall x ρ) (f := fun y => u m y - u m' y)
      (by positivity : (0 : ℝ) ≤ 2 * M) hs0 hzb (fun y hy => hT.1 z hz' y hy)
      (fun y hy => hN₁ m (le_of_max_le_right hm) m' (le_of_max_le_right hm') y hy)
    have e : 2 * (ε * s / 4) / s = ε / 2 := by field_simp; ring
    rw [e] at key
    nlinarith
  have hcauchyG : ∀ x ∈ U, CauchySeq fun m => gradient (u m) x := by
    intro x hx
    obtain ⟨ρ, hρ, hg⟩ := hgrad x hx
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hg (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm m' hm' => ?_⟩
    rw [dist_eq_norm]
    exact (hN m hm m' hm' x (mem_closedBall_self (by positivity))).trans_lt (half_lt_self hε)
  -- Hessians: Cauchy
  have hcauchyH : ∀ x ∈ U, CauchySeq fun m => hessian (u m) x := by
    intro x hx
    obtain ⟨ρ, hρ, hρU, N₀, hN₀⟩ := hloc x hx
    obtain ⟨ρ', hρ', hg⟩ := hgrad x hx
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    set X : ℝ := ε / (4 * (2 * C) + 1) with hX
    have hX0 : 0 < X := by positivity
    set t : ℝ := min (min (ρ / 2) (ρ' / 2)) (X ^ β⁻¹) with ht
    have ht0 : 0 < t := lt_min (lt_min (half_pos hρ) (half_pos hρ')) (Real.rpow_pos_of_pos hX0 _)
    have htβ : t ^ β ≤ X := by
      calc t ^ β ≤ (X ^ β⁻¹) ^ β :=
            Real.rpow_le_rpow ht0.le (min_le_right _ _) hβ.le
        _ = X := Real.rpow_inv_rpow hX0.le hβ.ne'
    have htρ : t ≤ ρ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have htρ' : t ≤ ρ' / 2 := (min_le_left _ _).trans (min_le_right _ _)
    obtain ⟨N₁, hN₁⟩ := hg (ε * t / 8) (by positivity)
    refine ⟨max N₀ N₁, fun m hm m' hm' => ?_⟩
    have hT := hdiffT x hx ρ N₀ hN₀ m (le_of_max_le_left hm) m' (le_of_max_le_left hm')
    have hx0 : x ∈ closedBall x ρ := mem_closedBall_self hρ.le
    have hbound : ∀ v : E, ‖v‖ = t →
        ‖(hessian (u m) x - hessian (u m') x) v‖ ≤ 2 * (ε * t / 8) + 2 * C * t ^ β * t := by
      intro v hv
      have hyv : x + v ∈ closedBall x ρ := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hv]; linarith
      have h2 := hT.2 x hx0 (x + v) hyv
      rw [add_sub_cancel_left, hv] at h2
      have g1 := hN₁ m (le_of_max_le_right hm) m' (le_of_max_le_right hm') (x + v) (by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hv]; linarith)
      have g2 := hN₁ m (le_of_max_le_right hm) m' (le_of_max_le_right hm') x
        (mem_closedBall_self (by positivity))
      set a := gradient (u m) (x + v) - gradient (u m') (x + v)
      set b := gradient (u m) x - gradient (u m') x
      set c := (hessian (u m) x - hessian (u m') x) v
      have : ‖c‖ ≤ ‖a - b - c‖ + ‖a‖ + ‖b‖ := by
        have e : c = -(a - b - c) + a - b := by abel
        calc ‖c‖ = ‖-(a - b - c) + a - b‖ := by rw [← e]
          _ ≤ ‖-(a - b - c) + a‖ + ‖b‖ := norm_sub_le _ _
          _ ≤ ‖-(a - b - c)‖ + ‖a‖ + ‖b‖ := by linarith [norm_add_le (-(a - b - c)) a]
          _ = ‖a - b - c‖ + ‖a‖ + ‖b‖ := by rw [norm_neg]
      linarith
    have hop := opNorm_le_of_sphere ht0 (by positivity) hbound
    rw [dist_eq_norm]
    refine hop.trans_lt ?_
    have e : (2 * (ε * t / 8) + 2 * C * t ^ β * t) / t = ε / 4 + 2 * C * t ^ β := by
      field_simp; ring
    rw [e]
    have h1 : 2 * C * t ^ β ≤ 2 * C * X := mul_le_mul_of_nonneg_left htβ (by positivity)
    have h2 : 2 * C * X * (4 * (2 * C) + 1) = 2 * C * ε := by rw [hX]; field_simp
    have h3 : 2 * C * X ≤ ε / 4 := by nlinarith
    linarith
  -- the limits
  set G : E → E := fun x => limUnder atTop fun m => gradient (u m) x with hG
  set H : E → E →L[ℝ] E := fun x => limUnder atTop fun m => hessian (u m) x with hHdef
  have hGt : ∀ x ∈ U, Tendsto (fun m => gradient (u m) x) atTop (𝓝 (G x)) := fun x hx =>
    (hcauchyG x hx).tendsto_limUnder
  have hHt : ∀ x ∈ U, Tendsto (fun m => hessian (u m) x) atTop (𝓝 (H x)) := fun x hx =>
    (hcauchyH x hx).tendsto_limUnder
  refine ⟨G, H, fun x hx => ⟨?_, ?_, hGt x hx, hHt x hx⟩⟩
  · obtain ⟨ρ, hρ, hρU, N₀, hN₀⟩ := hloc x hx
    have hx0 : x ∈ closedBall x ρ := mem_closedBall_self hρ.le
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hasFDerivAt_of_le (K := M) (γ := 1) one_pos hρ fun y hy => ?_
    have hyB : y ∈ closedBall x ρ := by rw [mem_closedBall, dist_eq_norm]; exact hy.le
    have hlim : Tendsto (fun m => |u m y - u m x - ⟪gradient (u m) x, y - x⟫_ℝ|) atTop
        (𝓝 |w y - w x - ⟪G x, y - x⟫_ℝ|) :=
      ((((hunif _ (isCompact_closedBall x ρ) hρU).tendsto_at hyB).sub
        ((hunif _ (isCompact_closedBall x ρ) hρU).tendsto_at hx0)).sub
        ((hGt x hx).inner tendsto_const_nhds)).abs
    have hb : |w y - w x - ⟪G x, y - x⟫_ℝ| ≤ M * ‖y - x‖ ^ 2 := by
      refine le_of_tendsto hlim (eventually_atTop.2 ⟨N₀, fun m hm => ?_⟩)
      obtain ⟨hD, hB, -⟩ := hN₀ m hm
      exact taylor1 (convex_closedBall x ρ) (fun z hz => (hdiff m z (hD hz)).1)
        (fun z hz => (hdiff m z (hD hz)).2) hB hx0 hyB
    rw [Real.norm_eq_abs, toDual_apply_apply, Real.rpow_one]
    calc _ ≤ M * ‖y - x‖ ^ 2 := hb
      _ = M * ‖y - x‖ * ‖y - x‖ := by ring
  · obtain ⟨ρ, hρ, hρU, N₀, hN₀⟩ := hloc x hx
    have hx0 : x ∈ closedBall x ρ := mem_closedBall_self hρ.le
    refine hasFDerivAt_of_le (K := C) hβ hρ fun y hy => ?_
    have hyB : y ∈ closedBall x ρ := by rw [mem_closedBall, dist_eq_norm]; exact hy.le
    have happ : Tendsto (fun m => hessian (u m) x (y - x)) atTop (𝓝 (H x (y - x))) :=
      ((ContinuousLinearMap.apply ℝ E (y - x)).continuous.tendsto (H x)).comp (hHt x hx)
    have hlim : Tendsto (fun m => ‖gradient (u m) y - gradient (u m) x -
        hessian (u m) x (y - x)‖) atTop (𝓝 ‖G y - G x - H x (y - x)‖) :=
      (((hGt y (hρU hyB)).sub (hGt x hx)).sub happ).norm
    refine le_of_tendsto hlim (eventually_atTop.2 ⟨N₀, fun m hm => ?_⟩)
    obtain ⟨hD, -, hHo⟩ := hN₀ m hm
    exact taylor2 (convex_closedBall x ρ) hC hβ.le (fun z hz => (hdiff m z (hD hz)).2) hHo
      hx0 hyB

end MongeAmpere.HalfDomainViscosity

end
