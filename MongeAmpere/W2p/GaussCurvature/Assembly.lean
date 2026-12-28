/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.StrictConvexity.HasGaussCurvatureBetween
public import MongeAmpere.Statements.StrictConvexity.StrictConvexAt
public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import MongeAmpere.Statements.InteriorW2p.HasWeakDerivOn
public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import MongeAmpere.Statements.InteriorW2p.IsViscosityGaussCurvature
import MongeAmpere.Convex.SupportingPlane
import MongeAmpere.W2p.GaussCurvature.LocalGraph
import MongeAmpere.W2p.GaussCurvature.HolderRightHandSide
import MongeAmpere.W2p.Sobolev.ClassicalDerivative
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Theorem 4, conditional on Theorem L, the 1990 Corollary 3(a) and Morrey's embedding

The proof of Theorem 4 (`w2p:thm:4`), Steps 1–4 (`w2p:thm4:step1`–`w2p:thm4:step4`). Three results
it uses, all proved in this library, enter as explicit hypotheses; each hypothesis is the public
statement verbatim, quantified over every dimension:

* `hL`: Theorem L (`w2p:thm:L`,
`MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt`), used in
  dimension `n - 1` in Steps 3 and 4 (once for (a) and twice for (b));
* `hcor3a`: the 1990 Corollary 3(a) (`cor:3`,
  `MongeAmpere.supportingHyperplane_inter_eq_singleton_of_hasGaussCurvatureBetween`), used in
  dimension `n` in Step 1;
* `hF11`: Morrey's embedding (F11) (`w2p:F:morrey`,
  `MongeAmpere.exists_holder_weak_gradient_of_w2p_loc`), used in dimension `n - 1` with
  `p = 2(n - 1)` in Step 4.

The names of the hypotheses of the input statements are dropped (arrow form); this does not
change their types.

Everything else is proved here and in the `Asm*` helper modules: the remark after
Definition 4.3 (`w2p:def:gauss`, Definition 4.3 implies `def:gauss`), the needed part of the 1990
Lemma J (`lem:J`), (F1) (`F:conv`, a convex function with unique supporting planes is `C¹`),
Step 2 (`v_e` is a viscosity solution of `det D²v_e = F_e` with `F_e` continuous and positive),
the identification of the weak gradient of (F11) with the classical gradient, and Step 4's
bootstrap of Hölder exponents (`α/2`, then `α`).

## Main results

* `regularity_of_isViscosityGaussCurvature_of_inputs`: Theorem 4 from the three inputs.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace


/-- Theorem 4 (`w2p:thm:4`), conditional on Theorem L (`w2p:thm:L`), the 1990 Corollary 3(a)
(`cor:3`) and Morrey's embedding (F11) (`w2p:F:morrey`). The hypotheses before `hL` and the
conclusion are those of the public
`MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_isViscosityGaussCurvature`; `hL`, `hcor3a`
and `hF11` are the public statements of
`MongeAmpere.exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt`,
`MongeAmpere.supportingHyperplane_inter_eq_singleton_of_hasGaussCurvatureBetween` and
`MongeAmpere.exists_holder_weak_gradient_of_w2p_loc`, verbatim. -/
theorem regularity_of_isViscosityGaussCurvature_of_inputs {n : ℕ} (hn : 2 ≤ n)
    {Γ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {lam₁ lam₂ : ℝ}
    (hΓ_compact : IsCompact Γ) (hΓ_conv : Convex ℝ Γ) (hΓ_in : Metric.closedBall 0 1 ⊆ Γ)
    (hΓ_out : Γ ⊆ Metric.closedBall 0 n) (hlam₁ : 0 < lam₁)
    (hf_bd : ∀ X ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → lam₁ ≤ f X ν ∧ f X ν ≤ lam₂)
    (hf_cont : ContinuousOn (Function.uncurry f) (univ ×ˢ Metric.sphere 0 1))
    (hΓ : IsViscosityGaussCurvature Γ f)
    (hL : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
      {f u : EuclideanSpace ℝ (Fin n) → ℝ}, IsOpen U → U.Nonempty →
      Convex ℝ U → ContinuousOn f U → (∀ x ∈ U, 0 < f x) →
      ConvexOn ℝ U u → (∀ x₀ ∈ U, StrictConvexAt U u x₀) →
      DetHessianGEFun U u f → DetHessianLEFun U u f →
      (∀ q : ℝ, 1 ≤ q → ∀ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V →
        IsCompact (closure V) → closure V ⊆ U → ∃ C : ℝ, HasW2qBound V u q C) ∧
      (∀ α : ℝ, 0 < α → α < 1 →
        (∀ K ⊆ U, IsCompact K → ∃ F : ℝ, ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ F * dist x y ^ α) →
        ∀ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V → IsCompact (closure V) →
          closure V ⊆ U → ∃ C : ℝ, HasC2AlphaBound V u α C))
    (hcor3a : ∀ {n : ℕ}, 2 ≤ n → ∀ {Γ : Set (EuclideanSpace ℝ (Fin n))} {lam₁ lam₂ : ℝ},
      IsCompact Γ → Convex ℝ Γ → Metric.closedBall 0 1 ⊆ Γ →
      Γ ⊆ Metric.closedBall 0 n → 0 < lam₁ → lam₁ ≤ lam₂ →
      HasGaussCurvatureBetween Γ lam₁ lam₂ →
      (∀ p ∈ Γ, ∀ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 → (∀ x ∈ Γ, ⟪ν, x - p⟫_ℝ ≤ 0) →
        {x ∈ Γ | ⟪ν, x - p⟫_ℝ = 0} = {p}) ∧
      (∀ p ∈ frontier Γ, ∃! ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧
        ∀ x ∈ Γ, ⟪ν, x - p⟫_ℝ ≤ 0))
    (hF11 : ∀ {m : ℕ} [NeZero m] {U : Set (EuclideanSpace ℝ (Fin m))}, IsOpen U →
      ∀ {v : EuclideanSpace ℝ (Fin m) → ℝ} {p : ℝ}, (m : ℝ) < p →
      (∀ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V → IsCompact (closure V) →
        closure V ⊆ U → ∃ C : ℝ, HasW2qBound V v p C) →
      ∃ G : Fin m → EuclideanSpace ℝ (Fin m) → ℝ, (∀ i, HasWeakDerivOn U v ![i] (G i)) ∧
        ∀ K ⊆ U, IsCompact K → ∃ C : ℝ, ∀ i, ∀ x ∈ K, ∀ y ∈ K,
          |G i x - G i y| ≤ C * dist x y ^ (1 - (m : ℝ) / p)) :
    ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
      ∀ J : EuclideanSpace ℝ (Fin (n - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
        (∀ y, ⟪J y, e⟫_ℝ = 0) →
          (∀ q : ℝ, 1 ≤ q → ∀ V : Set (EuclideanSpace ℝ (Fin (n - 1))), IsOpen V →
            IsCompact (closure V) → closure V ⊆ Metric.ball 0 (1 / 2) →
              ∃ C : ℝ, HasW2qBound V (fun y => sSup {t : ℝ | J y + t • e ∈ Γ}) q C) ∧
          (∀ α : ℝ, 0 < α → α < 1 →
            (∀ R : ℝ, ∃ F : ℝ, ∀ X Y ν μ : EuclideanSpace ℝ (Fin n), ‖X‖ ≤ R → ‖Y‖ ≤ R →
              ‖ν‖ = 1 → ‖μ‖ = 1 → |f X ν - f Y μ| ≤ F * dist (X, ν) (Y, μ) ^ α) →
            ∀ V : Set (EuclideanSpace ℝ (Fin (n - 1))), IsOpen V →
              IsCompact (closure V) → closure V ⊆ Metric.ball 0 (1 / 2) →
                ∃ C : ℝ, HasC2AlphaBound V (fun y => sSup {t : ℝ | J y + t • e ∈ Γ}) α C) := by
  intro e he J hJe
  have hn1 : 1 ≤ n := by omega
  have : NeZero (n - 1) := ⟨by omega⟩
  have hm1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  set U : Set (EuclideanSpace ℝ (Fin (n - 1))) := ball 0 (1 / 2) with hUdef
  set v : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun y => -sSup {t : ℝ | J y + t • e ∈ Γ}
    with hvdef
  have hψv : (fun y => sSup {t : ℝ | J y + t • e ∈ Γ}) = -v := by
    funext y; simp [hvdef]
  have hΓc : IsClosed Γ := hΓ_compact.isClosed
  have hU : IsOpen U := isOpen_ball
  have hU1 : U ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hlam : lam₁ ≤ lam₂ := (hf_bd e e he).1.trans (hf_bd e e he).2
  -- Step 1 (`w2p:thm4:step1`): `cor:3`(a), `lem:J`(c) and (F1).
  obtain ⟨hc1, hc2⟩ := hcor3a hn hΓ_compact hΓ_conv hΓ_in hΓ_out hlam₁ hlam
    (hasGaussCurvatureBetween_of_isViscosityGaussCurvature hf_bd hΓ)
  have hvconv : ConvexOn ℝ U v :=
    (convexOn_neg_sSup hΓ_out he hJe hΓ_in hΓc hΓ_conv).subset hU1 (convex_ball 0 _)
  have hstrict : ∀ x₀ ∈ U, StrictConvexAt U v x₀ :=
    strictConvexAt_neg_sSup hn1 hΓc hΓ_conv hΓ_in hΓ_out he hJe hU hU1 hc1
  obtain ⟨hvdiff, hvC1⟩ := differentiableOn_and_contDiffOn_one_of_unique_isSupportingAt hU
    hvconv (eq_of_isSupportingAt_neg_sSup hn1 hΓc hΓ_conv hΓ_in hΓ_out he hJe hU hU1 hc2)
  have hvlip := lipschitzOnWith_neg_sSup hΓ_out he hJe hΓ_in hΓc hΓ_conv
  have hvcont : ContinuousOn v U := hvlip.continuousOn
  set P : EuclideanSpace ℝ (Fin (n - 1)) → EuclideanSpace ℝ (Fin (n - 1)) := gradient v
    with hPdef
  have hPc : ContinuousOn P U :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hvC1.continuousOn_fderiv_of_isOpen hU le_rfl)
  -- Step 2 (`w2p:thm4:step2`): the equation for `v_e`.
  set c : ℝ := ((n : ℝ) + 1) / 2 with hc
  set F : EuclideanSpace ℝ (Fin (n - 1)) → ℝ := fun y =>
    f (J y + sSup {t : ℝ | J y + t • e ∈ Γ} • e)
      ((Real.sqrt (1 + ‖P y‖ ^ 2))⁻¹ • (J (P y) + e)) * (1 + ‖P y‖ ^ 2) ^ c with hFdef
  have hgrad : ∀ x₀ ∈ U, ∀ φ : EuclideanSpace ℝ (Fin (n - 1)) → ℝ, ContDiffAt ℝ 2 φ x₀ →
      (IsLocalMax (v - φ) x₀ ∨ IsLocalMin (v - φ) x₀) → gradient φ x₀ = P x₀ := by
    intro x₀ hx₀ φ hφ hext
    have hd : HasFDerivAt (v - φ) (fderiv ℝ v x₀ - fderiv ℝ φ x₀) x₀ :=
      ((hvdiff x₀ hx₀).differentiableAt (hU.mem_nhds hx₀)).hasFDerivAt.sub
        (hφ.differentiableAt two_ne_zero).hasFDerivAt
    have h0 : fderiv ℝ v x₀ - fderiv ℝ φ x₀ = 0 := by
      rcases hext with h | h
      · exact IsLocalMax.hasFDerivAt_eq_zero h hd
      · exact IsLocalMin.hasFDerivAt_eq_zero h hd
    rw [hPdef, gradient, gradient, (sub_eq_zero.1 h0)]
  have hge : DetHessianGEFun U v F := by
    intro x₀ hx₀ φ hφ hmax
    have hloc := hmax.isLocalMax (hU.mem_nhds hx₀)
    have h := (hΓ e he J hJe x₀ (hU1 hx₀) φ hφ).1 (hloc.isLocalMaxOn _)
    rw [hgrad x₀ hx₀ φ hφ (Or.inl hloc)] at h
    exact h
  have hle : DetHessianLEFun U v F := by
    intro x₀ hx₀ φ hφ hconv hmin
    have hloc := hmin.isLocalMin (hU.mem_nhds hx₀)
    have h := (hΓ e he J hJe x₀ (hU1 hx₀) φ hφ).2 hconv (hloc.isLocalMinOn _)
    rw [hgrad x₀ hx₀ φ hφ (Or.inr hloc)] at h
    exact h
  have hψc : ContinuousOn (fun y => sSup {t : ℝ | J y + t • e ∈ Γ}) U := by
    rw [hψv]; exact hvcont.neg
  have hq0 : ∀ y, 1 + ‖P y‖ ^ 2 ≠ 0 := fun y => by positivity
  have hqc : ContinuousOn (fun y => 1 + ‖P y‖ ^ 2) U := continuousOn_const.add (hPc.norm.pow 2)
  have hνc : ContinuousOn (fun y => (Real.sqrt (1 + ‖P y‖ ^ 2))⁻¹ • (J (P y) + e)) U :=
    (hqc.sqrt.inv₀ fun y _ => (Real.sqrt_pos.2 (by positivity)).ne').smul
      ((J.continuous.comp_continuousOn hPc).add continuousOn_const)
  have hFc : ContinuousOn F U := by
    refine ContinuousOn.mul ?_ (hqc.rpow_const fun y _ => Or.inl (hq0 y))
    refine hf_cont.comp ((J.continuous.continuousOn.add (hψc.smul continuousOn_const)).prodMk hνc)
      fun y _ => ⟨mem_univ _, ?_⟩
    exact mem_sphere_zero_iff_norm.2 (norm_inv_sqrt_smul_map_add he hJe _)
  have hFpos : ∀ y ∈ U, 0 < F y := fun y _ =>
    mul_pos (hlam₁.trans_le (hf_bd _ _ (norm_inv_sqrt_smul_map_add he hJe _)).1)
      (Real.rpow_pos_of_pos (by positivity) _)
  -- Theorem L in dimension `n - 1`.
  have hLv := hL hU ⟨0, mem_ball_self (by norm_num)⟩ (convex_ball 0 _) hFc hFpos hvconv hstrict
    hge hle
  refine ⟨fun q hq V hV hVc hVsub => ?_, fun α hα hα1 hfH V hV hVc hVsub => ?_⟩
  · -- Step 3 (`w2p:thm4:step3`): Theorem L(a).
    obtain ⟨C, hC⟩ := hLv.1 q hq V hV hVc hVsub
    exact ⟨C, hψv ▸ hasW2qBound_neg hC⟩
  -- Step 4 (`w2p:thm4:step4`).
  -- Hölder continuity of `F_e` from Hölder continuity of `∇v_e`.
  have hFhol : ∀ β : ℝ, 0 < β → β ≤ 1 →
      (∀ r : ℝ, r < 1 / 2 → ∃ H : ℝ, 0 ≤ H ∧
        ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) r,
        ∀ y ∈ closedBall 0 r, ‖P x - P y‖ ≤ H * dist x y ^ β) →
      ∀ K ⊆ U, IsCompact K → ∃ C : ℝ, ∀ x ∈ K, ∀ y ∈ K,
        |F x - F y| ≤ C * dist x y ^ (α * β) := by
    intro β hβ hβ1 hPhol K hKU hK
    obtain ⟨r, hr, hKr⟩ := exists_lt_subset_ball hK.isClosed hKU
    obtain ⟨H, hH, hPH⟩ := hPhol r hr
    have hrU : closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) r ⊆ U := closedBall_subset_ball hr
    obtain ⟨B, hB⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) r).exists_bound_of_continuousOn
        (hPc.mono hrU)
    obtain ⟨A, hA⟩ := hfH (n + 1)
    have hdist : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) r,
        ∀ y ∈ closedBall 0 r, dist x y ≤ 1 := fun x hx y hy => by
      have h1 := mem_closedBall_zero_iff.1 hx
      have h2 := mem_closedBall_zero_iff.1 hy
      rw [dist_eq_norm]
      linarith [norm_sub_le x y, norm_neg y]
    have hXR : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) r,
        ‖J x + sSup {t : ℝ | J x + t • e ∈ Γ} • e‖ ≤ n + 1 := fun x hx => by
      have hx1 : x ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) 1 := hU1 (hrU hx)
      have h0 := sSup_setOf_nonneg hΓ_out he hJe hΓ_in hx1
      have h1 := sSup_setOf_le hΓ_out he hJe hΓ_in hx1
      calc ‖J x + sSup {t : ℝ | J x + t • e ∈ Γ} • e‖
          ≤ ‖J x‖ + ‖sSup {t : ℝ | J x + t • e ∈ Γ} • e‖ := norm_add_le _ _
        _ ≤ 1 + n := by
          rw [LinearIsometry.norm_map, norm_smul, he, mul_one, Real.norm_of_nonneg h0]
          linarith [(mem_ball_zero_iff.1 hx1).le]
        _ = n + 1 := add_comm _ _
    set Lv : NNReal := ((n : ℝ) / (1 / 2)).toNNReal
    have hXL : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) r,
        ∀ y ∈ closedBall 0 r, dist (J x + sSup {t : ℝ | J x + t • e ∈ Γ} • e)
          (J y + sSup {t : ℝ | J y + t • e ∈ Γ} • e) ≤ (1 + Lv) * dist x y := fun x hx y hy => by
      have hlv := hvlip.dist_le_mul x (hrU hx) y (hrU hy)
      simp only [Real.dist_eq] at hlv
      rw [dist_eq_norm]
      have heq : J x + sSup {t : ℝ | J x + t • e ∈ Γ} • e -
          (J y + sSup {t : ℝ | J y + t • e ∈ Γ} • e) =
          J (x - y) + (sSup {t : ℝ | J x + t • e ∈ Γ} - sSup {t : ℝ | J y + t • e ∈ Γ}) • e := by
        rw [map_sub]; module
      rw [heq]
      calc _ ≤ ‖J (x - y)‖ + ‖(sSup {t : ℝ | J x + t • e ∈ Γ} -
            sSup {t : ℝ | J y + t • e ∈ Γ}) • e‖ := norm_add_le _ _
        _ = dist x y + |sSup {t : ℝ | J x + t • e ∈ Γ} - sSup {t : ℝ | J y + t • e ∈ Γ}| := by
          rw [LinearIsometry.norm_map, norm_smul, he, mul_one, Real.norm_eq_abs, dist_eq_norm]
        _ ≤ dist x y + Lv * dist x y := by
          have : |sSup {t : ℝ | J x + t • e ∈ Γ} - sSup {t : ℝ | J y + t • e ∈ Γ}| =
              |-sSup {t : ℝ | J x + t • e ∈ Γ} - -sSup {t : ℝ | J y + t • e ∈ Γ}| := by
            rw [← abs_neg]; ring_nf
          rw [this]
          linarith
        _ = (1 + Lv) * dist x y := by ring
    obtain ⟨C, hC⟩ := exists_holder_mul_rpow (J := J) (e := e) (f := f) (c := c) hdist
      (by positivity) hXR hXL hH hβ hβ1 hB hPH hα hα1.le hA
      (fun X ν hν => by
        have h := hf_bd X ν hν
        rw [abs_of_pos (hlam₁.trans_le h.1)]
        exact h.2)
      (norm_inv_sqrt_smul_map_add he hJe) (by positivity)
    exact ⟨C, fun x hx y hy => hC x (ball_subset_closedBall (hKr hx)) y
      (ball_subset_closedBall (hKr hy))⟩
  -- Morrey (F11) with `p = 2(n - 1)`: `∇v_e` is `1/2`-Hölder.
  set p : ℝ := 2 * ((n - 1 : ℕ) : ℝ) with hp
  have hmp : ((n - 1 : ℕ) : ℝ) < p := by rw [hp]; linarith
  have hγ : 1 - ((n - 1 : ℕ) : ℝ) / p = 1 / 2 := by
    rw [hp]; field_simp; ring
  obtain ⟨G, hGw, hGh⟩ := hF11 hU hmp (hLv.1 p (by rw [hp]; linarith))
  rw [hγ] at hGh
  have hGeq : ∀ i, EqOn (G i) (fun x => fderiv ℝ v x (EuclideanSpace.single i 1)) U := fun i =>
    eqOn_fderiv_of_hasWeakDerivOn hU hvC1 (hGw i)
      (continuousOn_of_forall_isCompact_holder hU (by norm_num) fun K hK hKc =>
        let ⟨C, hC⟩ := hGh K hK hKc; ⟨C, hC i⟩)
  have hPhol1 : ∀ r : ℝ, r < 1 / 2 → ∃ H : ℝ, 0 ≤ H ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) r,
        ∀ y ∈ closedBall 0 r, ‖P x - P y‖ ≤ H * dist x y ^ (1 / 2 : ℝ) := by
    intro r hr
    have hrU : closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) r ⊆ U := closedBall_subset_ball hr
    obtain ⟨C, hC⟩ := hGh _ hrU (isCompact_closedBall 0 r)
    refine ⟨Real.sqrt ((n - 1 : ℕ) : ℝ) * max C 0, by positivity, fun x hx y hy => ?_⟩
    rw [mul_assoc]
    refine norm_gradient_sub_le_of_fderiv (by positivity) fun i => ?_
    have e1 : G i x = fderiv ℝ v x (EuclideanSpace.single i 1) := hGeq i (hrU hx)
    have e2 : G i y = fderiv ℝ v y (EuclideanSpace.single i 1) := hGeq i (hrU hy)
    rw [← e1, ← e2]
    exact (hC i x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  -- First application of Theorem L(b), with exponent `α/2`.
  have hround1 := hLv.2 (α * (1 / 2)) (by positivity) (by linarith)
    (hFhol (1 / 2) (by norm_num) (by norm_num) hPhol1)
  -- `∇v_e` is locally Lipschitz.
  have hPhol2 : ∀ r : ℝ, r < 1 / 2 → ∃ H : ℝ, 0 ≤ H ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n - 1))) r,
        ∀ y ∈ closedBall 0 r, ‖P x - P y‖ ≤ H * dist x y ^ (1 : ℝ) := by
    intro r hr
    set r' : ℝ := max ((r + 1 / 2) / 2) (1 / 4) with hr'
    have hr'0 : 0 < r' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hr'1 : r' < 1 / 2 := max_lt (by linarith) (by norm_num)
    have hrr' : r < r' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hcl : closure (ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r') = closedBall 0 r' :=
      closure_ball 0 hr'0.ne'
    obtain ⟨C2, hV', hC2d, hC2b⟩ := hround1 (ball 0 r') isOpen_ball
      (by rw [hcl]; exact isCompact_closedBall 0 r')
      (by rw [hcl]; exact closedBall_subset_ball hr'1)
    have hdiff : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r',
        DifferentiableAt ℝ (fderiv ℝ v) z := fun z hz =>
      ((hC2d.fderiv_of_isOpen hV' (by norm_num : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        one_ne_zero z hz).differentiableAt (hV'.mem_nhds hz)
    refine ⟨max C2 0, le_max_right _ _, fun x hx y hy => ?_⟩
    have hx' : x ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r' :=
      closedBall_subset_ball hrr' hx
    have hy' : y ∈ ball (0 : EuclideanSpace ℝ (Fin (n - 1))) r' :=
      closedBall_subset_ball hrr' hy
    have h : ‖fderiv ℝ v x - fderiv ℝ v y‖ ≤ max C2 0 * ‖x - y‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (C := max C2 0) hdiff
        (fun z hz => ((hC2b z hz z hz).2.2.1).trans (le_max_left _ _)) (convex_ball 0 r') hy' hx'
    rw [Real.rpow_one, dist_eq_norm]
    calc ‖P x - P y‖ = ‖fderiv ℝ v x - fderiv ℝ v y‖ := by
          rw [hPdef, gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]
      _ ≤ max C2 0 * ‖x - y‖ := h
  -- Second application of Theorem L(b), with exponent `α`.
  have hFα := hFhol 1 one_pos le_rfl hPhol2
  simp only [mul_one] at hFα
  obtain ⟨C, hC⟩ := hLv.2 α hα hα1 hFα V hV hVc hVsub
  exact ⟨C, hψv ▸ hasC2AlphaBound_neg hC⟩

end MongeAmpere

end
