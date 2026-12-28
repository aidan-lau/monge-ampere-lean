/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.HalfDomainFaceQuad
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# [S] Thm 6.4 for general quadratic data `p`: the linear change of variables

Source ([S] = O. Savin, JAMS 26 (2013), arXiv 1101.5436, Thm 6.4). [S]'s data are

  `u = p` on `{p < 1} ∩ ∂Ω ∩ {x_n = 0}`,  `u = 1` on the rest of `∂Ω`

(`savinDataQ q e`, `q = p`), and [S] (p. 26, after Prop. 6.1) reduces general `p` to
`|x'|²/2` "after an affine transformation". Here: given a linear `T` with `(det T)² = 1`,
`⟪T y, e⟫ = c ⟪y, e⟫` (`c > 0`), `q(T y) = |y'|²/2` on the plane and `‖T‖, ‖T⁻¹‖ ≤ K`,
the function `ṽ = v ∘ T` on `T⁻¹ Ω` satisfies the hypotheses of
`exists_halfDomain_c2_lipschitz_bound_faceQuad` with `k/K`, and the conclusions transfer back with
`c₁ = c₀/K³` (`exists_halfDomain_c2_lipschitz_bound_of_normalizer`). The map `T` for
`q(x) = ⟪Q x, x⟫/2` is built in `Boundary/Pogorelov/NormalizingLinearMap.lean`.
-/

public section

open Set Metric Filter Topology
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainViscosity

open MongeAmpere InnerProductSpace MongeAmpere.BoundaryViscosity MongeAmpere.HalfDomainPogorelov

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **[S] Thm 6.4's data for a general `p = q`**: `min(1, q)` on the plane `x_n = 0`, `1` off
it. -/
@[expose] noncomputable def savinDataQ (q : E → ℝ) (e x : E) : ℝ :=
  if ⟪x, e⟫_ℝ = 0 then min 1 (q x) else 1

theorem savinDataQ_faceQuad (e : E) : savinDataQ (faceQuad e) e = savinData e := rfl

/-! ### Definition 2.5 under linear maps (as `LocalizationClass.hasBdryData_comp`, any dimension) -/

private theorem preimage_closedConvexHull' (Φ : (E × ℝ) ≃L[ℝ] (E × ℝ)) (S : Set (E × ℝ)) :
    closedConvexHull ℝ (Φ ⁻¹' S) = Φ ⁻¹' closedConvexHull ℝ S := by
  rw [closedConvexHull_eq_closure_convexHull, closedConvexHull_eq_closure_convexHull,
    ← Φ.image_symm_eq_preimage, ← Φ.image_symm_eq_preimage, Φ.symm.image_closure]
  congr 1
  exact ((Φ.symm : (E × ℝ) →ₗ[ℝ] (E × ℝ)).image_convexHull S).symm

/-- Def. 2.5 data transport: if `u = ψ` on `∂D`, then `u ∘ L = ψ ∘ L` on `∂(L⁻¹ D)`. -/
theorem hasBdryData_comp_linear {D : Set E} {u ψ : E → ℝ} (L : E ≃L[ℝ] E)
    (hu : HasBdryData D u (fun z => (ψ z : EReal))) :
    HasBdryData (L ⁻¹' D) (fun x => u (L x)) (fun x => (ψ (L x) : EReal)) := by
  set Φ : (E × ℝ) ≃L[ℝ] (E × ℝ) := L.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) with hΦ
  have hΦa : ∀ p : E × ℝ, Φ p = (L p.1, p.2) := fun p => rfl
  have hfr : frontier (L ⁻¹' D) = L ⁻¹' frontier D := (L.toHomeomorph.preimage_frontier D).symm
  have hU : upperGraph (L ⁻¹' D) (fun x => u (L x)) = Φ ⁻¹' upperGraph D u := by
    ext ⟨x, t⟩
    simp only [mem_preimage, hΦa]
    rfl
  have hdat : dataGraph (L ⁻¹' D) (fun x => (ψ (L x) : EReal)) =
      Φ ⁻¹' dataGraph D (fun z => (ψ z : EReal)) := by
    ext ⟨x, t⟩
    simp only [mem_preimage, hΦa]
    change (x ∈ frontier (L ⁻¹' D) ∧ _) ↔ (L x ∈ frontier D ∧ _)
    rw [hfr]
    rfl
  have hbox : frontier (L ⁻¹' D) ×ˢ (univ : Set ℝ) = Φ ⁻¹' (frontier D ×ˢ univ) := by
    ext ⟨x, t⟩
    simp only [mem_preimage, hΦa, mem_prod, mem_univ, and_true]
    rw [hfr]
    rfl
  unfold HasBdryData bdryGraph envelopeGraph at hu ⊢
  rw [hU, hdat, hbox, ← Φ.preimage_closure, preimage_closedConvexHull', ← preimage_inter,
    ← preimage_inter, hu]

/-- **[S] Thm 6.4, transport to `|x'|²/2`.** For `K ≥ 1` there is `c₁ > 0` (depending on
`n, k, K`) such that the conclusions of `exists_halfDomain_c2_lipschitz_bound_faceQuad` hold for `v`
with data
`savinDataQ q e`, whenever a normalizing map `T` as in the module docstring exists. -/
theorem exists_halfDomain_c2_lipschitz_bound_of_normalizer [NeZero n] {k K : ℝ} (hk : 0 < k)
    (hk1 : k ≤ 1)
    (hK : 1 ≤ K) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1 / 2 ∧ ∀ (e : E) (q : E → ℝ) (T : E ≃L[ℝ] E) (c : ℝ)
      (Ω : Set E) (v : E → ℝ), ‖e‖ = 1 → 0 < c → (T : E →L[ℝ] E).det ^ 2 = 1 →
      (∀ y, ⟪T y, e⟫_ℝ = c * ⟪y, e⟫_ℝ) → (∀ y, ⟪y, e⟫_ℝ = 0 → q (T y) = faceQuad e y) →
      (∀ y, ‖T y‖ ≤ K * ‖y‖) → (∀ x, ‖T.symm x‖ ≤ K * ‖x‖) →
      IsOpen Ω → Convex ℝ Ω → (∀ x : E, ‖x‖ < k → 0 < ⟪x, e⟫_ℝ → x ∈ Ω) →
      (∀ x ∈ Ω, ‖x‖ < 1 / k) → (∀ x ∈ Ω, 0 < ⟪x, e⟫_ℝ) → ConvexOn ℝ Ω v →
      DetHessianGE Ω v 1 → DetHessianLE Ω v 1 →
      HasBdryData Ω v (fun x => (savinDataQ q e x : EReal)) →
      ∀ x ∈ Ω, ‖x‖ < c₁ →
        HasGradientAt v (gradient v x) x ∧ HasFDerivAt (gradient v) (hessian v x) x ∧
        |v x| ≤ c₁⁻¹ ∧ ‖gradient v x‖ ≤ c₁⁻¹ ∧ ‖hessian v x‖ ≤ c₁⁻¹ ∧
        (∀ z : E, c₁ * ‖z‖ ^ 2 ≤ ⟪hessian v x z, z⟫_ℝ) ∧
        ∀ y ∈ Ω, ‖y‖ < c₁ → ‖hessian v x - hessian v y‖ ≤ c₁⁻¹ * ‖x - y‖ := by
  have hK0 : 0 < K := by linarith
  have hkK : 0 < k / K := by positivity
  have hkK1 : k / K ≤ 1 := (div_le_self hk.le hK).trans hk1
  obtain ⟨c₀, hc0, hc2, hmain⟩ := exists_halfDomain_c2_lipschitz_bound_faceQuad (n := n) hkK hkK1
  set c₁ : ℝ := c₀ / K ^ 3 with hc₁
  have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hc10 : 0 < c₁ := by positivity
  have hc1c0 : c₁ ≤ c₀ := div_le_self hc0.le hK3
  refine ⟨c₁, hc10, hc1c0.trans hc2, ?_⟩
  intro e q T c Ω v he hc hdet hTe hface hTn hSn hΩo hΩc hin hout hpos hv hvGE hvLE hvbd
  -- the transformed problem
  set Ω' : Set E := T ⁻¹' Ω with hΩ'
  set v' : E → ℝ := fun y => v (T y) with hv'
  have hdata : ∀ y, savinDataQ q e (T y) = savinData e y := by
    intro y
    unfold savinDataQ savinData
    by_cases hy : ⟪y, e⟫_ℝ = 0
    · have : ⟪T y, e⟫_ℝ = 0 := by rw [hTe, hy, mul_zero]
      simp [this, hy, hface y hy]
    · have : ⟪T y, e⟫_ℝ ≠ 0 := by rw [hTe]; exact mul_ne_zero hc.ne' hy
      simp [this, hy]
  have hbd' : HasBdryData Ω' v' (fun x => (savinData e x : EReal)) := by
    have h := hasBdryData_comp_linear T (ψ := savinDataQ q e) hvbd
    simp only [hdata] at h
    exact h
  have hdetS : (T.symm : E →L[ℝ] E).det ^ 2 = 1 := by
    rw [T.det_coe_symm, inv_pow, hdet, inv_one]
  have himg : (fun x => T.symm x + 0) '' Ω = Ω' := by
    simp only [add_zero]; exact T.image_symm_eq_preimage Ω
  have hGE' : DetHessianGE Ω' v' 1 := by
    have h1 := hvGE.affine_image T.symm 0 0 0 one_pos
    rw [himg, hdetS] at h1
    convert h1 using 2 with X
    · simp [hv']
    · simp
  have hLE' : DetHessianLE Ω' v' 1 := by
    have h1 := hvLE.affine_image T.symm 0 0 0 one_pos
    rw [himg, hdetS] at h1
    convert h1 using 2 with X
    · simp [hv']
    · simp
  have hv'c : ConvexOn ℝ Ω' v' := hv.comp_linearMap (T : E →ₗ[ℝ] E)
  have hΩ'o : IsOpen Ω' := hΩo.preimage T.continuous
  have hΩ'c : Convex ℝ Ω' := hΩc.linear_preimage (T : E →ₗ[ℝ] E)
  have hin' : ∀ y : E, ‖y‖ < k / K → 0 < ⟪y, e⟫_ℝ → y ∈ Ω' := by
    intro y hy hye
    refine hin (T y) ?_ (by rw [hTe]; positivity)
    calc ‖T y‖ ≤ K * ‖y‖ := hTn y
      _ < K * (k / K) := mul_lt_mul_of_pos_left hy hK0
      _ = k := by field_simp
  have hout' : ∀ y ∈ Ω', ‖y‖ < 1 / (k / K) := by
    intro y hy
    have h1 := hSn (T y)
    rw [T.symm_apply_apply] at h1
    have h2 := hout (T y) hy
    calc ‖y‖ ≤ K * ‖T y‖ := h1
      _ < K * (1 / k) := mul_lt_mul_of_pos_left h2 hK0
      _ = 1 / (k / K) := by field_simp
  have hpos' : ∀ y ∈ Ω', 0 < ⟪y, e⟫_ℝ := by
    intro y hy
    have := hpos (T y) hy
    rw [hTe] at this
    exact pos_of_mul_pos_right this hc.le
  have hM := hmain e Ω' v' he hΩ'o hΩ'c hin' hout' hpos' hv'c hGE' hLE' hbd'
  -- transfer back along `S = T⁻¹`
  set S : E →L[ℝ] E := (T.symm : E →L[ℝ] E) with hS
  have hSnorm : ‖S‖ ≤ K := S.opNorm_le_bound hK0.le fun x => hSn x
  have hSadj : ‖ContinuousLinearMap.adjoint S‖ ≤ K := by
    rw [LinearIsometryEquiv.norm_map]; exact hSnorm
  have hvS : v = fun X => v' (S X) := funext fun X => by
    simp [hv', hS]
  have hSX : ∀ X, T (S X) = X := fun X => T.apply_symm_apply X
  have hSmem : ∀ X ∈ Ω, ‖X‖ < c₁ → S X ∈ Ω' ∧ ‖S X‖ < c₀ := by
    intro X hX hXc
    refine ⟨by change T (S X) ∈ Ω; rw [hSX]; exact hX, ?_⟩
    have h1 : ‖S X‖ ≤ K * ‖X‖ := hSn X
    have h2 : K * ‖X‖ < K * c₁ := mul_lt_mul_of_pos_left hXc hK0
    have h3 : K * c₁ ≤ c₀ := by
      rw [hc₁, mul_div_assoc', div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hK (by norm_num)) hc0.le |>.trans_eq' (by ring)
    linarith
  have hlow : ∀ z : E, ‖z‖ ≤ K * ‖S z‖ := fun z => by
    have := hTn (S z); rwa [hSX] at this
  -- gradient and Hessian of `v` on the open set `S⁻¹ (Ω' ∩ B_{c₀})`
  set W : Set E := S ⁻¹' (Ω' ∩ ball 0 c₀) with hW
  have hWo : IsOpen W := (hΩ'o.inter isOpen_ball).preimage S.continuous
  have hgradv : ∀ X ∈ W, HasGradientAt v (ContinuousLinearMap.adjoint S (gradient v' (S X))) X ∧
      gradient v X = ContinuousLinearMap.adjoint S (gradient v' (S X)) := by
    intro X hX
    have hXb : ‖S X‖ < c₀ := by have := hX.2; rwa [mem_ball, dist_zero_right] at this
    have h1 := ((hM (S X) hX.1 hXb).1.hasFDerivAt).comp X S.hasFDerivAt
    have hvS' : v = v' ∘ S := hvS
    rw [← hvS'] at h1
    have h2 : (toDual ℝ E (gradient v' (S X))).comp S =
        toDual ℝ E (ContinuousLinearMap.adjoint S (gradient v' (S X))) := by
      ext z
      simp only [ContinuousLinearMap.comp_apply, toDual_apply_apply]
      rw [ContinuousLinearMap.adjoint_inner_left]
    rw [h2] at h1
    have h3 : HasGradientAt v (ContinuousLinearMap.adjoint S (gradient v' (S X))) X :=
      hasGradientAt_iff_hasFDerivAt.2 h1
    exact ⟨h3, h3.gradient⟩
  have hhessv : ∀ X ∈ W, HasFDerivAt (gradient v)
      ((ContinuousLinearMap.adjoint S).comp ((hessian v' (S X)).comp S)) X := by
    intro X hX
    have hXb : ‖S X‖ < c₀ := by have := hX.2; rwa [mem_ball, dist_zero_right] at this
    have hev : gradient v =ᶠ[𝓝 X] fun Y => ContinuousLinearMap.adjoint S (gradient v' (S Y)) := by
      filter_upwards [hWo.mem_nhds hX] with Y hY using (hgradv Y hY).2
    have h1 := (ContinuousLinearMap.adjoint S).hasFDerivAt.comp X
      (((hM (S X) hX.1 hXb).2.1).comp X S.hasFDerivAt)
    exact h1.congr_of_eventuallyEq hev
  intro x hx hxc
  obtain ⟨hxΩ', hxb⟩ := hSmem x hx hxc
  have hxW : x ∈ W := ⟨hxΩ', by rw [mem_ball, dist_zero_right]; exact hxb⟩
  obtain ⟨-, -, h3, h4, h5, h6, h7⟩ := hM (S x) hxΩ' hxb
  have hhx : hessian v x = (ContinuousLinearMap.adjoint S).comp ((hessian v' (S x)).comp S) :=
    (hhessv x hxW).fderiv
  have hc01 : c₀⁻¹ ≤ c₁⁻¹ := inv_anti₀ hc10 hc1c0
  have hKc : K ^ 3 * c₀⁻¹ = c₁⁻¹ := by rw [hc₁]; field_simp
  have hK1c : K * c₀⁻¹ ≤ c₁⁻¹ := by
    rw [← hKc]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by norm_num)) (by positivity)
  have hK2c : K ^ 2 * c₀⁻¹ ≤ c₁⁻¹ := by
    rw [← hKc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK (by norm_num)) (by positivity)
  have hnormH : ∀ A : E →L[ℝ] E,
      ‖(ContinuousLinearMap.adjoint S).comp (A.comp S)‖ ≤ K ^ 2 * ‖A‖ := by
    intro A
    calc _ ≤ ‖ContinuousLinearMap.adjoint S‖ * (‖A‖ * ‖S‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ K * (‖A‖ * K) := by
          gcongr
      _ = K ^ 2 * ‖A‖ := by ring
  refine ⟨by rw [(hgradv x hxW).2]; exact (hgradv x hxW).1, by rw [hhx]; exact hhessv x hxW,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hvS]; exact h3.trans hc01
  · rw [(hgradv x hxW).2]
    calc _ ≤ ‖ContinuousLinearMap.adjoint S‖ * ‖gradient v' (S x)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * c₀⁻¹ := mul_le_mul hSadj h4 (norm_nonneg _) hK0.le
      _ ≤ c₁⁻¹ := hK1c
  · rw [hhx]
    calc _ ≤ K ^ 2 * ‖hessian v' (S x)‖ := hnormH _
      _ ≤ K ^ 2 * c₀⁻¹ := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ c₁⁻¹ := hK2c
  · intro z
    rw [hhx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left]
    have h1 := h6 (S z)
    have h2 : ‖z‖ ^ 2 ≤ K ^ 2 * ‖S z‖ ^ 2 := by
      have := hlow z
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    have h3 : c₁ * ‖z‖ ^ 2 ≤ c₀ * ‖S z‖ ^ 2 := by
      have hc1K : c₁ * K ^ 2 ≤ c₀ := by
        rw [hc₁, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [pow_le_pow_right₀ hK (by norm_num : 2 ≤ 3)]
      calc c₁ * ‖z‖ ^ 2 ≤ c₁ * (K ^ 2 * ‖S z‖ ^ 2) := mul_le_mul_of_nonneg_left h2 hc10.le
        _ = (c₁ * K ^ 2) * ‖S z‖ ^ 2 := by ring
        _ ≤ c₀ * ‖S z‖ ^ 2 := mul_le_mul_of_nonneg_right hc1K (by positivity)
    linarith
  · intro y hy hyc
    obtain ⟨hyΩ', hyb⟩ := hSmem y hy hyc
    have hyW : y ∈ W := ⟨hyΩ', by rw [mem_ball, dist_zero_right]; exact hyb⟩
    have hhy : hessian v y = (ContinuousLinearMap.adjoint S).comp ((hessian v' (S y)).comp S) :=
      (hhessv y hyW).fderiv
    rw [hhx, hhy]
    have e1 : (ContinuousLinearMap.adjoint S).comp ((hessian v' (S x)).comp S) -
        (ContinuousLinearMap.adjoint S).comp ((hessian v' (S y)).comp S) =
        (ContinuousLinearMap.adjoint S).comp ((hessian v' (S x) - hessian v' (S y)).comp S) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    rw [e1]
    have h8 := h7 (S y) hyΩ' hyb
    have hSxy : ‖S x - S y‖ ≤ K * ‖x - y‖ := by rw [← map_sub]; exact hSn (x - y)
    calc _ ≤ K ^ 2 * ‖hessian v' (S x) - hessian v' (S y)‖ := hnormH _
      _ ≤ K ^ 2 * (c₀⁻¹ * (K * ‖x - y‖)) := by
          refine mul_le_mul_of_nonneg_left (h8.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_left hSxy (by positivity)
      _ = (K ^ 3 * c₀⁻¹) * ‖x - y‖ := by ring
      _ = c₁⁻¹ * ‖x - y‖ := by rw [hKc]

end MongeAmpere.HalfDomainViscosity

end
