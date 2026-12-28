/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.ApproximationStatements
public import MongeAmpere.Basic.Hessian
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Savin's Lemma 7.5: reduction to one direction

Source: Savin, JAMS 2013 (arXiv 1101.5436), Lemma 7.5, p. 31. The constants `σ₀, ϱ₀` of
Lemma 7.5 do not depend on the direction `e` of the inner normal: the setting of Lemma 7.4 and the
conclusion of Lemma 7.5 are invariant under linear isometries `L` with `L e = e'`.

* `QuadraticApproximationDir`: Lemma 7.5 for a fixed direction `e` and a fixed constant `C₀`.
* `rescaledData_isom`, `ptData_isom`: transport of `RescaledData` and `PtData` along `L`.
* `quadraticApproximationDir_transfer`: `QuadraticApproximationDir` for `e` implies it for `e'`
  (same `σ`, `ϱ`), through the reflection `L` in `(e - e')^⊥` (`reflection_sub`).
* `quadraticApproximation_of_dir`: `QuadraticApproximation` from `QuadraticApproximationDir` for one
  unit vector `e₀`.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryExpansion

open MongeAmpere MongeAmpere.BoundaryLocalization

variable {m : ℕ}

local notation "F" => EuclideanSpace ℝ (Fin (m + 1))

variable (m) in
/-- **Body of Lemma 7.5** for fixed `δ₀, ε₀, σ₀, ϱ₀` and a fixed direction `e`. -/
@[expose] def QuadraticApproximationDirBody (k α lam Lam ϱp C₀ δ ε σ ϱ : ℝ)
    (e : EuclideanSpace ℝ (Fin (m + 1))) :
    Prop :=
  ∀ (f₀ : ℝ) (D : Set F) (w g : F → ℝ) (Bq Bp : F →L[ℝ] F →L[ℝ] ℝ),
    lam ≤ f₀ → f₀ ≤ Lam → RescaledData k σ α f₀ lam Lam e D w g Bq Bp →
    (0 : F) ∈ closure D →
    (∀ x, ϱp * ‖tanPart e x‖ ^ 2 ≤ Bp (tanPart e x) (tanPart e x)) →
    (∀ x, Bp (tanPart e x) (tanPart e x) ≤ ϱp⁻¹ * ‖tanPart e x‖ ^ 2) →
    ∃ γ : ℝ, |γ| ≤ C₀ ∧ ∃ (A : F →L[ℝ] F) (Bq' : F →L[ℝ] F →L[ℝ] ℝ),
      PtData C₀ δ ε α f₀ e {x | ϱ • x ∈ D}
        (fun x => (w (ϱ • x) - γ * ⟪ϱ • x, e⟫) / ϱ ^ 2) (fun x => g (ϱ • x)) A Bq'

variable (m) in
/-- Lemma 7.5 for a fixed direction `e` and a fixed constant `C₀`. -/
@[expose] def QuadraticApproximationDir (k α lam Lam ϱp C₀ : ℝ)
    (e : EuclideanSpace ℝ (Fin (m + 1))) : Prop :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ σ > 0, ∃ ϱ > 0, ϱ ≤ 1 ∧
    ∀ (f₀ : ℝ) (D : Set F) (w g : F → ℝ) (Bq Bp : F →L[ℝ] F →L[ℝ] ℝ),
      lam ≤ f₀ → f₀ ≤ Lam → RescaledData k σ α f₀ lam Lam e D w g Bq Bp →
      (0 : F) ∈ closure D →
      (∀ x, ϱp * ‖tanPart e x‖ ^ 2 ≤ Bp (tanPart e x) (tanPart e x)) →
      (∀ x, Bp (tanPart e x) (tanPart e x) ≤ ϱp⁻¹ * ‖tanPart e x‖ ^ 2) →
      ∃ γ : ℝ, |γ| ≤ C₀ ∧ ∃ (A : F →L[ℝ] F) (Bq' : F →L[ℝ] F →L[ℝ] ℝ),
        PtData C₀ δ ε α f₀ e {x | ϱ • x ∈ D}
          (fun x => (w (ϱ • x) - γ * ⟪ϱ • x, e⟫) / ϱ ^ 2) (fun x => g (ϱ • x)) A Bq'

/-! ### Linear isometries -/

/-- `L` as a continuous linear map. -/
@[expose] noncomputable def isoL (L : F ≃ₗᵢ[ℝ] F) : F →L[ℝ] F :=
  (L.toContinuousLinearEquiv : F →L[ℝ] F)

theorem isoL_apply (L : F ≃ₗᵢ[ℝ] F) (x : F) : isoL L x = L x := rfl

/-- `B(L ·, L ·)`. -/
@[expose] noncomputable def bcomp (B : F →L[ℝ] F →L[ℝ] ℝ) (L : F ≃ₗᵢ[ℝ] F) :
    F →L[ℝ] F →L[ℝ] ℝ :=
  B.bilinearComp (isoL L) (isoL L)

theorem bcomp_apply (B : F →L[ℝ] F →L[ℝ] ℝ) (L : F ≃ₗᵢ[ℝ] F) (x y : F) :
    bcomp B L x y = B (L x) (L y) := rfl

theorem norm_bcomp_le (B : F →L[ℝ] F →L[ℝ] ℝ) (L : F ≃ₗᵢ[ℝ] F) : ‖bcomp B L‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (norm_nonneg _) fun x y => ?_
  rw [bcomp_apply]
  have := B.le_opNorm₂ (L x) (L y)
  rwa [L.norm_map, L.norm_map] at this

/-- `L⁻¹ A L`. -/
@[expose] noncomputable def conjL (A : F →L[ℝ] F) (L : F ≃ₗᵢ[ℝ] F) : F →L[ℝ] F :=
  isoL L.symm ∘L A ∘L isoL L

theorem conjL_apply (A : F →L[ℝ] F) (L : F ≃ₗᵢ[ℝ] F) (x : F) :
    conjL A L x = L.symm (A (L x)) := rfl

theorem inner_symm_left (L : F ≃ₗᵢ[ℝ] F) (u y : F) : ⟪L.symm u, y⟫ = ⟪u, L y⟫ := by
  rw [← L.inner_map_map, L.apply_symm_apply]

theorem inner_conjL (A : F →L[ℝ] F) (L : F ≃ₗᵢ[ℝ] F) (x y : F) :
    ⟪conjL A L x, y⟫ = ⟪A (L x), L y⟫ := by
  rw [conjL_apply, inner_symm_left]

theorem det_conjL (A : F →L[ℝ] F) (L : F ≃ₗᵢ[ℝ] F) : (conjL A L).det = A.det := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det]
  exact LinearMap.det_conj (A : F →ₗ[ℝ] F) L.symm.toLinearEquiv

theorem norm_conjL_le (A : F →L[ℝ] F) (L : F ≃ₗᵢ[ℝ] F) : ‖conjL A L‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [conjL_apply, LinearIsometryEquiv.norm_map, ← L.norm_map x]
  exact A.le_opNorm _

/-- An isometry has `det² = 1`. -/
theorem det_isoL_sq (L : F ≃ₗᵢ[ℝ] F) : (isoL L).det ^ 2 = 1 := by
  have hadj : isoL L.symm = ContinuousLinearMap.adjoint (isoL L) := by
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [isoL_apply, isoL_apply, inner_symm_left]
  have hcomp : (isoL L).det * (isoL L.symm).det = 1 := by
    rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
    have : ((isoL L : F →ₗ[ℝ] F) ∘ₗ (isoL L.symm : F →ₗ[ℝ] F)) = LinearMap.id := by
      ext x; simp [isoL_apply]
    rw [this, LinearMap.det_id]
  rw [hadj, MongeAmpere.det_continuousLinearMap_adjoint] at hcomp
  rw [sq]; exact hcomp

/-! ### The direction `e` under `L` -/

variable {e e' : EuclideanSpace ℝ (Fin (m + 1))}

theorem inner_isom {L : F ≃ₗᵢ[ℝ] F} (hL : L e = e') (x : F) : ⟪L x, e'⟫ = ⟪x, e⟫ := by
  rw [← hL, L.inner_map_map]

theorem tanPart_isom {L : F ≃ₗᵢ[ℝ] F} (hL : L e = e') (x : F) :
    tanPart e' (L x) = L (tanPart e x) := by
  rw [tanPart, tanPart, inner_isom hL, map_sub, map_smul, hL]

theorem norm_tanPart_isom {L : F ≃ₗᵢ[ℝ] F} (hL : L e = e') (x : F) :
    ‖tanPart e' (L x)‖ = ‖tanPart e x‖ := by
  rw [tanPart_isom hL, L.norm_map]

theorem bcomp_tanPart (B : F →L[ℝ] F →L[ℝ] ℝ) {L : F ≃ₗᵢ[ℝ] F} (hL : L e = e') (x : F) :
    bcomp B L (tanPart e x) (tanPart e x) = B (tanPart e' (L x)) (tanPart e' (L x)) := by
  rw [bcomp_apply, tanPart_isom hL]

theorem inner_conjL_tanPart (A : F →L[ℝ] F) {L : F ≃ₗᵢ[ℝ] F} (hL : L e = e') (x : F) :
    ⟪conjL A L (tanPart e x), tanPart e x⟫ = ⟪A (tanPart e' (L x)), tanPart e' (L x)⟫ := by
  rw [inner_conjL, tanPart_isom hL]

/-! ### Viscosity inequalities under `L` -/

theorem detGEFun_isom (L : F ≃ₗᵢ[ℝ] F) {D : Set F} {w g : F → ℝ}
    (H : MongeAmpere.DetHessianGEFun D w g) :
    MongeAmpere.DetHessianGEFun (L ⁻¹' D) (fun x => w (L x)) (fun x => g (L x)) := by
  have key := MongeAmpere.detHessianGEFun_affine_image H L.symm.toContinuousLinearEquiv 0 0 0
    one_pos
  have hset : (fun x => L.symm.toContinuousLinearEquiv x + 0) '' D = L ⁻¹' D := by
    ext y
    simp only [add_zero, mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨L y, hy, by simp⟩
  have hfun : (fun X => 1 * w (L.symm.toContinuousLinearEquiv.symm (X - 0)) +
      (⟪(0 : F), X⟫ + 0)) = fun x => w (L x) := by
    funext X; simp
  have hdet := det_isoL_sq L.symm
  have hrhs : (fun X => (1 : ℝ) ^ (m + 1) *
      (((L.symm.toContinuousLinearEquiv : F →L[ℝ] F)).det ^ 2)⁻¹ *
        g (L.symm.toContinuousLinearEquiv.symm (X - 0))) = fun x => g (L x) := by
    funext X
    have : ((L.symm.toContinuousLinearEquiv : F →L[ℝ] F)).det ^ 2 = 1 := hdet
    rw [this]; simp
  rw [hset, hfun, hrhs] at key
  exact key

theorem detLEFun_isom (L : F ≃ₗᵢ[ℝ] F) {D : Set F} {w g : F → ℝ}
    (H : MongeAmpere.DetHessianLEFun D w g) :
    MongeAmpere.DetHessianLEFun (L ⁻¹' D) (fun x => w (L x)) (fun x => g (L x)) := by
  have key := MongeAmpere.detHessianLEFun_affine_image H L.symm.toContinuousLinearEquiv 0 0 0
    one_pos
  have hset : (fun x => L.symm.toContinuousLinearEquiv x + 0) '' D = L ⁻¹' D := by
    ext y
    simp only [add_zero, mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨L y, hy, by simp⟩
  have hfun : (fun X => 1 * w (L.symm.toContinuousLinearEquiv.symm (X - 0)) +
      (⟪(0 : F), X⟫ + 0)) = fun x => w (L x) := by
    funext X; simp
  have hdet := det_isoL_sq L.symm
  have hrhs : (fun X => (1 : ℝ) ^ (m + 1) *
      (((L.symm.toContinuousLinearEquiv : F →L[ℝ] F)).det ^ 2)⁻¹ *
        g (L.symm.toContinuousLinearEquiv.symm (X - 0))) = fun x => g (L x) := by
    funext X
    have : ((L.symm.toContinuousLinearEquiv : F →L[ℝ] F)).det ^ 2 = 1 := hdet
    rw [this]; simp
  rw [hset, hfun, hrhs] at key
  exact key

/-! ### Transport of the setting and of the conclusion -/

theorem closure_isom (L : F ≃ₗᵢ[ℝ] F) (D : Set F) : closure (L ⁻¹' D) = L ⁻¹' closure D :=
  (L.toHomeomorph.preimage_closure D).symm

theorem frontier_isom (L : F ≃ₗᵢ[ℝ] F) (D : Set F) : frontier (L ⁻¹' D) = L ⁻¹' frontier D :=
  (L.toHomeomorph.preimage_frontier D).symm

/-- **`RescaledData` under a linear isometry** `L` with `L e = e'`. -/
theorem rescaledData_isom {L : F ≃ₗᵢ[ℝ] F} (hL : L e = e') (he : ‖e‖ = 1)
    {k σ α f₀ lam Lam : ℝ} {D : Set F} {w g : F → ℝ} {Bq Bp : F →L[ℝ] F →L[ℝ] ℝ}
    (H : RescaledData k σ α f₀ lam Lam e' D w g Bq Bp) :
    RescaledData k σ α f₀ lam Lam e (L ⁻¹' D) (fun x => w (L x)) (fun x => g (L x))
      (bcomp Bq L) (bcomp Bp L) := by
  have hcl := closure_isom L D
  have hfr := frontier_isom L D
  refine
    { norm_e := he
      k_pos := H.k_pos
      isOpen := H.isOpen.preimage L.continuous
      convex := H.convex.linear_preimage L.toLinearEquiv.toLinearMap
      inner_pos := fun x hx => by rw [← inner_isom hL]; exact H.inner_pos _ hx
      continuousOn := by
        rw [hcl]; exact H.continuousOn.comp L.continuous.continuousOn (mapsTo_preimage _ _)
      convexOn := by
        rw [hcl]; exact H.convexOn.comp_linearMap L.toLinearEquiv.toLinearMap
      nonneg := fun x hx => H.nonneg _ (by rw [hcl] at hx; exact hx)
      zero := by simp only [map_zero]; exact H.zero
      detGE_lam := detGEFun_isom L (g := fun _ => lam) H.detGE_lam
      detLE_Lam := detLEFun_isom L (g := fun _ => Lam) H.detLE_Lam
      detGE := detGEFun_isom L H.detGE
      detLE := detLEFun_isom L H.detLE
      sec_inner := fun x hx hxk =>
        H.sec_inner _ (by rw [hcl] at hx; exact hx) (by rwa [L.norm_map])
      sec_outer := fun x hx hw => by
        rw [← L.norm_map x]; exact H.sec_outer _ (by rw [hcl] at hx; exact hx) hw
      rhs := fun x hx hxk => by
        rw [← L.norm_map x]; exact H.rhs _ hx (by rwa [L.norm_map])
      bdry_q := fun x hx hxk => by
        rw [bcomp_tanPart Bq hL, ← inner_isom hL, ← L.norm_map x]
        exact H.bdry_q _ (by rw [hfr] at hx; exact hx) (by rwa [L.norm_map])
      q_small := (norm_bcomp_le Bq L).trans H.q_small
      bdry_p := fun x hx hxk => by
        rw [bcomp_tanPart Bp hL, ← L.norm_map x]
        exact H.bdry_p _ (by rw [hfr] at hx; exact hx) (by rwa [L.norm_map]) }

/-- **`PtData` under a linear isometry** `L` with `L e = e'` (domain, function and right hand
side given pointwise). -/
theorem ptData_isom {L : F ≃ₗᵢ[ℝ] F} (hL : L e = e') {C₀ δ ε α f₀ : ℝ} {D : Set F}
    {w g : F → ℝ} {A : F →L[ℝ] F} {Bq : F →L[ℝ] F →L[ℝ] ℝ}
    (H : PtData C₀ δ ε α f₀ e' D w g A Bq) {D₁ : Set F} {w₁ g₁ : F → ℝ}
    (hD : ∀ x, x ∈ D₁ ↔ L x ∈ D) (hw : ∀ x, w₁ x = w (L x)) (hg : ∀ x, g₁ x = g (L x)) :
    PtData C₀ δ ε α f₀ e D₁ w₁ g₁ (conjL A L) (bcomp Bq L) := by
  obtain rfl : D₁ = L ⁻¹' D := Set.ext hD
  obtain rfl : w₁ = fun x => w (L x) := funext hw
  obtain rfl : g₁ = fun x => g (L x) := funext hg
  have hfr := frontier_isom L D
  refine
    { rhs := fun x hx hx1 => ?_
      close := fun x hx hx1 => ?_
      symm := fun v v' => ?_
      psd := fun v => ?_
      det_eq := (det_conjL A L).trans H.det_eq
      norm_le := (norm_conjL_le A L).trans H.norm_le
      p_lower := fun x => ?_
      p_upper := fun x => ?_
      bdry_q := fun x hx hx1 => ?_
      q_small := (norm_bcomp_le Bq L).trans H.q_small
      bdry_p := fun x hx hx1 => ?_ }
  · rw [← L.norm_map x]; exact H.rhs _ hx (by rwa [L.norm_map])
  · rw [inner_conjL]; exact H.close _ hx (by rwa [L.norm_map])
  · calc ⟪conjL A L v, v'⟫ = ⟪A (L v), L v'⟫ := inner_conjL _ _ _ _
      _ = ⟪L v, A (L v')⟫ := H.symm _ _
      _ = ⟪A (L v'), L v⟫ := by rw [real_inner_comm]
      _ = ⟪conjL A L v', v⟫ := (inner_conjL _ _ _ _).symm
      _ = ⟪v, conjL A L v'⟫ := by rw [real_inner_comm]
  · rw [inner_conjL]; exact H.psd _
  · rw [inner_conjL_tanPart A hL, ← norm_tanPart_isom hL]; exact H.p_lower _
  · rw [inner_conjL_tanPart A hL, ← norm_tanPart_isom hL]; exact H.p_upper _
  · rw [bcomp_tanPart Bq hL, ← inner_isom hL, ← L.norm_map x]
    exact H.bdry_q _ (by rw [hfr] at hx; exact hx) (by rwa [L.norm_map])
  · rw [inner_conjL_tanPart A hL, ← L.norm_map x]
    exact H.bdry_p _ (by rw [hfr] at hx; exact hx) (by rwa [L.norm_map])

/-! ### Transfer between directions -/

/-- The body of Lemma 7.5 transfers from `e` to `e'` with the same constants. -/
theorem quadraticApproximationDirBody_transfer {k α lam Lam ϱp C₀ δ ε σ ϱ : ℝ} (he : ‖e‖ = 1)
    (he' : ‖e'‖ = 1)
    (H : QuadraticApproximationDirBody m k α lam Lam ϱp C₀ δ ε σ ϱ e) :
    QuadraticApproximationDirBody m k α lam Lam ϱp C₀ δ ε σ ϱ e' := by
  intro f₀ D w g Bq Bp h1 h2 hR h0 hlo hup
  set L : F ≃ₗᵢ[ℝ] F := Submodule.reflection (ℝ ∙ (e - e'))ᗮ with hLdef
  have hL : L e = e' := Submodule.reflection_sub (he.trans he'.symm)
  have hR₁ := rescaledData_isom hL he hR
  have h0₁ : (0 : F) ∈ closure (L ⁻¹' D) := by
    rw [closure_isom]; change L 0 ∈ closure D; rw [map_zero]; exact h0
  have hlo₁ : ∀ x, ϱp * ‖tanPart e x‖ ^ 2 ≤ bcomp Bp L (tanPart e x) (tanPart e x) := fun x => by
    rw [bcomp_tanPart Bp hL, ← norm_tanPart_isom hL]; exact hlo _
  have hup₁ : ∀ x, bcomp Bp L (tanPart e x) (tanPart e x) ≤ ϱp⁻¹ * ‖tanPart e x‖ ^ 2 :=
    fun x => by rw [bcomp_tanPart Bp hL, ← norm_tanPart_isom hL]; exact hup _
  obtain ⟨γ, hγ, A, Bq', hP⟩ := H f₀ (L ⁻¹' D) (fun x => w (L x)) (fun x => g (L x))
    (bcomp Bq L) (bcomp Bp L) h1 h2 hR₁ h0₁ hlo₁ hup₁
  have hM : L.symm e' = e := by rw [← hL, L.symm_apply_apply]
  have hLs : ∀ x : F, L (ϱ • L.symm x) = ϱ • x := fun x => by
    rw [map_smul, L.apply_symm_apply]
  refine ⟨γ, hγ, conjL A L.symm, bcomp Bq' L.symm, ptData_isom hM hP (fun x => ?_)
    (fun x => ?_) (fun x => ?_)⟩
  · simp only [mem_ofPred_eq, mem_preimage, hLs]
  · simp only [hLs]
    rw [real_inner_smul_left, real_inner_smul_left, ← inner_isom hL, L.apply_symm_apply]
  · simp only [hLs]

theorem quadraticApproximationDir_transfer {k α lam Lam ϱp C₀ : ℝ} (he : ‖e‖ = 1) (he' : ‖e'‖ = 1)
    (H : QuadraticApproximationDir m k α lam Lam ϱp C₀ e) :
    QuadraticApproximationDir m k α lam Lam ϱp C₀ e' := by
  intro δ ε hδ hε
  obtain ⟨σ, hσ, ϱ, hϱ, hϱ1, H'⟩ := H δ ε hδ hε
  exact ⟨σ, hσ, ϱ, hϱ, hϱ1, quadraticApproximationDirBody_transfer (m := m) he he' H'⟩

/-- **Lemma 7.5 from one direction.** -/
theorem quadraticApproximation_of_dir {k α lam Lam ϱp : ℝ} {e₀ : F} (he₀ : ‖e₀‖ = 1)
    (H : 0 < ϱp → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ QuadraticApproximationDir m k α lam Lam ϱp C₀ e₀) :
    QuadraticApproximation m k α lam Lam ϱp := by
  intro hϱp
  obtain ⟨C₀, hC₀, H⟩ := H hϱp
  refine ⟨C₀, hC₀, fun δ ε hδ hε => ?_⟩
  obtain ⟨σ, hσ, ϱ, hϱ, hϱ1, H'⟩ := H δ ε hδ hε
  refine ⟨σ, hσ, ϱ, hϱ, hϱ1, fun f₀ e D w g Bq Bp h1 h2 hR h0 hlo hup => ?_⟩
  exact quadraticApproximationDirBody_transfer
      (m := m) he₀ hR.norm_e H' f₀ D w g Bq Bp h1 h2 hR h0 hlo hup

end MongeAmpere.BoundaryExpansion

end
