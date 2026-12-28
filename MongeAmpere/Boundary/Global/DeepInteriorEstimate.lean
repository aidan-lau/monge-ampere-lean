/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.InteriorC2Alpha.Applications.DetOneEvansKrylov
public import MongeAmpere.Section.GeometricShrinking
public import MongeAmpere.Compat.Holder
public import MongeAmpere.Compat.Convexity

/-!
# Deep-interior `C^{2,α}` estimate

Let `Ω` be bounded, open and convex, `u` convex on `Ω̄`, `C²` in `Ω`, `L`-Lipschitz on `Ω̄`, with
`det D²u = f`, `λ ≤ f` and `‖f‖_{C^{0,α}(Ω)} ≤ K`. Assume the uniform separation from the boundary
at depth `δ`: for `dist(y, ∂Ω) ≥ δ` and `z ∈ ∂Ω`, `u y + Du(y)(z - y) + κ ≤ u z`. (Some such
hypothesis is necessary: for `d ≥ 3`, Lipschitz boundary data alone do not give uniform strict
convexity, by Pogorelov's example.)

`exists_deep_interior_holder`: there are `C, r₀`, depending only on the data, with
`‖D²u(y)‖ ≤ C` and `‖D²u(y) - D²u(z)‖ ≤ C ‖y - z‖^α` for `y, z` at depth `≥ δ`, `‖y - z‖ < r₀`.

Proof. Put `h = κ/2` and `s = min(δ/2, 1, h/(2L₊ + 1))`. The section `S = S_h(u, y)` has
`S̄ ⊆ Ω` (a point of `S̄ ∩ ∂Ω` would violate the separation) and contains `B_s(y)` (Lipschitz
bound and `‖Du(y)‖ ≤ L₊`). Normalize by the dilation `Φ z = y + s z`: `G = Φ⁻¹(S)`,
`V = h⁻¹(u - ℓ_{y,h}) ∘ Φ` (`SectionGeometry.normalizedFn`), so `B₁ ⊆ G ⊆ B_{2R/s}`, `V = 0` on
`∂G`, `D²V = c D²u ∘ Φ` with `c = s²/h`, `det D²V = c^d f ∘ Φ`. Caffarelli's interior estimate
(`InteriorC2Alpha.interior_C2alpha`, distance `1/4`) bounds `D²V` and its `α`-Hölder seminorm on
`B_{1/2}`; scaling back gives the claim with `r₀ = s/2`.
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace MongeAmpere.GlobalRegularity

open MongeAmpere.SectionGeometry MongeAmpere.Compat MongeAmpere.DetOneEvansKrylov MongeAmpere.SectionShrinking

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- On a normalized domain `B₁ ⊆ G ⊆ B_D` (`d ≥ 1`), the points of `B_{1/2}` lie in `G` at
distance `> 1/4` from `∂G`. -/
theorem mem_and_lt_infDist_frontier (hd : 0 < d) {G : Set (E d)} {D : ℝ} (hGo : IsOpen G)
    (hB1 : ball (0 : E d) 1 ⊆ G) (hBD : G ⊆ ball (0 : E d) D) {z : E d} (hz : ‖z‖ < 1 / 2) :
    z ∈ G ∧ 1 / 4 < infDist z (frontier G) := by
  have hfr : (frontier G).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨⟨0, hB1 (mem_ball_self one_pos)⟩, fun hG => ?_⟩
    have hD : 0 < D := by simpa using hBD (hB1 (mem_ball_self one_pos))
    have := hBD (hG ▸ mem_univ (EuclideanSpace.single (⟨0, hd⟩ : Fin d) D))
    have h1 : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) D‖ = D := by simp [abs_of_pos hD]
    rw [mem_ball_zero_iff, h1] at this
    exact lt_irrefl _ this
  refine ⟨hB1 (mem_ball_zero_iff.2 (by linarith)), ?_⟩
  have : (1 / 2 : ℝ) ≤ infDist z (frontier G) := by
    refine (le_infDist hfr).2 fun w hw => ?_
    have hwG : w ∉ G := by
      rw [hGo.frontier_eq] at hw; exact hw.2
    have hw1 : 1 ≤ ‖w‖ := by
      by_contra hcon
      exact hwG (hB1 (mem_ball_zero_iff.2 (not_le.1 hcon)))
    rw [dist_comm, dist_eq_norm]
    have := norm_sub_norm_le w z
    linarith
  linarith

/-- The excess of an `L`-Lipschitz `u` over its tangent plane at `y` is at most `2L‖x - y‖`. -/
theorem excess_le {Ω : Set (E d)} (hΩo : IsOpen Ω) {u : (E d) → ℝ} {Lp : ℝ} (hLp : 0 ≤ Lp)
    (hLip : ∀ x ∈ closure Ω, ∀ z ∈ closure Ω, |u z - u x| ≤ Lp * ‖z - x‖) {y : E d}
    (hy : y ∈ Ω) {x : E d} (hx : x ∈ Ω) :
    u x - (u y + fderiv ℝ u y (x - y)) ≤ 2 * Lp * ‖x - y‖ := by
  have hDu : ‖fderiv ℝ u y‖ ≤ Lp := by
    refine norm_fderiv_le_of_lip' ℝ hLp ?_
    filter_upwards [hΩo.mem_nhds hy] with x hx
    rw [Real.norm_eq_abs]
    exact hLip y (subset_closure hy) x (subset_closure hx)
  have h1 := hLip y (subset_closure hy) x (subset_closure hx)
  have h2 := (fderiv ℝ u y).le_opNorm (x - y)
  rw [Real.norm_eq_abs] at h2
  have h3 : ‖fderiv ℝ u y‖ * ‖x - y‖ ≤ Lp * ‖x - y‖ :=
    mul_le_mul_of_nonneg_right hDu (norm_nonneg _)
  have := neg_abs_le (fderiv ℝ u y (x - y))
  have := le_abs_self (u x - u y)
  linarith

/-- Rescaling `z ↦ s⁻¹ (z - y)` sends `B_{s/2}(y)` into `B_{1/2}` and is inverted by
`w ↦ y + s w`. -/
theorem rescale_mem {s : ℝ} (hs : 0 < s) {y z : E d} (hz : ‖z - y‖ < s / 2) :
    ‖s⁻¹ • (z - y)‖ < 1 / 2 ∧ y + s • (s⁻¹ • (z - y)) = z := by
  refine ⟨?_, by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_lt_iff₀ hs]
  linarith

/-- **Deep-interior uniform `C^{2,α}` estimate** (`infra:boundary_interior`). -/
theorem exists_deep_interior_holder (hd : 2 ≤ d) {α : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {Ω : Set (E d)} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) {lam L δ : ℝ} (hlam : 0 < lam) (hδ : 0 < δ) {κ : ℝ} (hκ : 0 < κ)
    (K : ℝ≥0) :
    ∃ C r₀ : ℝ, 0 < r₀ ∧ 0 ≤ C ∧ ∀ f u : (E d) → ℝ, ConvexOn ℝ (closure Ω) u →
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, (hessianMatrix u x).det = f x) → (∀ x ∈ Ω, lam ≤ f x) →
      HolderNormLE 0 α Ω f K →
      (∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u y - u x| ≤ L * ‖y - x‖) →
      (∀ y ∈ Ω, δ ≤ infDist y (frontier Ω) → ∀ z ∈ frontier Ω,
          u y + fderiv ℝ u y (z - y) + κ ≤ u z) →
      ∀ y ∈ Ω, δ ≤ infDist y (frontier Ω) →
        ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ C ∧
        ∀ z ∈ Ω, δ ≤ infDist z (frontier Ω) → ‖y - z‖ < r₀ →
          ‖fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z‖ ≤ C * ‖y - z‖ ^ (α : ℝ) := by
  obtain ⟨R, hR⟩ := hΩb.subset_ball (0 : E d)
  obtain ⟨y₀, hy₀⟩ := hne
  have hRpos : 0 < R := (norm_nonneg y₀).trans_lt (mem_ball_zero_iff.1 (hR hy₀))
  set Lp := max L 0 with hLpdef
  have hLp : 0 ≤ Lp := le_max_right _ _
  set h := κ / 2 with hhdef
  have hh : 0 < h := by positivity
  set s := min (δ / 2) (min 1 (h / (2 * Lp + 1))) with hsdef
  have hs : 0 < s := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hsδ : s < δ := (min_le_left _ _).trans_lt (by linarith)
  have hs1 : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hsL : 2 * Lp * s ≤ h := by
    have h1 : s ≤ h / (2 * Lp + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  set c := h⁻¹ * s ^ 2 with hcdef
  have hc : 0 < c := by positivity
  have hcd : 0 ≤ c ^ d := by positivity
  set D := 2 * R / s with hDdef
  set lam' := c ^ d * lam with hlam'def
  set Λ' := c ^ d * max lam K with hΛ'def
  have hlam' : 0 < lam' := by positivity
  have hlamΛ' : lam' ≤ Λ' := mul_le_mul_of_nonneg_left (le_max_left _ _) hcd
  set K' : ℝ≥0 := (c ^ d).toNNReal * K with hK'def
  have hK' : (K' : ℝ) = c ^ d * K := by
    rw [hK'def, NNReal.coe_mul, Real.coe_toNNReal _ hcd]
  obtain ⟨C₀, hC₀⟩ := InteriorC2Alpha.interior_C2alpha (d := d) (lam := lam') (Λ := Λ')
    (D := D) (ϱ := 1 / 4) (K := K') hlam' hlamΛ' hα (by norm_num)
  have hsα : 1 ≤ s⁻¹ ^ (α : ℝ) :=
    Real.one_le_rpow (one_le_inv₀ hs |>.2 hs1) α.coe_nonneg
  refine ⟨c⁻¹ * C₀ * s⁻¹ ^ (α : ℝ), s / 2, by positivity, by positivity, ?_⟩
  intro f u hu huc hu2 hdet hflam hfH hLip hgap y hy hyδ
  obtain ⟨hfc, hfb, -⟩ := holderNormLE_zero_iff.1 hfH
  have hfK : ∀ x ∈ Ω, f x ≤ K := fun x hx => by
    have := hfb x hx
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have huΩ : ConvexOn ℝ Ω u := hu.subset subset_closure hΩc
  have hLip' : ∀ x ∈ closure Ω, ∀ z ∈ closure Ω, |u z - u x| ≤ Lp * ‖z - x‖ := fun x hx z hz =>
    (hLip x hx z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  -- excess of `u` over its tangent plane at `y`
  set g : (E d) → ℝ := fun x => u x - (u y + fderiv ℝ u y (x - y)) with hgdef
  have hg_le : ∀ x ∈ Ω, g x ≤ 2 * Lp * ‖x - y‖ := fun x hx => excess_le hΩo hLp hLip' hy hx
  -- the section and its closure
  set S := mongeAmpereSection Ω u y h with hSdef
  set T := closure Ω ∩ g ⁻¹' Iic h with hTdef
  have hTc : IsClosed T := by
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ isClosed_closure isClosed_Iic
    exact huc.sub (continuousOn_const.add ((fderiv ℝ u y).continuous.comp
      (continuous_id.sub continuous_const)).continuousOn)
  have hST : S ⊆ T := fun x hx => ⟨subset_closure hx.1, by
    simp only [mem_preimage, mem_Iic, hgdef]
    have := hx.2
    linarith⟩
  have hcl : closure S ⊆ Ω := by
    refine (closure_minimal hST hTc).trans fun z hz => ?_
    by_contra hzΩ
    have hzf : z ∈ frontier Ω := ⟨hz.1, by rwa [hΩo.interior_eq]⟩
    have h1 := hgap y hy hyδ z hzf
    have h2 : g z ≤ h := hz.2
    simp only [hgdef] at h2
    linarith
  -- the normalized configuration
  set A : Matrix (Fin d) (Fin d) ℝ := s • (1 : Matrix (Fin d) (Fin d) ℝ) with hAdef
  have hA : A.det ≠ 0 := by
    rw [hAdef, Matrix.det_smul, Matrix.det_one, mul_one]; exact pow_ne_zero _ hs.ne'
  have hAs : A.IsSymm := Matrix.isSymm_one.smul s
  have hΦ : ∀ z, johnMap y A z = y + s • z := johnMap_smul_one y s
  set G := johnMap y A ⁻¹' S with hGdef
  set V := normalizedFn u y h y A with hVdef
  have hGo : IsOpen G := isOpen_preimage_section hΩo hu2.continuousOn y h y A
  have hGc : Convex ℝ G := convex_preimage_section huΩ y h y A
  have hB1 : ball (0 : E d) 1 ⊆ G := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    have hnorm : ‖johnMap y A z - y‖ = s * ‖z‖ := by
      rw [hΦ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    have hzΩ : johnMap y A z ∈ Ω := by
      refine ball_subset_of_lt_infDist_frontier hΩo hy (hsδ.trans_le hyδ) ?_
      rw [mem_ball, dist_eq_norm, hnorm]
      nlinarith [norm_nonneg z]
    refine (mem_preimage_section_iff hh y A z).2 ⟨hzΩ, ?_⟩
    have h1 := hg_le _ hzΩ
    rw [hnorm] at h1
    have h2 : 2 * Lp * (s * ‖z‖) < h := by
      have : 2 * Lp * s * ‖z‖ ≤ h * ‖z‖ := mul_le_mul_of_nonneg_right hsL (norm_nonneg z)
      nlinarith [norm_nonneg z]
    rw [normalizedFn]
    refine mul_neg_of_pos_of_neg (inv_pos.2 hh) ?_
    simp only [hgdef] at h1
    linarith
  have hBD : G ⊆ ball (0 : E d) D := by
    intro z hz
    have h1 := mem_ball_zero_iff.1 (hR (hz.1))
    have h2 := mem_ball_zero_iff.1 (hR hy)
    rw [hΦ] at h1
    have h3 : s * ‖z‖ ≤ ‖y + s • z‖ + ‖y‖ := by
      have := norm_sub_le (y + s • z) y
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le] at this
    rw [mem_ball_zero_iff, hDdef, lt_div_iff₀ hs]
    linarith
  have hV2 : ContDiffOn ℝ 2 V G := (contDiffOn_normalizedFn hu2 y h y A).mono fun z hz => hz.1
  have hess : ∀ z ∈ G, hessianMatrix V z = c • hessianMatrix u (johnMap y A z) := by
    intro z hz
    rw [hVdef, hessianMatrix_normalizedFn hΩo hu2 y h y hAs hA hz.1, hAdef]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    congr 1
    rw [hcdef]
    ring
  have hD2 : ∀ z ∈ G, fderiv ℝ (fderiv ℝ V) z = c • fderiv ℝ (fderiv ℝ u) (y + s • z) :=
    fun z hz => by rw [← hΦ]; exact fderiv_fderiv_eq_smul_of_hessianMatrix_eq (hess z hz)
  have hVsc : StrictConvexOn ℝ G V :=
    strictConvexOn_of_posDef_hessianMatrix hGo hGc hV2 fun z hz => by
      rw [hess z hz]
      refine (posDef_hessianMatrix_of_convexOn_of_det_pos hΩo huΩ hu2 hz.1 ?_).smul hc
      rw [hdet _ hz.1]
      exact hlam.trans_le (hflam _ hz.1)
  -- the right-hand side
  set F : (E d) → ℝ := fun z => c ^ d * f (johnMap y A z) with hFdef
  have hFc : ContinuousOn F G :=
    continuousOn_const.mul (hfc.comp (continuous_johnMap y A).continuousOn fun z hz => hz.1)
  have hFb : ∀ z ∈ G, lam' ≤ F z ∧ F z ≤ Λ' := fun z hz =>
    ⟨mul_le_mul_of_nonneg_left (hflam _ hz.1) hcd,
      mul_le_mul_of_nonneg_left ((hfK _ hz.1).trans (le_max_right _ _)) hcd⟩
  have hFH : HolderNormLE 0 α G F K' := by
    refine holderNormLE_zero_iff.2
      ⟨hFc, fun z hz => ?_, holderOnWith_of_dist_le fun z hz w hw => ?_⟩
    · rw [Real.norm_eq_abs, abs_of_nonneg (hlam'.le.trans (hFb z hz).1), hK']
      exact mul_le_mul_of_nonneg_left (hfK _ hz.1) hcd
    · have h1 := abs_sub_le_of_holderNormLE_zero hfH hz.1 hw.1
      have hdist : dist (johnMap y A z) (johnMap y A w) = s * dist z w := by
        rw [hΦ, hΦ, dist_add_left, dist_smul₀, Real.norm_of_nonneg hs.le]
      rw [hdist, Real.mul_rpow hs.le dist_nonneg] at h1
      have hsa : s ^ (α : ℝ) ≤ 1 := Real.rpow_le_one hs.le hs1 α.coe_nonneg
      have hda : 0 ≤ dist z w ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
      have h2 : (K : ℝ) * (s ^ (α : ℝ) * dist z w ^ (α : ℝ)) ≤ K * dist z w ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hda hsa) K.coe_nonneg
      rw [Real.dist_eq, hK', hFdef]
      simp only
      rw [← mul_sub, abs_mul, abs_of_nonneg hcd, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hcd
  have hMA : IsMongeAmpereMeasure G V
      (MeasureTheory.volume.withDensity fun x => ENNReal.ofReal (F x)) :=
    (isMongeAmpereMeasure_withDensity_iff hGo hGc hVsc.convexOn hV2 hFc
      fun z hz => hlam'.le.trans (hFb z hz).1).2 fun z hz => by
        rw [hess z hz, Matrix.det_smul, Fintype.card_fin, hdet _ hz.1]
  have hVc : ContinuousOn V (closure G) :=
    (continuousOn_normalizedFn hu2.continuousOn y h y A).mono
      (closure_preimage_section_subset hcl y hA)
  have hV0 : ∀ z ∈ frontier G, V z = 0 := fun z hz =>
    normalizedFn_eq_zero_of_mem_frontier hΩo hu2.continuousOn hcl hA hz
  obtain ⟨-, hbd, hhol⟩ := hC₀ G V F hGo hGc hB1 hBD hVsc hVc hV0 hFb hFH hMA
  have hdist : ∀ z : E d, ‖z‖ < 1 / 2 → z ∈ G ∧ 1 / 4 < infDist z (frontier G) :=
    fun z hz => mem_and_lt_infDist_frontier (by omega) hGo hB1 hBD hz
  -- rescaling back to `u`
  have hpt := fun z (hz : ‖z - y‖ < s / 2) => rescale_mem hs hz
  have hu2' : ∀ z : E d, ‖z - y‖ < s / 2 →
      fderiv ℝ (fderiv ℝ u) z = c⁻¹ • fderiv ℝ (fderiv ℝ V) (s⁻¹ • (z - y)) := by
    intro z hz
    obtain ⟨hz', hzy⟩ := hpt z hz
    rw [hD2 _ (hdist _ hz').1, hzy, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hyy : ‖y - y‖ < s / 2 := by rw [sub_self, norm_zero]; positivity
  refine ⟨?_, fun z _ _ hyz => ?_⟩
  · rw [hu2' y hyy, sub_self, smul_zero]
    have h0 : ‖(0 : E d)‖ < 1 / 2 := by simp
    have := hbd 0 (hdist 0 h0).1 (hdist 0 h0).2
    rw [norm_iteratedFDeriv_two] at this
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
    calc c⁻¹ * ‖fderiv ℝ (fderiv ℝ V) 0‖ ≤ c⁻¹ * C₀ :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.2 hc.le)
      _ ≤ c⁻¹ * C₀ * s⁻¹ ^ (α : ℝ) := le_mul_of_one_le_right (by positivity) hsα
  · have hzy : ‖z - y‖ < s / 2 := by rwa [← norm_neg, neg_sub]
    obtain ⟨hw, -⟩ := hpt z hzy
    obtain ⟨hw0, -⟩ := hpt y hyy
    have h := hhol.dist_le (hdist _ hw0) (hdist _ hw)
    rw [dist_eq_norm, norm_iteratedFDeriv_two_sub] at h
    have hsub : fderiv ℝ (fderiv ℝ u) y - fderiv ℝ (fderiv ℝ u) z =
        c⁻¹ • (fderiv ℝ (fderiv ℝ V) (s⁻¹ • (y - y)) -
          fderiv ℝ (fderiv ℝ V) (s⁻¹ • (z - y))) := by
      rw [hu2' y hyy, hu2' z hzy]
      exact (smul_sub c⁻¹ _ _).symm
    rw [hsub]
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_of_nonneg (inv_nonneg.2 hc.le)]
    have hzz : dist (s⁻¹ • (y - y)) (s⁻¹ • (z - y)) = s⁻¹ * ‖y - z‖ := by
      rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    rw [hzz, Real.mul_rpow (inv_nonneg.2 hs.le) (norm_nonneg _)] at h
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.2 hc.le)).trans_eq (by ring)

end MongeAmpere.GlobalRegularity

end
