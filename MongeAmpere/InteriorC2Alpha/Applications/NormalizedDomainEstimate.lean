/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.InteriorC2Alpha.Applications.ViscosityOfAlexandrov

/-!
# Caffarelli's interior `C^{2,γ}` estimate for `n ≥ 2`: the transported estimate

`InteriorC2Alpha.core`: for `n ≥ 2` and a `D`-normalized domain `G`, an Alexandrov solution of
`det D²V = F` (`λ ≤ F ≤ Λ`, `‖F‖_{C^γ(G)} ≤ K`, `V = 0` on `∂G`) is `C²` at each point at distance
`> ϱ` from `∂G`, and between two such points `‖D²V‖ ≤ C`, `‖D²V(x) - D²V(y)‖ ≤ C |x - y|^γ`, with
`C = C(n, λ, Λ, γ, D, ϱ, K)`. See `InteriorC2Alpha/Applications/ViscosityOfAlexandrov.lean` for the
steps.
-/

public section

open MeasureTheory Set Metric
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace MongeAmpere.InteriorC2Alpha

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

theorem core [NeZero n] (hn : 2 ≤ n) {lam Λ D ϱ : ℝ} {γ K : ℝ≥0}
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hγ : γ ∈ Ioo (0 : ℝ≥0) 1) (hϱ : 0 < ϱ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : Set (E n)) (V F : (E n) → ℝ),
      IsOpen G → Convex ℝ G → ball 0 1 ⊆ G → G ⊆ ball 0 D →
      ConvexOn ℝ G V → ContinuousOn V (closure G) → (∀ x ∈ frontier G, V x = 0) →
      (∀ x ∈ G, lam ≤ F x ∧ F x ≤ Λ) → HolderNormLE 0 γ G F K →
      IsMongeAmpereMeasure G V (volume.withDensity fun x => ENNReal.ofReal (F x)) →
      ∀ x ∈ G, ϱ < infDist x (frontier G) → ∀ y ∈ G, ϱ < infDist y (frontier G) →
        ContDiffAt ℝ 2 V x ∧ ‖fderiv ℝ (fderiv ℝ V) x‖ ≤ C ∧
        ‖fderiv ℝ (fderiv ℝ V) x - fderiv ℝ (fderiv ℝ V) y‖ ≤ C * dist x y ^ (γ : ℝ) := by
  have hγ0 : (0 : ℝ) < γ := by exact_mod_cast hγ.1
  have hγ1 : (γ : ℝ) < 1 := by exact_mod_cast hγ.2
  set a : ℝ := 4 * n with ha
  set e : ℝ := 4 * max D 1 with he
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ha1 : 1 ≤ a := by rw [ha]; linarith
  have he1 : 1 ≤ e := by rw [he]; linarith [le_max_right D 1]
  set q : ℝ := n.factorial * e ^ n with hq
  set dU : ℝ := n.factorial * a ^ n with hdU
  have hq0 : 0 < q := by positivity
  have hdU0 : 0 < dU := by positivity
  set ρ : ℝ := min (ϱ / e) (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by norm_num)
  obtain ⟨C', hC'⟩ := MongeAmpere.exists_hasC2AlphaBound_of_holder_density hn hγ0 hγ1
    (lam₁ := lam / dU ^ 2) (lam₂ := Λ * q ^ 2) (F := q ^ 2 * K * e) (by positivity) hρ0
    (min_le_right _ _)
  refine ⟨a ^ 3 * max C' 0, by positivity, ?_⟩
  intro G V F hG hGc hB1 hBD hV hVc hV0 hFb hFh hMA x hx hxϱ y hy hyϱ
  -- viscosity form and extension of the density
  have hFc : ContinuousOn F G := (Compat.holderNormLE_zero_iff.1 hFh).1
  obtain ⟨hGE, hLE⟩ := detHessianFun_of_isMongeAmpereMeasure hG hV hFc
    (fun z hz => hlam.trans_le (hFb z hz).1) hMA
  obtain ⟨Fb, hFFb, hFbb, hFbh⟩ := exists_clamped_extension hγ hlamΛ hFh hFb
  have hGE' := detHessianGEFun_congr hGE hFFb
  have hLE' := detHessianLEFun_congr hLE hFFb
  -- John normalization
  have hGne : G.Nonempty := ⟨0, hB1 (mem_ball_self one_pos)⟩
  have hGb : Bornology.IsBounded G := isBounded_ball.subset hBD
  obtain ⟨A, b, hdet, hin, hout⟩ :=
    MongeAmpere.exists_normalization_of_isOpen hG hGc hGb hGne
  have hTh : IsHomeomorph fun x => A x + b := isHomeomorph_affine A b
  have hGEt := MongeAmpere.detHessianGEFun_affine_image hGE' A b 0 0 one_pos
  have hLEt := MongeAmpere.detHessianLEFun_affine_image hLE' A b 0 0 one_pos
  simp only [one_mul, one_pow, inner_zero_left, add_zero] at hGEt hLEt
  -- distortion bounds
  have hballA : ∀ v : E n, ‖v‖ < 1 → ‖(A : (E n) →L[ℝ] (E n)) v‖ < 2 * n := by
    intro v hv
    have h1 : A v + b ∈ ball (0 : E n) n := hout ⟨v, hB1 (by simpa using hv), rfl⟩
    have h0 : A 0 + b ∈ ball (0 : E n) n := hout ⟨0, hB1 (mem_ball_self one_pos), rfl⟩
    rw [mem_ball_zero_iff] at h1 h0
    have e1 : (A : (E n) →L[ℝ] (E n)) v = (A v + b) - (A 0 + b) := by simp
    rw [e1]
    calc ‖(A v + b) - (A 0 + b)‖ ≤ ‖A v + b‖ + ‖A 0 + b‖ := norm_sub_le _ _
      _ < n + n := add_lt_add h1 h0
      _ = 2 * n := by ring
  have hAn : ‖(A : (E n) →L[ℝ] (E n))‖ ≤ a :=
    (norm_le_two_mul_of_ball _ (by positivity) hballA).trans (by rw [ha]; linarith)
  have hpre : ∀ w ∈ ball (0 : E n) 1, A.symm (w - b) ∈ G := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hin hw
    simpa using hz
  have hballinv : ∀ w : E n, ‖w‖ < 1 → ‖(A.symm : (E n) →L[ℝ] (E n)) w‖ < 2 * max D 1 := by
    intro w hw
    have h1 := hBD (hpre w (by simpa using hw))
    have h0 := hBD (hpre 0 (mem_ball_self one_pos))
    rw [mem_ball_zero_iff] at h1 h0
    have e1 : (A.symm : (E n) →L[ℝ] (E n)) w = A.symm (w - b) - A.symm (0 - b) := by
      simp only [ContinuousLinearEquiv.coe_coe, map_sub, map_zero]
      abel
    rw [e1]
    calc ‖A.symm (w - b) - A.symm (0 - b)‖ ≤ ‖A.symm (w - b)‖ + ‖A.symm (0 - b)‖ :=
          norm_sub_le _ _
      _ < D + D := add_lt_add h1 h0
      _ ≤ 2 * max D 1 := by linarith [le_max_left D 1]
  have hAin : ‖(A.symm : (E n) →L[ℝ] (E n))‖ ≤ e :=
    (norm_le_two_mul_of_ball _ (by positivity) hballinv).trans (by rw [he]; linarith)
  have hdetle : (A : (E n) →L[ℝ] (E n)).det ≤ dU :=
    (le_abs_self _).trans ((abs_det_le _).trans (by
      rw [hdU]; gcongr))
  have hdetinv : (A.symm : (E n) →L[ℝ] (E n)).det ≤ q :=
    (le_abs_self _).trans ((abs_det_le _).trans (by
      rw [hq]; gcongr))
  have hsymm : (A.symm : (E n) →L[ℝ] (E n)).det = ((A : (E n) →L[ℝ] (E n)).det)⁻¹ :=
    LinearEquiv.det_coe_symm A.toLinearEquiv
  set δ := (A : (E n) →L[ℝ] (E n)).det with hδ
  have hδq : δ⁻¹ ≤ q := hsymm ▸ hdetinv
  have hδ2 : (δ ^ 2)⁻¹ ≤ q ^ 2 := by
    rw [← inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.2 hdet.le) hδq 2
  have hδ2' : 1 / dU ^ 2 ≤ (δ ^ 2)⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hdet.le hdetle 2)
  -- the transported data
  have hFbc : Continuous Fb := by
    have hH : HolderWith K γ Fb := by
      rw [← holderOnWith_univ]
      exact Compat.holderOnWith_of_dist_le fun x _ y _ => by
        rw [Real.dist_eq]; exact hFbh x y
    exact hH.continuous hγ.1
  have hsymmc : Continuous fun X : E n => A.symm (X - b) := by fun_prop
  have hfc : Continuous fun X : E n => (δ ^ 2)⁻¹ * Fb (A.symm (X - b)) :=
    continuous_const.mul (hFbc.comp hsymmc)
  have hfb : ∀ X : E n, lam / dU ^ 2 ≤ (δ ^ 2)⁻¹ * Fb (A.symm (X - b)) ∧
      (δ ^ 2)⁻¹ * Fb (A.symm (X - b)) ≤ Λ * q ^ 2 := fun X => by
    obtain ⟨h1, h2⟩ := hFbb (A.symm (X - b))
    refine ⟨?_, ?_⟩
    · calc lam / dU ^ 2 = 1 / dU ^ 2 * lam := by ring
        _ ≤ (δ ^ 2)⁻¹ * Fb (A.symm (X - b)) :=
          mul_le_mul hδ2' h1 hlam.le (by positivity)
    · calc (δ ^ 2)⁻¹ * Fb (A.symm (X - b)) ≤ q ^ 2 * Λ :=
          mul_le_mul hδ2 h2 (hlam.le.trans h1) (by positivity)
        _ = Λ * q ^ 2 := by ring
  have hfh : ∀ X Y : E n, |(δ ^ 2)⁻¹ * Fb (A.symm (X - b)) - (δ ^ 2)⁻¹ * Fb (A.symm (Y - b))|
      ≤ q ^ 2 * K * e * dist X Y ^ (γ : ℝ) := fun X Y => by
    have hd : dist (A.symm (X - b)) (A.symm (Y - b)) ≤ e * dist X Y := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right]
      have := (A.symm : (E n) →L[ℝ] (E n)).le_opNorm (X - Y)
      rw [ContinuousLinearEquiv.coe_coe] at this
      exact this.trans (mul_le_mul_of_nonneg_right hAin (norm_nonneg _))
    have h2 := rpow_dist_le he1 hγ0 hγ1.le hd
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    calc (δ ^ 2)⁻¹ * |Fb (A.symm (X - b)) - Fb (A.symm (Y - b))|
        ≤ q ^ 2 * (K * (e * dist X Y ^ (γ : ℝ))) :=
          mul_le_mul hδ2 ((hFbh _ _).trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg))
            (abs_nonneg _) (by positivity)
      _ = q ^ 2 * K * e * dist X Y ^ (γ : ℝ) := by ring
  have hWc : ContinuousOn (fun X => V (A.symm (X - b))) (closure ((fun x => A x + b) '' G)) := by
    rw [← hTh.image_closure]
    refine hVc.comp hsymmc.continuousOn ?_
    rintro _ ⟨z, hz, rfl⟩
    simpa using hz
  have hWconv : ConvexOn ℝ ((fun x => A x + b) '' G) fun X => V (A.symm (X - b)) :=
    convexOn_comp_affine hV (convex_affine_image A b hGc) A b (by
      rintro _ ⟨z, hz, rfl⟩
      simpa using hz)
  have hW0 : ∀ X ∈ frontier ((fun x => A x + b) '' G), V (A.symm (X - b)) = 0 := by
    rw [← hTh.image_frontier]
    rintro _ ⟨z, hz, rfl⟩
    simpa using hV0 z hz
  have hB := hC' ((fun x => A x + b) '' G) (fun X => (δ ^ 2)⁻¹ * Fb (A.symm (X - b)))
    (fun X => V (A.symm (X - b))) (hTh.isOpenMap _ hG) (convex_affine_image A b hGc) hin hout
    hfc.continuousOn (fun X _ => hfb X) (fun X _ Y _ => hfh X Y) hWc hWconv hGEt hLEt hW0
  -- pull back
  set W : (E n) → ℝ := fun X => V (A.symm (X - b)) with hW
  have hVW : V = fun x => W (A x + b) := funext fun x => by simp [hW]
  have hfrne : (frontier G).Nonempty :=
    nonempty_frontier_iff.2 ⟨hGne, fun h => NormedSpace.unbounded_univ ℝ (E n) (h ▸ hGb)⟩
  have hmem : ∀ z ∈ G, ϱ < infDist z (frontier G) →
      A z + b ∈ {X | X ∈ (fun x => A x + b) '' G ∧
        ρ < infDist X (frontier ((fun x => A x + b) '' G))} := by
    intro z hz hzϱ
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rw [← hTh.image_frontier]
    have hlow : infDist z (frontier G) / e ≤
        infDist (A z + b) ((fun x => A x + b) '' frontier G) := by
      refine (le_infDist (hfrne.image _)).2 ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [div_le_iff₀ (by positivity)]
      calc infDist z (frontier G) ≤ dist z w := infDist_le_dist_of_mem hw
        _ = ‖z - w‖ := dist_eq_norm _ _
        _ ≤ ‖(A.symm : (E n) →L[ℝ] (E n))‖ * ‖A z - A w‖ := norm_sub_le_mul_norm_map_sub A z w
        _ ≤ e * ‖A z - A w‖ := mul_le_mul_of_nonneg_right hAin (norm_nonneg _)
        _ = dist (A z + b) (A w + b) * e := by
          rw [dist_eq_norm, add_sub_add_right_eq_sub, mul_comm]
    calc ρ ≤ ϱ / e := min_le_left _ _
      _ < infDist z (frontier G) / e := div_lt_div_of_pos_right hzϱ (by positivity)
      _ ≤ _ := hlow
  obtain ⟨hBo, hBc, hBb⟩ := hB
  have hcaW : ∀ z ∈ G, ϱ < infDist z (frontier G) → ContDiffAt ℝ 2 W (A z + b) :=
    fun z hz hzϱ => hBc.contDiffAt (hBo.mem_nhds (hmem z hz hzϱ))
  have hdW : ∀ z ∈ G, ϱ < infDist z (frontier G) →
      DifferentiableAt ℝ (fderiv ℝ W) (A z + b) := fun z hz hzϱ =>
    ((hcaW z hz hzϱ).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  obtain ⟨-, -, k2, k3⟩ := hBb _ (hmem x hx hxϱ) _ (hmem y hy hyϱ)
  have hC0 : 0 ≤ max C' 0 := le_max_right _ _
  have hTc : ContDiffAt ℝ 2 (fun x : E n => A x + b) x :=
    (A.contDiff.add contDiff_const).contDiffAt
  rw [hVW]
  refine ⟨(hcaW x hx hxϱ).comp (f := fun x : E n => A x + b) x hTc, ?_, ?_⟩
  · calc _ ≤ ‖(A : (E n) →L[ℝ] (E n))‖ ^ 2 * ‖fderiv ℝ (fderiv ℝ W) (A x + b)‖ :=
          norm_fderiv_fderiv_comp_affine_le A b W (hdW x hx hxϱ)
      _ ≤ a ^ 2 * max C' 0 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hAn 2)
          (k2.trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
      _ ≤ a ^ 3 * max C' 0 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha1 (by norm_num)) hC0
  · have hdT : dist (A x + b) (A y + b) ^ (γ : ℝ) ≤ a * dist x y ^ (γ : ℝ) := by
      have h1 : dist (A x + b) (A y + b) ≤ a * dist x y := by
        rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub]
        have := (A : (E n) →L[ℝ] (E n)).le_opNorm (x - y)
        rw [ContinuousLinearEquiv.coe_coe] at this
        exact this.trans (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
      exact rpow_dist_le ha1 hγ0 hγ1.le h1
    calc _ ≤ ‖(A : (E n) →L[ℝ] (E n))‖ ^ 2 *
          ‖fderiv ℝ (fderiv ℝ W) (A x + b) - fderiv ℝ (fderiv ℝ W) (A y + b)‖ :=
          norm_fderiv_fderiv_comp_affine_sub_le A b W (hdW x hx hxϱ) (hdW y hy hyϱ)
      _ ≤ a ^ 2 * (max C' 0 * (a * dist x y ^ (γ : ℝ))) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hAn 2)
            (k3.trans (mul_le_mul (le_max_left _ _) hdT (Real.rpow_nonneg dist_nonneg _) hC0))
            (norm_nonneg _) (by positivity)
      _ = a ^ 3 * max C' 0 * dist x y ^ (γ : ℝ) := by ring

end MongeAmpere.InteriorC2Alpha

end
