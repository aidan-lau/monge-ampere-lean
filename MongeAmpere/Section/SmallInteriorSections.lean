/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.JohnMapCovariance
public import MongeAmpere.Compat.Viscosity
public import MongeAmpere.Viscosity.StrictComparison
public import MongeAmpere.Dirichlet.Alexandrov.Uniqueness
public import MongeAmpere.Statements.StrictConvexity.ExistsForallDiamSectionLe

/-!
# Uniform smallness of interior sections on normalized domains

Let `B₁ ⊆ G ⊆ B_D` be open and convex and `V` convex and `C²` on `G`, continuous on `Ḡ`, `V = 0` on
`∂G`, `λ ≤ det D²V ≤ Λ`.

* `le_neg_of_mem_ball_half` (barrier): `V(X₀) ≤ -δ₀` on `B_{1/2}`, with
  `δ₀ = ((2^{-d})² λ)^{1/d} / 2`: the library's Lemma 2A
  (`MongeAmpere.le_neg_rpow_div_two_of_detHessianGE_ball`) applied to `z ↦ V(X₀ + z/2)`, which has
  `det D² ≥ 4^{-d} λ` on `B₁`;
* `exists_section_subset_closedBall`: there is `t_g ∈ (0, 1]`, depending only on `d, λ, Λ, D`,
  such that for `x ∈ B_{1/2}` and `0 < t ≤ t_g`, `S_t(V, x) ⊆ B̄_{1/4}(x)` and
  `S̄_t(V, x) ⊆ G`. This is the library's Corollary 2(b)
  (`MongeAmpere.exists_forall_diam_section_le`) with zero boundary data (`Γ(0) ≥ 0`, modulus
  `ω = 0`), `δ = δ₀` and `η = 1/4`.
-/

public section

open Set Metric
open scoped InnerProductSpace Gradient

namespace MongeAmpere.NormalizedDomain

open MongeAmpere.SectionGeometry MongeAmpere.Compat

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

/-- The barrier constant `δ₀ = ((2^{-d})² λ)^{1/d} / 2`. -/
@[expose] noncomputable def barrierConst (d : ℕ) (lam : ℝ) : ℝ :=
  (((1 / 2 : ℝ) ^ d) ^ 2 * lam) ^ (1 / (d : ℝ)) / 2

theorem barrierConst_pos (d : ℕ) {lam : ℝ} (hlam : 0 < lam) : 0 < barrierConst d lam := by
  unfold barrierConst
  positivity

/-- **Barrier (N2)**: on `B_{1/2}`, `V ≤ -δ₀` with `δ₀ = barrierConst d λ`. -/
theorem le_neg_of_mem_ball_half (hd : 0 < d) {lam : ℝ} (hlam : 0 < lam) {G : Set E} {V : E → ℝ}
    (hB : ball 0 1 ⊆ G) (hGb : Bornology.IsBounded G) (hV : ConvexOn ℝ G V)
    (hV2 : ContDiffOn ℝ 2 V G) (hVc : ContinuousOn V (closure G))
    (hfr : ∀ y ∈ frontier G, V y = 0) (hdet : ∀ y ∈ G, lam ≤ (hessianMatrix V y).det)
    {X₀ : E} (hX₀ : X₀ ∈ ball (0 : E) (1 / 2)) : V X₀ ≤ -barrierConst d lam := by
  have : NeZero d := ⟨hd.ne'⟩
  set A : Mat := (1 / 2 : ℝ) • (1 : Mat) with hAdef
  have hAapp : ∀ z, johnMap X₀ A z = X₀ + (1 / 2 : ℝ) • z := fun z => by
    simp [hAdef, johnMap_apply]
  have hX₀n : ‖X₀‖ < 1 / 2 := mem_ball_zero_iff.1 hX₀
  have hsubG : ∀ z ∈ closedBall (0 : E) 1, johnMap X₀ A z ∈ G := by
    intro z hz
    refine hB (mem_ball_zero_iff.2 ?_)
    have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    rw [hAapp]
    calc ‖X₀ + (1 / 2 : ℝ) • z‖ ≤ ‖X₀‖ + ‖(1 / 2 : ℝ) • z‖ := norm_add_le _ _
      _ = ‖X₀‖ + 1 / 2 * ‖z‖ := by rw [norm_smul]; norm_num
      _ < 1 := by linarith
  have hnonpos : ∀ y ∈ G, V y ≤ 0 := fun y hy =>
    MongeAmpere.nonpos_of_frontier_eq_zero hGb hVc hV hfr y (subset_closure hy)
  have hAs : A.IsSymm := Matrix.isSymm_one.smul _
  have hAdet : A.det = (1 / 2 : ℝ) ^ d := by simp [hAdef]
  have hA : A.det ≠ 0 := by rw [hAdet]; positivity
  set w : E → ℝ := fun z => V (johnMap X₀ A z) with hwdef
  have hballsub : ball (0 : E) 1 ⊆ johnMap X₀ A ⁻¹' G := fun z hz =>
    hsubG z (ball_subset_closedBall hz)
  have hwconv : ConvexOn ℝ (ball (0 : E) 1) w :=
    (hV.comp_affineMap (johnMap X₀ A)).subset hballsub (convex_ball 0 1)
  have hw2 : ContDiffOn ℝ 2 w (ball (0 : E) 1) := (contDiffOn_comp_johnMap hV2 X₀ A).mono hballsub
  have hwdet : ∀ z ∈ ball (0 : E) 1, ((1 / 2 : ℝ) ^ d) ^ 2 * lam ≤ (hessianMatrix w z).det := by
    intro z hz
    rw [hwdef, hessianMatrix_comp_johnMap hAs hA X₀ V z, Matrix.det_mul, Matrix.det_mul, hAdet]
    have h := hdet _ (hballsub hz)
    have hp : 0 ≤ ((1 / 2 : ℝ) ^ d) ^ 2 := by positivity
    nlinarith
  have hGE := detHessianGE_of_le_det_hessianMatrix isOpen_ball (convex_ball 0 1) hwconv hw2
    (by positivity) hwdet
  have hwc : ContinuousOn w (closedBall (0 : E) 1) :=
    hV2.continuousOn.comp (continuous_johnMap X₀ A).continuousOn hsubG
  have hbd : ∀ z ∈ sphere (0 : E) 1, w z ≤ 0 := fun z hz =>
    hnonpos _ (hsubG z (sphere_subset_closedBall hz))
  have key := MongeAmpere.le_neg_rpow_div_two_of_detHessianGE_ball (by positivity) hwc hbd hGE
  have hw0 : w 0 = V X₀ := by simp [hwdef, hAapp]
  rw [hw0] at key
  unfold barrierConst
  linarith

/-- **N2: uniform smallness of interior sections.** There is `t_g ∈ (0, 1]`, depending only on
`d, λ, Λ, D`, such that on every normalized configuration, for `x ∈ B_{1/2}` and
`0 < t ≤ t_g`, `S_t(V, x) ⊆ B̄_{1/4}(x)` and `S̄_t(V, x) ⊆ G`. -/
theorem exists_section_subset_closedBall (hd : 0 < d) {lam Λ D : ℝ} (hlam : 0 < lam)
    (hlamΛ : lam ≤ Λ) :
    ∃ t_g : ℝ, t_g ∈ Ioc 0 1 ∧
      ∀ (G : Set E) (V : E → ℝ),
        IsOpen G → Convex ℝ G → ball 0 1 ⊆ G → G ⊆ ball 0 D →
        ConvexOn ℝ G V → ContDiffOn ℝ 2 V G → ContinuousOn V (closure G) →
        (∀ y ∈ frontier G, V y = 0) →
        (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
        ∀ x ∈ ball (0 : E) (1 / 2), ∀ t : ℝ, 0 < t → t ≤ t_g →
          mongeAmpereSection G V x t ⊆ closedBall x (1 / 4) ∧
            closure (mongeAmpereSection G V x t) ⊆ G := by
  have : NeZero d := ⟨hd.ne'⟩
  have hΛ : 0 < Λ := hlam.trans_le hlamΛ
  obtain ⟨ρ₀, hρ₀, hcor⟩ := MongeAmpere.exists_forall_diam_section_le (n := d) (R := max D 1)
    (lam₁ := lam) (lam₂ := Λ) (δ := barrierConst d lam) (lt_max_of_lt_right one_pos) hlam hlamΛ
    (barrierConst_pos d hlam) (ω := fun _ => 0) monotoneOn_const (fun _ _ => le_rfl)
    (η := 1 / 4) (by norm_num)
  refine ⟨min 1 (ρ₀ / 2), ⟨by positivity, min_le_left _ _⟩,
    fun G V hGo hGc hB hGD hV hV2 hVc hfr hdet x hx t ht htg => ?_⟩
  have hGb : Bornology.IsBounded G := isBounded_ball.subset hGD
  have hxn : ‖x‖ < 1 / 2 := mem_ball_zero_iff.1 hx
  have hxG : x ∈ G := hB (mem_ball_zero_iff.2 (by linarith))
  have hVx : DifferentiableAt ℝ V x :=
    (hV2.differentiableOn (by norm_num)).differentiableAt (hGo.mem_nhds hxG)
  have hsupp : MongeAmpere.IsSupportingAt G V x (∇ V x) := fun y hy =>
    add_inner_gradient_le_of_convexOn hV hxG hy hVx
  have hGE := detHessianGE_of_le_det_hessianMatrix hGo hGc hV hV2 hlam fun y hy => (hdet y hy).1
  have hLE := detHessianLE_of_det_hessianMatrix_le hGo hGc hV hV2 hΛ fun y hy => (hdet y hy).2
  have hVle := le_neg_of_mem_ball_half hd hlam hB hGb hV hV2 hVc hfr (fun y hy => (hdet y hy).1) hx
  have henv : ((V x + barrierConst d lam : ℝ) : EReal) ≤
      MongeAmpere.convexEnvelope G (fun _ => 0) x := by
    have h0 : ((V x + barrierConst d lam : ℝ) : EReal) ≤ ((⟪(0 : E), x⟫_ℝ + 0 : ℝ) : EReal) := by
      exact_mod_cast (by simp only [inner_zero_left, add_zero]; linarith)
    refine h0.trans ?_
    exact le_iSup₂_of_le (f := fun (L : E × ℝ)
      (_ : ∀ z ∈ frontier G, ⟪L.1, z⟫_ℝ + L.2 ≤ (fun _ => (0 : ℝ)) z) =>
        ((⟪L.1, x⟫_ℝ + L.2 : ℝ) : EReal)) ((0 : E), (0 : ℝ)) (fun z _ => by simp) le_rfl
  have htρ : t < ρ₀ := by
    have := htg.trans (min_le_right _ _)
    linarith
  have hdiam := hcor G (fun _ => 0) V x (∇ V x) hGo ⟨x, hxG⟩ hGc
    (hGD.trans (ball_subset_ball (le_max_left _ _))) continuousOn_const
    (fun _ _ _ _ => by simp) hVc hV hGE hLE (fun y hy => hfr y hy) hxG henv hsupp t ⟨ht, htρ⟩
  set T := {y ∈ closure G | V y ≤ V x + ⟪∇ V x, y - x⟫_ℝ + t} with hTdef
  have hTb : Bornology.IsBounded T := hGb.closure.subset fun y hy => hy.1
  have hxT : x ∈ T := ⟨subset_closure hxG, by simp only [sub_self, inner_zero_right]; linarith⟩
  have hST : mongeAmpereSection G V x t ⊆ T := fun y hy =>
    ⟨subset_closure hy.1, by rw [← fderiv_apply_eq_inner_gradient]; exact hy.2.le⟩
  have hball : mongeAmpereSection G V x t ⊆ closedBall x (1 / 4) := fun y hy =>
    mem_closedBall.2 ((dist_le_diam_of_mem hTb (hST hy) hxT).trans hdiam)
  refine ⟨hball, (closure_minimal hball isClosed_closedBall).trans fun y hy => hB ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hy
  rw [mem_ball_zero_iff]
  calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
    _ < 1 := by linarith

end MongeAmpere.NormalizedDomain

end
