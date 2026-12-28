/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.LinearizedHarnack.BarrierCalculus
public import MongeAmpere.LinearizedHarnack.AuxiliarySolution
public import MongeAmpere.Dirichlet.Classical.WeakMaximumPrinciple
public import MongeAmpere.Compat.Convexity

/-!
# The doubling estimate in a normalized domain

[Le] (N. Q. Le, arXiv:1603.04763) Lemma 4.2, proof p. 13–15, in hypothesis form. Setting: `G`
open, `G ⊆ B_R`, `w` convex `C²` on `G` with `D²w > 0`, a point `z₀ ∈ G` with `w z₀ ≤ 0`
(in [Le]: `u ≥ 0`, `u(0) = 0`, `S_t = {u < t}`), levels `0 < α < β < s ≤ 1` and a depth `δ > 0`
with `{w < s} ⊆ G_δ = {δ ≤ dist(·, Gᶜ)}`. Write `η = (s - β)/2`.

* `le_of_barrier` (no premises): given the auxiliary function `h` (convex `C²`, `-η ≤ h ≤ 0`,
  `2R |Dh| ≤ α/2` on `G_δ`, `det D²h ≥ det D²w` on the bad set `{ε tr D²w ≥ 1} ∩ G_δ`) and `m`
  with `2d ≤ (m + 1) ε (α/(4R))²`, every `v ∈ C²(G)`, `v ≥ 0`, with `L_w v ≤ 0` on `{w < s}` and
  `v ≥ 1` on `{w < α}` satisfies `v ≥ (α/(β + η))^m - (α/s)^m` on `{w < β}`. Proof: the barrier
  `w̃ = α^m Ṽ^{-m}`, `Ṽ = w - h`, is a subsolution on `{w < s} \ cl{w < α}` (`le_barrier_bracket`)
  and the weak maximum principle `le_of_forall_frontier_le_of_ellipticOp` compares `w̃ - v`
  with `(α/s)^m`.
* `exists_doubling_normalized` (conditional on `exists_abs_pow_le_volume_subdifferentialImage`,
  `existsUnique_dirichlet_isMongeAmpereMeasure`,
  `contactSet_eq_singleton_or_exposedPoints_eq_empty`,
  `exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure`, verbatim): on a normalized `B₁ ⊆ G ⊆ B_R`
  with `λ ≤ det D²w ≤ Λ`, `|Dw| ≤ M` on `G_{δ/2}`, there is `c = c(d, R, δ, M, λ, Λ, α, β, s) > 0`
  with `v ≥ 1` on `{w < α}` ⇒ `v ≥ c` on `{w < β}`. The auxiliary function is
  `exists_auxiliary_solution` (`LinearizedHarnack/AuxiliarySolution.lean`) with `κ = Λ` and `ε`
  small.

Deviations from [Le]: `α < β < s` are free (in [Le]: `S_α`, `S₁`, `S₂` inside `S₄`); `h` has
density level `κ = Λ` instead of `2ⁿΛ` (only `det D²h ≥ det D²w` on the bad set is needed); the bad
set is defined by `ε tr D²w ≥ 1` (as in `LinearizedHarnack/HessianBadSet.lean`); `v` is `C²` instead
of `W^{2,n}_loc`.
-/

public section

open Matrix Set Metric Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace MongeAmpere.LinearizedHarnack

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `K V^{-m}` is `C²` where `V` is `C²` and nonzero. -/
theorem contDiffAt_mul_zpow {V : E → ℝ} {x : E} (hV : ContDiffAt ℝ 2 V x) (hVx : V x ≠ 0)
    (K : ℝ) (m : ℕ) : ContDiffAt ℝ 2 (fun y => K * V y ^ (-(m : ℤ))) x := by
  have h : (fun y => K * V y ^ (-(m : ℤ))) = fun y => K * (V y ^ m)⁻¹ := by
    funext y; rw [_root_.zpow_neg, zpow_natCast]
  rw [h]
  exact contDiffAt_const.mul ((hV.pow m).inv (pow_ne_zero m hVx))

/-- `α^m V^{-m} = (α/V)^m`. -/
theorem pow_mul_zpow_neg (α V : ℝ) (m : ℕ) : α ^ m * V ^ (-(m : ℤ)) = (α / V) ^ m := by
  rw [_root_.zpow_neg, zpow_natCast, div_pow, div_eq_mul_inv]

/-- **The barrier comparison** of [Le] Lemma 4.2 (no premises; see the module docstring). -/
theorem le_of_barrier (hd : 1 ≤ d) {G : Set E} (hGo : IsOpen G) {R : ℝ} (hGR : G ⊆ ball 0 R)
    {w h v : E → ℝ} (hw2 : ContDiffOn ℝ 2 w G) (hwc : ConvexOn ℝ G w)
    (hwpd : ∀ x ∈ G, (hessianMatrix w x).PosDef) {z₀ : E} (hz₀ : z₀ ∈ G) (hwz₀ : w z₀ ≤ 0)
    {α β s δ ε : ℝ} (hα : 0 < α) (hαβ : α < β) (hβs : β < s) (hs1 : s ≤ 1) (hδ : 0 < δ)
    (hε : 0 < ε) (hdepth : ∀ x ∈ G, w x < s → δ ≤ infDist x Gᶜ)
    (hh2 : ContDiffOn ℝ 2 h G) (hhc : ConvexOn ℝ G h)
    (hhb : ∀ x ∈ G, -((s - β) / 2) ≤ h x ∧ h x ≤ 0)
    (hDh : ∀ x, δ ≤ infDist x Gᶜ → ‖fderiv ℝ h x‖ * (2 * R) ≤ α / 2)
    (hbad : ∀ x, δ ≤ infDist x Gᶜ → 1 ≤ ε * (hessianMatrix w x).trace →
      (hessianMatrix w x).det ≤ (hessianMatrix h x).det)
    {m : ℕ} (hm : 2 * d ≤ (m + 1) * ε * (α / (4 * R)) ^ 2)
    (hv2 : ContDiffOn ℝ 2 v G) (hv0 : ∀ x ∈ G, 0 ≤ v x)
    (hLv : ∀ x ∈ G, w x < s →
      ∑ i, ∑ j, (hessianMatrix w x).adjugateᵀ i j * hessianMatrix v x i j ≤ 0)
    (hv1 : ∀ x ∈ G, w x < α → 1 ≤ v x) :
    ∀ x ∈ G, w x < β → (α / (β + (s - β) / 2)) ^ m - (α / s) ^ m ≤ v x := by
  have hR : 0 < R := by
    have := hGR hz₀
    rw [mem_ball_zero_iff] at this
    linarith [norm_nonneg z₀]
  set η := (s - β) / 2 with hη
  set S : ℝ → Set E := fun r => {x | x ∈ G ∧ w x < r} with hS
  have hwcont : ContinuousOn w G := hw2.continuousOn
  have hvcont : ContinuousOn v G := hv2.continuousOn
  have hSo : ∀ r, IsOpen (S r) := fun r => hwcont.isOpen_inter_preimage hGo isOpen_Iio
  -- the closed depth region contains `cl S_s`
  set Gδ : Set E := {x | δ ≤ infDist x Gᶜ} with hGδ
  have hGδc : IsClosed Gδ := isClosed_le continuous_const (continuous_infDist_pt _)
  have hGδG : Gδ ⊆ G := fun x hx => mem_of_le_infDist_compl hδ hx
  have hSsG : closure (S s) ⊆ Gδ := closure_minimal (fun x hx => hdepth x hx.1 hx.2) hGδc
  have hclG : closure (S s) ⊆ G := hSsG.trans hGδG
  -- the comparison domain `D = S_s \ cl S_α`
  set D : Set E := S s \ closure (S α) with hD
  have hDo : IsOpen D := (hSo s).sdiff isClosed_closure
  have hDb : Bornology.IsBounded D :=
    isBounded_ball.subset (fun x hx => hGR hx.1.1)
  have hclD : closure D ⊆ closure (S s) := closure_mono sdiff_subset
  have hDG : closure D ⊆ G := hclD.trans hclG
  -- `w ≥ α` on `cl D`
  have hwD : ∀ x ∈ closure D, α ≤ w x := by
    refine le_on_closure (fun x hx => ?_) continuousOn_const (hwcont.mono hDG)
    by_contra hlt
    exact hx.2 (subset_closure ⟨hx.1.1, not_le.1 hlt⟩)
  -- `v ≥ 1` on `cl S_α`
  have hSαs : closure (S α) ⊆ closure (S s) :=
    closure_mono fun x hx => ⟨hx.1, hx.2.trans (hαβ.trans hβs)⟩
  have hv1cl : ∀ x ∈ closure (S α), 1 ≤ v x :=
    le_on_closure (fun x hx => hv1 x hx.1 hx.2) continuousOn_const
      (hvcont.mono (hSαs.trans hclG))
  -- `Ṽ = w - h`
  set V : E → ℝ := fun y => w y - h y with hVdef
  have hVlow : ∀ x ∈ G, w x ≤ V x := fun x hx => by
    simp only [hVdef]; linarith [(hhb x hx).2]
  have hVup : ∀ x ∈ G, V x ≤ w x + η := fun x hx => by
    simp only [hVdef]; linarith [(hhb x hx).1]
  have hV2 : ContDiffOn ℝ 2 V G := hw2.sub hh2
  have hVat : ∀ x ∈ G, ContDiffAt ℝ 2 V x := fun x hx => hV2.contDiffAt (hGo.mem_nhds hx)
  have hVpos : ∀ x ∈ closure D, 0 < V x := fun x hx =>
    hα.trans_le ((hwD x hx).trans (hVlow x (hDG hx)))
  -- the comparison function `f = α^m Ṽ^{-m} - v`
  set K : ℝ := α ^ m with hK
  set f : E → ℝ := fun y => 1 * (K * V y ^ (-(m : ℤ))) + (-1) * v y with hf
  have hfat : ∀ x ∈ closure D, ContDiffAt ℝ 2 f x := fun x hx =>
    (contDiffAt_const.mul (contDiffAt_mul_zpow (hVat x (hDG hx)) (hVpos x hx).ne' K m)).add
      (contDiffAt_const.mul (hv2.contDiffAt (hGo.mem_nhds (hDG hx))))
  have hfc : ContinuousOn f (closure D) := fun x hx => (hfat x hx).continuousAt.continuousWithinAt
  have hf2 : ContDiffOn ℝ 2 f D := fun x hx => (hfat x (subset_closure hx)).contDiffWithinAt
  -- ellipticity
  have ha : ∀ x ∈ D, ((hessianMatrix w x).adjugateᵀ).PosDef := fun x hx =>
    PosDef.transpose_iff.2 (PosDef.adjugate (hwpd x hx.1.1))
  -- the subsolution property `L f ≥ 0` on `D`
  have hLf : ∀ x ∈ D, 0 ≤ ∑ i, ∑ j, (hessianMatrix w x).adjugateᵀ i j * hessianMatrix f x i j := by
    intro x hx
    have hxG : x ∈ G := hx.1.1
    have hxD : x ∈ closure D := subset_closure hx
    have hxδ : δ ≤ infDist x Gᶜ := hdepth x hxG hx.1.2
    set B := hessianMatrix w x with hB
    set H := hessianMatrix h x with hH
    have hBpd : B.PosDef := hwpd x hxG
    have hHpsd : H.PosSemidef := Compat.posSemidef_hessianMatrix_of_convexOn hGo hhc hh2 hxG
    have hwat : ContDiffAt ℝ 2 w x := hw2.contDiffAt (hGo.mem_nhds hxG)
    have hhat : ContDiffAt ℝ 2 h x := hh2.contDiffAt (hGo.mem_nhds hxG)
    have hvat : ContDiffAt ℝ 2 v x := hv2.contDiffAt (hGo.mem_nhds hxG)
    have hVx := hVpos x hxD
    have hZat := contDiffAt_mul_zpow (hVat x hxG) hVx.ne' K m
    -- `D²f = D²(K Ṽ^{-m}) - D²v`, `D²Ṽ = B - H`
    have hfH : hessianMatrix f x = (1 : ℝ) • hessianMatrix (fun y => K * V y ^ (-(m : ℤ))) x +
        (-1 : ℝ) • hessianMatrix v x := hessianMatrix_lineComb hZat hvat 1 (-1)
    have hVH : hessianMatrix V x = B - H := by
      have := hessianMatrix_lineComb hwat hhat 1 (-1)
      simp only [one_mul, neg_one_mul, one_smul, neg_one_smul, ← sub_eq_add_neg] at this
      exact this
    have hsplit : ∑ i, ∑ j, B.adjugateᵀ i j * hessianMatrix f x i j =
        ∑ i, ∑ j, B.adjugateᵀ i j * hessianMatrix (fun y => K * V y ^ (-(m : ℤ))) x i j -
          ∑ i, ∑ j, B.adjugateᵀ i j * hessianMatrix v x i j := by
      rw [hfH, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsplit, sum_adjugate_mul_hessianMatrix_zpow B (hVat x hxG) hVx.ne' K m, hVH,
      Matrix.mul_sub, trace_sub, trace_adjugate_mul_self]
    have hLvx := hLv x hxG hx.1.2
    -- the gradient lower bound `|DṼ(x)| ≥ α/(4R)` ((4.23), (4.26))
    have hgrad : (α / (4 * R)) ^ 2 ≤ gradVec V x ⬝ᵥ gradVec V x := by
      have hwx : α ≤ w x := hwD x hxD
      have hsupp := SectionGeometry.add_fderiv_le_of_convexOn hwc hxG hz₀
        (hwat.differentiableAt (by norm_num))
      have hDV : fderiv ℝ V x = fderiv ℝ w x - fderiv ℝ h x :=
        fderiv_sub (hwat.differentiableAt (by norm_num)) (hhat.differentiableAt (by norm_num))
      have hnorm : ‖z₀ - x‖ ≤ 2 * R := by
        have h1 := hGR hxG
        have h2 := hGR hz₀
        rw [mem_ball_zero_iff] at h1 h2
        linarith [norm_sub_le z₀ x]
      have hhx : |fderiv ℝ h x (x - z₀)| ≤ α / 2 := by
        calc |fderiv ℝ h x (x - z₀)| ≤ ‖fderiv ℝ h x‖ * ‖x - z₀‖ := by
              rw [← Real.norm_eq_abs]; exact (fderiv ℝ h x).le_opNorm _
          _ ≤ ‖fderiv ℝ h x‖ * (2 * R) := by
              rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
          _ ≤ α / 2 := hDh x hxδ
      have hlin : fderiv ℝ w x (z₀ - x) = -fderiv ℝ w x (x - z₀) := by
        rw [← map_neg, neg_sub]
      have hDVx : α / 2 ≤ fderiv ℝ V x (x - z₀) := by
        rw [hDV, _root_.sub_apply]
        have := (abs_le.1 hhx).2
        linarith
      have hcs := sq_fderiv_apply_le V x (x - z₀)
      have hsq : (α / 2) ^ 2 ≤ (gradVec V x ⬝ᵥ gradVec V x) * (2 * R) ^ 2 := by
        calc (α / 2) ^ 2 ≤ fderiv ℝ V x (x - z₀) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hDVx 2
          _ ≤ _ := hcs.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (by rw [norm_sub_rev]; exact hnorm) 2)
              (dotProduct_self_star_nonneg _))
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc α ^ 2 = 4 * (α / 2) ^ 2 := by ring
        _ ≤ 4 * ((gradVec V x ⬝ᵥ gradVec V x) * (2 * R) ^ 2) := by linarith
        _ = _ := by ring
    have hVle2 : V x ≤ 2 := by
      have := hVup x hxG
      have := hx.1.2
      linarith
    have hcase : (1 ≤ ε * B.trace ∧ B.det ≤ H.det) ∨
        (ε * B.trace < 1 ∧ (α / (4 * R)) ^ 2 ≤ gradVec V x ⬝ᵥ gradVec V x) := by
      rcases le_or_gt 1 (ε * B.trace) with h1 | h1
      · exact Or.inl ⟨h1, hbad x hxδ h1⟩
      · exact Or.inr ⟨h1, hgrad⟩
    have hbr := le_barrier_bracket hd hBpd hHpsd hVx hVle2 hε hm hcase
    have hK0 : 0 ≤ K * m * V x ^ (-(m : ℤ) - 2) := by positivity
    have : 0 ≤ K * m * V x ^ (-(m : ℤ) - 2) *
        ((m + 1) * (gradVec V x ⬝ᵥ (B.adjugate *ᵥ gradVec V x)) -
          V x * (d * B.det - (B.adjugate * H).trace)) :=
      mul_nonneg hK0 (by nlinarith)
    linarith
  -- boundary values `f ≤ (α/s)^m` on `∂D`
  have hbd : ∀ x ∈ frontier D, f x ≤ (α / s) ^ m := by
    intro x hx
    have hxD : x ∈ closure D := frontier_subset_closure hx
    have hxG : x ∈ G := hDG hxD
    have hxnD : x ∉ D := fun h' => hx.2 (by rwa [hDo.interior_eq])
    have hVx := hVpos x hxD
    have hfx : f x = (α / V x) ^ m - v x := by
      simp only [hf, hK, one_mul, neg_one_mul, ← pow_mul_zpow_neg]; ring
    rw [hfx]
    have hαs : 0 ≤ (α / s) ^ m := pow_nonneg (div_nonneg hα.le (by linarith)) m
    by_cases hxs : x ∈ S s
    · -- then `x ∈ cl S_α`
      have hxα : x ∈ closure (S α) := by
        by_contra h'
        exact hxnD ⟨hxs, h'⟩
      have h1 := hv1cl x hxα
      have h2 : (α / V x) ^ m ≤ 1 :=
        pow_le_one₀ (div_nonneg hα.le hVx.le) ((div_le_one hVx).2 ((hwD x hxD).trans (hVlow x hxG)))
      linarith
    · have hws : s ≤ w x := by
        by_contra h'
        exact hxs ⟨hxG, not_le.1 h'⟩
      have h1 : (α / V x) ^ m ≤ (α / s) ^ m :=
        pow_le_pow_left₀ (div_nonneg hα.le hVx.le)
          (div_le_div_of_nonneg_left hα.le (by linarith) (hws.trans (hVlow x hxG))) m
      linarith [hv0 x hxG]
  have hcmp := le_of_forall_frontier_le_of_ellipticOp (by omega) hDo hDb ha hfc hf2 hLf hbd
  -- conclusion on `S_β`
  intro x hxG hxβ
  have hc1 : (α / (β + η)) ^ m ≤ 1 :=
    pow_le_one₀ (div_nonneg hα.le (by linarith)) ((div_le_one (by linarith)).2 (by linarith))
  have hαs : 0 ≤ (α / s) ^ m := pow_nonneg (div_nonneg hα.le (by linarith)) m
  by_cases hxα : x ∈ closure (S α)
  · linarith [hv1cl x hxα]
  · have hxD : x ∈ D := ⟨⟨hxG, hxβ.trans hβs⟩, hxα⟩
    have h1 := hcmp x (subset_closure hxD)
    have hVx := hVpos x (subset_closure hxD)
    have hfx : f x = (α / V x) ^ m - v x := by
      simp only [hf, hK, one_mul, neg_one_mul, ← pow_mul_zpow_neg]; ring
    rw [hfx] at h1
    have h2 : (α / (β + η)) ^ m ≤ (α / V x) ^ m :=
      pow_le_pow_left₀ (div_nonneg hα.le (by linarith))
        (div_le_div_of_nonneg_left hα.le hVx (by linarith [hVup x hxG])) m
    linarith

/-- `ε^{1/d} ≤ y` for `ε = min 1 (y^d)`, `y ≥ 0`. -/
theorem rpow_min_pow_le (hd : 1 ≤ d) {y : ℝ} (hy : 0 ≤ y) :
    (min 1 (y ^ d)) ^ ((1 : ℝ) / d) ≤ y := by
  calc (min 1 (y ^ d)) ^ ((1 : ℝ) / d) ≤ (y ^ d) ^ ((1 : ℝ) / d) :=
        Real.rpow_le_rpow (le_min zero_le_one (pow_nonneg hy d)) (min_le_right _ _)
          (by positivity)
    _ = y := by rw [one_div, Real.pow_rpow_inv_natCast hy (by omega)]

set_option linter.unusedVariables false in
/-- **Doubling estimate in a normalized domain** ([Le] Lemma 4.2), conditional on
`exists_abs_pow_le_volume_subdifferentialImage` (`h28`),
`existsUnique_dirichlet_isMongeAmpereMeasure` (`h213`),
`contactSet_eq_singleton_or_exposedPoints_eq_empty` (`h410`) and
`exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure` (`hcaf`), all verbatim. For `B₁ ⊆ G ⊆ B_R`
open convex, `w` convex
`C²` on `G` with `λ ≤ det D²w ≤ Λ`, `|Dw| ≤ M` on `G_{δ/2}`, `w z₀ ≤ 0` at some `z₀ ∈ G`, and
`{w < s} ⊆ G_δ`, levels `0 < α < β < s ≤ 1`: there is `c ∈ (0, 1]`, depending only on
`d, R, δ, M, λ, Λ, α, β, s`, such that every `v ∈ C²(G)`, `v ≥ 0` on `G`, with
`(cof D²w)ᵀ : D²v ≤ 0` on `{w < s}` and `v ≥ 1` on `{w < α}`, satisfies `v ≥ c` on `{w < β}`. -/
theorem exists_doubling_normalized
    (h28 : ∀ {d : ℕ}, 1 ≤ d →
      ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
        ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → (∀ x ∈ frontier Ω, u x = 0) →
        ∀ x ∈ Ω, ENNReal.ofReal (|u x| ^ d) ≤
          ENNReal.ofReal (C * Metric.diam Ω ^ (d - 1) * Metric.infDist x (frontier Ω)) *
            volume (subdifferentialImage Ω u Ω))
    (h213 : ∀ {d : ℕ} (hd : 1 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
      (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_convex : Convex ℝ Ω)
      (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ : μ Ω < ⊤)
      (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ),
      (∃ u : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧
        IsMongeAmpereMeasure Ω u μ ∧ ∀ x ∈ frontier Ω, u x = ℓ x) ∧
      ∀ u v : EuclideanSpace ℝ (Fin d) → ℝ,
        ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → IsMongeAmpereMeasure Ω u μ →
        (∀ x ∈ frontier Ω, u x = ℓ x) →
        ConvexOn ℝ Ω v → ContinuousOn v (closure Ω) → IsMongeAmpereMeasure Ω v μ →
        (∀ x ∈ frontier Ω, v x = ℓ x) →
        EqOn u v (closure Ω))
    (h410 : ∀ {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
      (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_convex : Convex ℝ Ω)
      {u : EuclideanSpace ℝ (Fin d) → ℝ} {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
      (hu : ConvexOn ℝ Ω u)
      (hMA : ∀ A ⊆ Ω, MeasurableSet A →
        ENNReal.ofReal lam * volume A ≤ volume (subdifferentialImage Ω u A) ∧
          volume (subdifferentialImage Ω u A) ≤ ENNReal.ofReal Λ * volume A)
      {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Ω) (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
      (hℓ_le : ∀ y ∈ Ω, ℓ y ≤ u y) (hℓ_eq : ℓ x₀ = u x₀),
      (∃ z, {y | y ∈ Ω ∧ u y = ℓ y} = {z}) ∨
        Set.exposedPoints ℝ {y | y ∈ Ω ∧ u y = ℓ y} = ∅)
    (hcaf : ∀ {d : ℕ} {lam Λ D ϱ : ℝ} {γ K : ℝ≥0}
      (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hγ : γ ∈ Ioo (0 : ℝ≥0) 1) (hϱ : 0 < ϱ),
      ∃ C : ℝ≥0, ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V F : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
        StrictConvexOn ℝ G V → ContinuousOn V (closure G) → (∀ x ∈ frontier G, V x = 0) →
        (∀ x ∈ G, lam ≤ F x ∧ F x ≤ Λ) → HolderNormLE 0 γ G F K →
        IsMongeAmpereMeasure G V (volume.withDensity fun x => ENNReal.ofReal (F x)) →
        ContDiffOn ℝ 2 V G ∧
          (∀ x ∈ G, ϱ < Metric.infDist x (frontier G) → ‖iteratedFDeriv ℝ 2 V x‖ ≤ C) ∧
          HolderOnWith C γ (iteratedFDeriv ℝ 2 V)
            {x | x ∈ G ∧ ϱ < Metric.infDist x (frontier G)})
    (hd : 1 ≤ d) {R δ M lam Λ α β s : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hα : 0 < α) (hαβ : α < β) (hβs : β < s)
    (hs1 : s ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (G : Set E) (w v : E → ℝ) (z₀ : E), IsOpen G → Convex ℝ G →
      ball (0 : E) 1 ⊆ G → G ⊆ ball 0 R → ConvexOn ℝ G w → ContDiffOn ℝ 2 w G →
      (∀ x ∈ G, lam ≤ (hessianMatrix w x).det ∧ (hessianMatrix w x).det ≤ Λ) →
      (∀ x, δ / 2 ≤ infDist x Gᶜ → ‖fderiv ℝ w x‖ ≤ M) →
      z₀ ∈ G → w z₀ ≤ 0 → (∀ x ∈ G, w x < s → δ ≤ infDist x Gᶜ) →
      ContDiffOn ℝ 2 v G → (∀ x ∈ G, 0 ≤ v x) →
      (∀ x ∈ G, w x < s →
        ∑ i, ∑ j, (hessianMatrix w x).adjugateᵀ i j * hessianMatrix v x i j ≤ 0) →
      (∀ x ∈ G, w x < α → 1 ≤ v x) →
      ∀ x ∈ G, w x < β → c ≤ v x := by
  have hΛ : 0 < Λ := hlam.trans_le hlamΛ
  obtain ⟨C₁, hC₁, haux⟩ :=
    exists_auxiliary_solution h28 h213 h410 hcaf hd (R := R) hR hδ hM hΛ
  -- the choice of `ε` ((4.27)) and of `m`
  set η := (s - β) / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set y := min η (α * δ / (4 * R)) with hy
  have hy0 : 0 < y := lt_min hη0 (by positivity)
  set ε := min 1 ((y / C₁) ^ d) with hεdef
  have hε0 : 0 < ε := lt_min one_pos (pow_pos (div_pos hy0 hC₁) d)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεy : C₁ * ε ^ ((1 : ℝ) / d) ≤ y := by
    have := rpow_min_pow_le hd (div_pos hy0 hC₁).le
    rw [← hεdef] at this
    calc C₁ * ε ^ ((1 : ℝ) / d) ≤ C₁ * (y / C₁) := mul_le_mul_of_nonneg_left this hC₁.le
      _ = y := by field_simp
  set c₀ := α / (4 * R) with hc₀
  set m : ℕ := ⌈2 * d / (ε * c₀ ^ 2)⌉₊ with hmdef
  have hm : 2 * d ≤ (m + 1) * ε * c₀ ^ 2 := by
    have hpos : 0 < ε * c₀ ^ 2 := by positivity
    have h1 : 2 * d / (ε * c₀ ^ 2) ≤ m := Nat.le_ceil _
    have h2 : 2 * d ≤ m * (ε * c₀ ^ 2) := (div_le_iff₀ hpos).1 h1
    nlinarith
  have hm0 : m ≠ 0 := by
    rw [hmdef]
    refine (Nat.ceil_pos.2 ?_).ne'
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  set c := (α / (β + η)) ^ m - (α / s) ^ m with hc
  have hc0 : 0 < c := by
    rw [hc, sub_pos]
    exact pow_lt_pow_left₀ (div_lt_div_of_pos_left hα (by linarith) (by linarith))
      (div_nonneg hα.le (by linarith)) hm0
  have hc1 : c ≤ 1 := by
    have h1 : (α / (β + η)) ^ m ≤ 1 :=
      pow_le_one₀ (div_nonneg hα.le (by linarith)) ((div_le_one (by linarith)).2 (by linarith))
    have h2 : 0 ≤ (α / s) ^ m := pow_nonneg (div_nonneg hα.le (by linarith)) m
    linarith
  refine ⟨c, hc0, hc1, fun G w v z₀ hGo hGc hB1 hGR hw hw2 hdet hDw hz₀ hwz₀ hdepth hv2 hv0
    hLv hv1 => ?_⟩
  obtain ⟨h, hconv, -, hh2, -, -, hdeth, hbad, hhb, hDh⟩ :=
    haux G w hGo hGc hB1 hGR hw hw2 hDw ε hε0 hε1
  have hwpd : ∀ x ∈ G, (hessianMatrix w x).PosDef := fun x hx =>
    Compat.posDef_hessianMatrix_of_convexOn_of_det_pos hGo hw hw2 hx
      (hlam.trans_le (hdet x hx).1)
  refine le_of_barrier hd hGo hGR hw2 hw hwpd hz₀ hwz₀ hα hαβ hβs hs1 hδ hε0 hdepth hh2 hconv
    (fun x hx => ⟨?_, (hhb x hx).2.le⟩) (fun x hx => ?_) (fun x hx h1 => ?_) hm hv2 hv0 hLv hv1
  · have := (hhb x hx).1
    have : y ≤ η := min_le_left _ _
    linarith
  · have h1 := hDh x hx
    have h2 : C₁ * ε ^ ((1 : ℝ) / d) / δ ≤ α / (4 * R) := by
      rw [div_le_iff₀ hδ]
      calc C₁ * ε ^ ((1 : ℝ) / d) ≤ α * δ / (4 * R) := hεy.trans (min_le_right _ _)
        _ = α / (4 * R) * δ := by ring
    calc ‖fderiv ℝ h x‖ * (2 * R) ≤ α / (4 * R) * (2 * R) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
      _ ≤ α / 2 := by field_simp; linarith
  · rw [hbad x hx h1]
    exact (hdet x (mem_of_le_infDist_compl hδ hx)).2

end MongeAmpere.LinearizedHarnack

end
