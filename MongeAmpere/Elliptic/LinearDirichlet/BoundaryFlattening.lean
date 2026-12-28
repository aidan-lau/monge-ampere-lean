/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.SphereChart
public import MongeAmpere.Elliptic.LinearDirichlet.InteriorSchauderScaled
public import MongeAmpere.Elliptic.LinearDirichlet.MaximumPrinciple

/-!
# Transformation of `linOp` under charts and the frozen boundary estimate

Step L6c of the linear Schauder theory used in the continuity method for (F7).

## Main results

* `Holder2 s f α M H`: `|f| ≤ M`, `[f]_α ≤ H` on `s` (sup bound and Hölder constant kept apart),
  with `add`, `sub`, `neg`, `mul` (`(M₁ M₂, H₁ M₂ + M₁ H₂)`), `sum`, `comp`, `const`.
* `hasC2AlphaBound_unscale`: undoing `z ↦ r z` divides the constant by `r^{2+α}`.
* `exists_hasC2AlphaBound_halfBall_scaled`: L6a on `B_r⁺` (uniform in the normal `e`).
* `linOp_congr_of_eventuallyEq`; `chartA`, `chartB` and the transformation rule `linOp_comp`
  (any `C²` map `F`, so it also serves charts of `∂U`):
  `linOp a b (w ∘ F) x = ∑ (chartA a F x)ₖₗ D²w(F x) eₖ eₗ + ∑ (chartB a b F x)ₖ Dw(F x) eₖ`.
* `holder2_chartA`, `holder2_chartB`: `C^α` bounds of the coefficients pulled back by `bdryF e`;
  `sum_chartA_bdryF_self`, `norm_bdryDF_self`: at `x = e` the frozen matrix is `a(e)` conjugated
  by a reflection, so it keeps the ellipticity constant.
* `exists_hasC2AlphaBound_halfBall_frozen`: the local estimate at the flat boundary with variable
  `C^α` coefficients and first-order term, before absorption:
  `‖w‖_{C^{2,α}(B_{ρs}⁺)} ≤ C (s^α A + (|w|₀ + N₂ + ‖g‖_α) / s³)` (`A` the `C^{2,α}` constant of
  `w` on `B_s⁺`, `N₂` a bound of `Dw`, `D²w`).
* `exists_hasC2AlphaBound_ball_bdry_local`: the same at the boundary of the unit ball, at any
  boundary point `e` and scale `r`, constants independent of `e`, `r`.
-/

@[expose] public section

open Set Metric Filter Topology

namespace MongeAmpere

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

section Holder2

variable {X : Type*} [PseudoMetricSpace X] {s : Set X} {f g : X → ℝ} {α M H M₁ H₁ M₂ H₂ : ℝ}

/-- Sup bound `M` and Hölder constant `H` kept apart. -/
def Holder2 (s : Set X) (f : X → ℝ) (α M H : ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, |f x| ≤ M ∧ |f x - f y| ≤ H * dist x y ^ α

namespace Holder2

theorem of_cAlphaBound (h : CAlphaBound s f α M) : Holder2 s f α M M := h

theorem mono (h : Holder2 s f α M₁ H₁) (hM : M₁ ≤ M) (hH : H₁ ≤ H) : Holder2 s f α M H :=
  fun x hx y hy => ⟨(h x hx y hy).1.trans hM, (h x hx y hy).2.trans
    (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg dist_nonneg _))⟩

theorem add (hf : Holder2 s f α M₁ H₁) (hg : Holder2 s g α M₂ H₂) :
    Holder2 s (fun x => f x + g x) α (M₁ + M₂) (H₁ + H₂) := fun x hx y hy => by
  refine ⟨(abs_add_le _ _).trans (add_le_add (hf x hx y hy).1 (hg x hx y hy).1), ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf x hx y hy).2 (hg x hx y hy).2)

theorem neg (hf : Holder2 s f α M H) : Holder2 s (fun x => -f x) α M H := fun x hx y hy => by
  refine ⟨by rw [abs_neg]; exact (hf x hx y hy).1, ?_⟩
  rw [neg_sub_neg, abs_sub_comm]; exact (hf x hx y hy).2

theorem sub (hf : Holder2 s f α M₁ H₁) (hg : Holder2 s g α M₂ H₂) :
    Holder2 s (fun x => f x - g x) α (M₁ + M₂) (H₁ + H₂) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Holder2 s f α M₁ H₁) (hg : Holder2 s g α M₂ H₂) :
    Holder2 s (fun x => f x * g x) α (M₁ * M₂) (H₁ * M₂ + M₁ * H₂) := fun x hx y hy => by
  obtain ⟨f1, f2⟩ := hf x hx y hy
  obtain ⟨g1, g2⟩ := hg x hx y hy
  have g1' := (hg y hy x hx).1
  have hM₁ : 0 ≤ M₁ := (abs_nonneg _).trans f1
  have hd : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg _
  refine ⟨by rw [abs_mul]; exact mul_le_mul f1 g1 (abs_nonneg _) hM₁, ?_⟩
  have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h1 : |f x| * |g x - g y| ≤ M₁ * (H₂ * dist x y ^ α) :=
    mul_le_mul f1 g2 (abs_nonneg _) hM₁
  have h2 : |g y| * |f x - f y| ≤ M₂ * (H₁ * dist x y ^ α) :=
    mul_le_mul g1' f2 (abs_nonneg _) ((abs_nonneg _).trans g1')
  nlinarith

theorem sum {ι : Type*} (t : Finset ι) {F : ι → X → ℝ} {Mi Hi : ι → ℝ}
    (h : ∀ i ∈ t, Holder2 s (F i) α (Mi i) (Hi i)) :
    Holder2 s (fun x => ∑ i ∈ t, F i x) α (∑ i ∈ t, Mi i) (∑ i ∈ t, Hi i) := by
  classical
  induction t using Finset.induction_on with
  | empty => intro x _ y _; simp
  | insert a t ha ih =>
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using h1.add h2

theorem mono_set {t : Set X} (h : Holder2 s f α M H) (hts : t ⊆ s) : Holder2 t f α M H :=
  fun x hx y hy => h x (hts hx) y (hts hy)

end Holder2

end Holder2

section Unscale

/-- Undoing the scaling `z ↦ r z`: from bounds of `z ↦ w (r z)` on `S`, bounds of `w` on `T`
(with `r⁻¹ T ⊆ S`), the constant divided by `r^{2+α}`. -/
theorem hasC2AlphaBound_unscale {S T : Set (E n)} {w : (E n) → ℝ} {α C r : ℝ} (hα : 0 ≤ α)
    (hr : 0 < r) (hr1 : r ≤ 1) (hT : IsOpen T) (hTS : ∀ x ∈ T, r⁻¹ • x ∈ S)
    (h : MongeAmpere.HasC2AlphaBound S (fun z => w (r • z)) α C) :
    MongeAmpere.HasC2AlphaBound T w α (C / (r ^ 2 * r ^ α)) := by
  obtain ⟨hSo, hg, hb⟩ := h
  set g : (E n) → ℝ := fun z => w (r • z) with hgdef
  have hw : w = fun x => g (0 + r⁻¹ • x) := funext fun x => by
    simp only [hgdef, zero_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hmem : ∀ x ∈ T, (0 : E n) + r⁻¹ • x ∈ S := fun x hx => by rw [zero_add]; exact hTS x hx
  have hgd : ∀ x ∈ T, DifferentiableAt ℝ g (0 + r⁻¹ • x) := fun x hx =>
    (hg.differentiableOn (by norm_num)).differentiableAt (hSo.mem_nhds (hmem x hx))
  have hcont : ContDiffOn ℝ 2 w T := by
    rw [hw]
    exact hg.comp (contDiff_const.add (contDiff_id.const_smul r⁻¹)).contDiffOn
      fun x hx => hmem x hx
  have hρ : 0 < r ^ 2 * r ^ α := by positivity
  have hρ1 : r ^ 2 * r ^ α ≤ 1 := by
    have := mul_le_mul (pow_le_one₀ (n := 2) hr.le hr1) (Real.rpow_le_one hr.le hr1 hα)
      (by positivity) zero_le_one
    rwa [one_mul] at this
  have hρr : r ^ 2 * r ^ α ≤ r := by
    calc r ^ 2 * r ^ α = r * (r * r ^ α) := by ring
      _ ≤ r * 1 := mul_le_mul_of_nonneg_left (by
          have := mul_le_mul hr1 (Real.rpow_le_one hr.le hr1 hα) (by positivity) zero_le_one
          rwa [one_mul] at this) hr.le
      _ = r := mul_one r
  have hρ2 : r ^ 2 * r ^ α ≤ r ^ 2 :=
    mul_le_of_le_one_right (by positivity) (Real.rpow_le_one hr.le hr1 hα)
  refine ⟨hT, hcont, fun x hx y hy => ?_⟩
  obtain ⟨k0, k1, k2, k3⟩ := hb _ (hmem x hx) _ (hmem y hy)
  have hC : 0 ≤ C := (abs_nonneg _).trans k0
  have hD1 : fderiv ℝ w x = r⁻¹ • fderiv ℝ g (0 + r⁻¹ • x) := by
    rw [hw]; exact fderiv_comp_affine 0 r⁻¹ (hgd x hx)
  have hD2 : ∀ z ∈ T, fderiv ℝ (fderiv ℝ w) z = (r⁻¹ ^ 2) • fderiv ℝ (fderiv ℝ g) (0 + r⁻¹ • z) :=
    fun z hz => by rw [hw]; exact fderiv_fderiv_comp_affine hSo hg 0 r⁻¹ (hmem z hz)
  have hwx : w x = g (0 + r⁻¹ • x) := by rw [hw]
  have hCρ : C ≤ C / (r ^ 2 * r ^ α) := le_div_self hC hρ hρ1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hwx]; exact k0.trans hCρ
  · rw [hD1, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    calc r⁻¹ * ‖fderiv ℝ g (0 + r⁻¹ • x)‖ ≤ r⁻¹ * C :=
          mul_le_mul_of_nonneg_left k1 (inv_nonneg.2 hr.le)
      _ = C / r := by ring
      _ ≤ C / (r ^ 2 * r ^ α) := div_le_div_of_nonneg_left hC hρ hρr
  · rw [hD2 x hx, norm_smul_bilin, Real.norm_of_nonneg (by positivity)]
    calc r⁻¹ ^ 2 * ‖fderiv ℝ (fderiv ℝ g) (0 + r⁻¹ • x)‖ ≤ r⁻¹ ^ 2 * C :=
          mul_le_mul_of_nonneg_left k2 (by positivity)
      _ = C / r ^ 2 := by rw [inv_pow]; ring
      _ ≤ C / (r ^ 2 * r ^ α) := div_le_div_of_nonneg_left hC hρ hρ2
  · rw [hD2 x hx, hD2 y hy, show ∀ (c : ℝ) (A B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ),
      ‖c • A - c • B‖ = ‖c • (A - B)‖ from fun c A B => congrArg norm (smul_sub c A B).symm,
      norm_smul_bilin, Real.norm_of_nonneg (by positivity)]
    have hd : dist ((0 : E n) + r⁻¹ • x) (0 + r⁻¹ • y) = r⁻¹ * dist x y :=
      dist_affine 0 (inv_nonneg.2 hr.le) x y
    rw [hd, Real.mul_rpow (inv_nonneg.2 hr.le) dist_nonneg, Real.inv_rpow hr.le] at k3
    calc r⁻¹ ^ 2 * ‖fderiv ℝ (fderiv ℝ g) (0 + r⁻¹ • x) - fderiv ℝ (fderiv ℝ g) (0 + r⁻¹ • y)‖
        ≤ r⁻¹ ^ 2 * (C * ((r ^ α)⁻¹ * dist x y ^ α)) :=
          mul_le_mul_of_nonneg_left k3 (by positivity)
      _ = C / (r ^ 2 * r ^ α) * dist x y ^ α := by rw [inv_pow]; field_simp

end Unscale

/-- **Scaled half-ball estimate (L6a at radius `r`, uniform in the normal)**: for `w` on
`B_r⁺ = B_r ∩ {⟪x, e⟫ > 0}` vanishing on the flat part with `A : D²w = f`,
`‖w‖_{C^{2,α}(B_{ρr}⁺)} ≤ C (|w|₀ + r² |f|₀ + r^{2+α} [f]_α) / r^{2+α}`. -/
theorem exists_hasC2AlphaBound_halfBall_scaled [NeZero n] {α θ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ e : E n, ‖e‖ = 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (w f : (E n) → ℝ) (M F0 F1 : ℝ),
      A.IsSymm →
      (∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
        ∑ i, ∑ j, A i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) →
      (∀ i j, |A i j| ≤ θ⁻¹) →
      (∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (ball (0 : E n) r ∩ upperH e) w α C') →
      ContinuousOn w (ball (0 : E n) r ∩ {x | 0 ≤ inner ℝ x e}) →
      (∀ x ∈ ball (0 : E n) r, inner ℝ x e = 0 → w x = 0) →
      (∀ x ∈ ball (0 : E n) r ∩ upperH e,
        ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ w) x (stdE i) (stdE j) = f x) →
      0 ≤ F0 → 0 ≤ F1 →
      Holder2 (ball (0 : E n) r ∩ upperH e) f α F0 F1 →
      (∀ x ∈ ball (0 : E n) r ∩ upperH e, |w x| ≤ M) →
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) (ρ * r) ∩ upperH e) w α
        (C * (M + r ^ 2 * F0 + r ^ 2 * r ^ α * F1) / (r ^ 2 * r ^ α)) := by
  obtain ⟨C, ρ, hC, hρ, hL⟩ := exists_hasC2AlphaBound_halfBall_unif (n := n) hα₀ hα₁ hθ
  refine ⟨C, min ρ 1, hC, lt_min hρ one_pos, min_le_right _ _, ?_⟩
  intro e he r hr hr1 A w f M F0 F1 hsym hell hbd ⟨C', hreg⟩ hwc hw0 heq hF0 hF1 hf hM
  obtain ⟨P, hPapp⟩ : ∃ P : (E n) →L[ℝ] (E n), ∀ z, P z = r • z :=
    ⟨r • ContinuousLinearMap.id ℝ (E n), fun z => rfl⟩
  have hin : ∀ z : E n, inner ℝ (r • z) e = r * inner ℝ z e := fun z => real_inner_smul_left _ _ _
  have hball : ∀ {z : E n} {t : ℝ}, z ∈ ball (0 : E n) t → r • z ∈ ball (0 : E n) (t * r) :=
    fun hz => by simpa using mem_ball_affine (x₀ := 0) hr hz
  have hmap : MapsTo P (unitHalfBall e) (ball (0 : E n) r ∩ upperH e) := fun z hz => by
    refine ⟨?_, ?_⟩
    · rw [hPapp]; have := hball hz.1; rwa [one_mul] at this
    · change 0 < inner ℝ (P z) e; rw [hPapp, hin]; exact mul_pos hr hz.2
  have hmap' : ∀ z ∈ unitHalfBall e, r • z ∈ ball (0 : E n) r ∩ upperH e := fun z hz => by
    rw [← hPapp]; exact hmap hz
  have hPn : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [hPapp, norm_smul, Real.norm_of_nonneg hr.le, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hr1
  set g : (E n) → ℝ := fun z => w (r • z) with hgdef
  have hgreg := hasC2AlphaBound_congr (hasC2AlphaBound_comp_clm (D := 2) hα₀ hα₁.le
    (isOpen_unitHalfBall e) (convex_unitHalfBall e)
    (fun y hy z hz => dist_le_two_of_mem_ball le_rfl hy.1 hz.1) hreg P hmap
    zero_le_one hPn) (w := g) fun z _ => by simp only [hPapp, g]
  have hwo : IsOpen (ball (0 : E n) r ∩ upperH e) := isOpen_ball.inter (isOpen_upperH e)
  have hgeq : ∀ z ∈ unitHalfBall e, ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ g) z (stdE i) (stdE j) =
      r ^ 2 * f (r • z) := by
    intro z hz
    have hD : fderiv ℝ (fderiv ℝ g) z = (r ^ 2) • fderiv ℝ (fderiv ℝ w) (0 + r • z) := by
      have := fderiv_fderiv_comp_affine hwo hreg.2.1 0 r (by rw [zero_add]; exact hmap' z hz)
      simpa only [zero_add] using this
    rw [hD, zero_add, ← heq _ (hmap' z hz), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_apply, smul_eq_mul]
    ring
  have hgf : CAlphaBound (unitHalfBall e) (fun z => r ^ 2 * f (r • z)) α
      (r ^ 2 * F0 + r ^ 2 * r ^ α * F1) := by
    intro z hz z' hz'
    obtain ⟨f1, f2⟩ := hf _ (hmap' z hz) _ (hmap' z' hz')
    have hr2 : (0 : ℝ) ≤ r ^ 2 := by positivity
    refine ⟨?_, ?_⟩
    · rw [abs_mul, abs_of_nonneg hr2]
      have := mul_le_mul_of_nonneg_left f1 hr2
      have : 0 ≤ r ^ 2 * r ^ α * F1 := by positivity
      linarith
    · rw [← mul_sub, abs_mul, abs_of_nonneg hr2]
      have hd : dist (r • z) (r • z') = r * dist z z' := by
        simpa using dist_affine (0 : E n) hr.le z z'
      rw [hd, Real.mul_rpow hr.le dist_nonneg] at f2
      have h1 := mul_le_mul_of_nonneg_left f2 hr2
      have h2 : 0 ≤ r ^ 2 * F0 * dist z z' ^ α := by
        have := Real.rpow_nonneg (dist_nonneg (x := z) (y := z')) α; positivity
      nlinarith
  have hgc : ContinuousOn g (ball (0 : E n) 1 ∩ {x | 0 ≤ inner ℝ x e}) :=
    hwc.comp (continuous_const_smul r).continuousOn fun z hz => by
      refine ⟨?_, ?_⟩
      · have := hball hz.1; rwa [one_mul] at this
      · change 0 ≤ inner ℝ (r • z) e; rw [hin]; exact mul_nonneg hr.le hz.2
  have hg0 : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 → g z = 0 := fun z hz hz0 =>
    hw0 _ (by have := hball hz; rwa [one_mul] at this) (by rw [hin, hz0, mul_zero])
  have hG := hL e he A g (fun z => r ^ 2 * f (r • z)) M _ hsym hell hbd ⟨_, hgreg⟩ hgc hg0 hgeq
    hgf (fun z hz => hM _ (hmap' z hz))
  have hG' := hasC2AlphaBound_mono_set hG (isOpen_ball.inter (isOpen_upperH e))
    (inter_subset_inter_left _ (ball_subset_ball (min_le_left ρ 1)))
  have hres := hasC2AlphaBound_unscale (T := ball (0 : E n) (min ρ 1 * r) ∩ upperH e) hα₀.le hr hr1
    (isOpen_ball.inter (isOpen_upperH e))
    (fun x hx => by
      refine ⟨?_, ?_⟩
      · have h1 := hx.1
        rw [mem_ball, dist_zero_right] at h1 ⊢
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
        rw [inv_mul_lt_iff₀ hr]; linarith [mul_comm r (min ρ 1)]
      · change 0 < inner ℝ (r⁻¹ • x) e
        rw [real_inner_smul_left]; exact mul_pos (inv_pos.2 hr) hx.2) hG'
  refine hasC2AlphaBound_mono_const hres (le_of_eq ?_)
  ring

section Transform

/-- `linOp` only depends on the germ of `u`. -/
theorem linOp_congr_of_eventuallyEq (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n)
    {u v : (E n) → ℝ} {x : E n} (h : u =ᶠ[𝓝 x] v) : linOp a b u x = linOp a b v x := by
  have h1 : fderiv ℝ u =ᶠ[𝓝 x] fderiv ℝ v := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact hy.fderiv_eq
  simp only [linOp, h.fderiv_eq, h1.fderiv_eq]

/-- Pulled-back second-order coefficients `(DF a DFᵀ)ₖₗ`. -/
noncomputable def chartA (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (F : (E n) → E n) (x : E n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l => ∑ i, ∑ j, a x i j * fderiv ℝ F x (stdE i) k * fderiv ℝ F x (stdE j) l

/-- Pulled-back first-order coefficients `a : D²F + DF b`. -/
noncomputable def chartB (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n)
    (F : (E n) → E n) (x : E n) : E n :=
  (∑ i, ∑ j, a x i j • fderiv ℝ (fderiv ℝ F) x (stdE i) (stdE j)) +
    ∑ i, b x i • fderiv ℝ F x (stdE i)

theorem clm_apply_eq_sum (ℓ : (E n) →L[ℝ] ℝ) (v : E n) : ℓ v = ∑ k, v k * ℓ (stdE k) := by
  conv_lhs => rw [← sum_smul_stdE v]
  simp [map_sum, map_smul]

/-- **Transformation rule of `linOp` under a `C²` map (L6c)**:
`linOp a b (w ∘ F) x = ∑ (chartA a F x)ₖₗ D²w(F x) eₖ eₗ + ∑ (chartB a b F x)ₖ Dw(F x) eₖ`. -/
theorem linOp_comp {W O : Set (E n)} (hW : IsOpen W) (hO : IsOpen O) {w : (E n) → ℝ}
    {F : (E n) → E n} (hw : ContDiffOn ℝ 2 w W) (hF : ContDiffOn ℝ 2 F O) (hFO : MapsTo F O W)
    (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n) {x : E n} (hx : x ∈ O) :
    linOp a b (fun y => w (F y)) x =
      ∑ k, ∑ l, chartA a F x k l * fderiv ℝ (fderiv ℝ w) (F x) (stdE k) (stdE l) +
        ∑ k, chartB a b F x k * fderiv ℝ w (F x) (stdE k) := by
  have h2 := fderiv_fderiv_comp_apply hW hO hw hF hFO hx
  have h1 := fderiv_comp_eq hW hO hw hF hFO hx
  set H := fderiv ℝ (fderiv ℝ w) (F x)
  set g := fderiv ℝ w (F x)
  set P := fderiv ℝ F x
  set Q := fderiv ℝ (fderiv ℝ F) x
  have key1 : ∀ i j, H (P (stdE i)) (P (stdE j)) =
      ∑ k, ∑ l, P (stdE i) k * P (stdE j) l * H (stdE k) (stdE l) := fun i j => by
    rw [← bilin_sum_sum, sum_smul_stdE, sum_smul_stdE]
  unfold linOp
  simp only [show ∀ i : Fin n, EuclideanSpace.single i (1 : ℝ) = stdE i from fun _ => rfl]
  rw [show (∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ fun y => w (F y)) x (stdE i) (stdE j)) =
      (∑ i, ∑ j, a x i j * H (P (stdE i)) (P (stdE j))) +
        ∑ i, ∑ j, a x i j * g (Q (stdE i) (stdE j))
      by simp only [h2, mul_add, Finset.sum_add_distrib]]
  rw [h1]
  simp only [ContinuousLinearMap.comp_apply]
  have e1 : ∑ i, ∑ j, a x i j * H (P (stdE i)) (P (stdE j)) =
      ∑ k, ∑ l, chartA a F x k l * H (stdE k) (stdE l) := by
    simp only [key1, chartA, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    rw [sum_four_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, ∑ j, a x i j * g (Q (stdE i) (stdE j)) + ∑ i, b x i * g (P (stdE i)) =
      ∑ k, chartB a b F x k * g (stdE k) := by
    have : g (chartB a b F x) = ∑ i, ∑ j, a x i j * g (Q (stdE i) (stdE j)) +
        ∑ i, b x i * g (P (stdE i)) := by
      simp [chartB, map_sum, map_smul, P, Q]
    rw [← this, clm_apply_eq_sum]
  rw [e1, add_assoc, e2]

end Transform

section ChartCoeff

variable {e : E n}

theorem bdryDF_stdE_apply (e x : E n) (i k : Fin n) :
    bdryDF e x (stdE i) k = stdE i k - (e i + x i) * e k := by
  rw [bdryDF_apply]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [real_inner_comm, inner_stdE]
  simp

theorem chartA_bdryF (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (x : E n) (k l : Fin n) :
    chartA a (bdryF e) x k l =
      ∑ i, ∑ j, a x i j * bdryDF e x (stdE i) k * bdryDF e x (stdE j) l := by
  simp [chartA, fderiv_bdryF]

theorem chartB_bdryF (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n) (x : E n)
    (k : Fin n) :
    chartB a b (bdryF e) x k = -(∑ i, a x i i) * e k + ∑ i, b x i * bdryDF e x (stdE i) k := by
  have hQ : ∀ i j, fderiv ℝ (fderiv ℝ (bdryF e)) x (stdE i) (stdE j) =
      -(inner ℝ (stdE i : E n) (stdE j) • e) := fun i j => fderiv_fderiv_bdryF_apply x _ _
  simp only [chartB]
  simp only [hQ]
  simp only [fderiv_bdryF, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  congr 1
  simp [inner_stdE, Finset.sum_mul, stdE]

theorem rpow_two_mul_le {d : ℝ} (hd : 0 ≤ d) (hd2 : d ≤ 2) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    d ≤ 2 * d ^ α := by
  refine (le_rpow_mul_rpow hd hd2 hα₀ hα₁).trans ?_
  gcongr
  calc (2 : ℝ) ^ (1 - α) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 2 := Real.rpow_one 2

theorem holder2_bdryDF (he : ‖e‖ = 1) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (i k : Fin n) :
    Holder2 (closedBall (0 : E n) 1) (fun x => bdryDF e x (stdE i) k) α 3 2 := by
  intro x hx y hy
  have hx1 : ‖x‖ ≤ 1 := by simpa using hx
  have hy1 : ‖y‖ ≤ 1 := by simpa using hy
  have hek : |e k| ≤ 1 := (abs_apply_le_norm e k).trans he.le
  have hei : |e i| ≤ 1 := (abs_apply_le_norm e i).trans he.le
  have hxi : |x i| ≤ 1 := (abs_apply_le_norm x i).trans hx1
  have hsi : |(stdE i : E n) k| ≤ 1 := (abs_apply_le_norm _ k).trans (norm_stdE i).le
  simp only [bdryDF_stdE_apply]
  refine ⟨?_, ?_⟩
  · calc |stdE i k - (e i + x i) * e k| ≤ |(stdE i : E n) k| + |e i + x i| * |e k| := by
          refine (abs_sub _ _).trans (le_of_eq ?_); rw [abs_mul]
      _ ≤ 1 + 2 * 1 := by
          gcongr
          exact (abs_add_le _ _).trans (by linarith)
      _ = 3 := by norm_num
  · have e1 : stdE i k - (e i + x i) * e k - (stdE i k - (e i + y i) * e k) =
        -((x - y) i * e k) := by simp only [PiLp.sub_apply]; ring
    rw [e1, abs_neg, abs_mul]
    have hd : dist x y ≤ 2 := by
      calc dist x y ≤ ‖x‖ + ‖y‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
        _ ≤ 2 := by linarith
    calc |(x - y) i| * |e k| ≤ ‖x - y‖ * 1 :=
          mul_le_mul (abs_apply_le_norm _ i) hek (abs_nonneg _) (norm_nonneg _)
      _ = dist x y := by rw [mul_one, dist_eq_norm]
      _ ≤ 2 * dist x y ^ α := rpow_two_mul_le dist_nonneg hd hα₀ hα₁

theorem Holder2.const {X : Type*} [PseudoMetricSpace X] {s : Set X} {c α : ℝ} :
    Holder2 s (fun _ => c) α |c| 0 := fun x _ y _ => by simp

theorem Holder2.comp {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {s : Set X}
    {t : Set Y} {f : X → ℝ} {φ : Y → X} {α M H L : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hH : 0 ≤ H)
    (hL : 1 ≤ L) (hf : Holder2 s f α M H) (hφt : ∀ y ∈ t, φ y ∈ s)
    (hφ : ∀ y ∈ t, ∀ z ∈ t, dist (φ y) (φ z) ≤ L * dist y z) :
    Holder2 t (fun y => f (φ y)) α M (H * L) := fun y hy z hz => by
  obtain ⟨h1, h2⟩ := hf _ (hφt y hy) _ (hφt z hz)
  refine ⟨h1, h2.trans ?_⟩
  have e1 : dist (φ y) (φ z) ^ α ≤ (L * dist y z) ^ α :=
    Real.rpow_le_rpow dist_nonneg (hφ y hy z hz) hα₀
  rw [Real.mul_rpow (by linarith) dist_nonneg] at e1
  have e2 : L ^ α ≤ L := by
    calc L ^ α ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hα₁
      _ = L := Real.rpow_one L
  calc H * dist (φ y) (φ z) ^ α ≤ H * (L ^ α * dist y z ^ α) := mul_le_mul_of_nonneg_left e1 hH
    _ ≤ H * (L * dist y z ^ α) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e2 (Real.rpow_nonneg dist_nonneg _))
          hH
    _ = H * L * dist y z ^ α := by ring

theorem sum_sum_const (c : ℝ) : ∑ _i : Fin n, ∑ _j : Fin n, c = n * n * c := by
  simp; ring

/-- `C^α` bounds of the pulled-back second-order coefficients on `B̄`. -/
theorem holder2_chartA (he : ‖e‖ = 1) {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {a : (E n) → Matrix (Fin n) (Fin n) ℝ}
    (ha : ∀ i j, Holder2 (closedBall (0 : E n) 1) (fun x => a x i j) α κ κ) (k l : Fin n) :
    Holder2 (closedBall (0 : E n) 1) (fun x => chartA a (bdryF e) x k l) α
      (n * n * (9 * κ)) (n * n * (21 * κ)) := by
  simp only [chartA_bdryF]
  have h := Holder2.sum (s := closedBall (0 : E n) 1) (α := α) Finset.univ
    (F := fun i x => ∑ j, a x i j * bdryDF e x (stdE i) k * bdryDF e x (stdE j) l)
    (Mi := fun _ => ∑ _j : Fin n, κ * 3 * 3) (Hi := fun _ => ∑ _j : Fin n,
      ((κ * 3 + κ * 2) * 3 + κ * 3 * 2)) fun i _ =>
    Holder2.sum Finset.univ fun j _ =>
      ((ha i j).mul (holder2_bdryDF he hα₀ hα₁ i k)).mul (holder2_bdryDF he hα₀ hα₁ j l)
  refine h.mono (le_of_eq ?_) (le_of_eq ?_)
  · rw [sum_sum_const]; ring
  · rw [sum_sum_const]; ring

/-- `C^α` bounds of the pulled-back first-order coefficients on `B̄`. -/
theorem holder2_chartB (he : ‖e‖ = 1) {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hκ : 0 ≤ κ)
    {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {b : (E n) → E n}
    (ha : ∀ i j, Holder2 (closedBall (0 : E n) 1) (fun x => a x i j) α κ κ)
    (hb : ∀ i, Holder2 (closedBall (0 : E n) 1) (fun x => b x i) α κ κ) (k : Fin n) :
    Holder2 (closedBall (0 : E n) 1) (fun x => chartB a b (bdryF e) x k) α
      (n * (4 * κ)) (n * (6 * κ)) := by
  simp only [chartB_bdryF]
  have hek : |e k| ≤ 1 := (abs_apply_le_norm e k).trans he.le
  have h1 := (Holder2.sum (s := closedBall (0 : E n) 1) (α := α) Finset.univ
    (F := fun i x => a x i i) (Mi := fun _ => κ) (Hi := fun _ => κ)
    fun i _ => ha i i).neg.mul (Holder2.const (c := e k))
  have h2 := Holder2.sum (s := closedBall (0 : E n) 1) (α := α) Finset.univ
    (F := fun i x => b x i * bdryDF e x (stdE i) k) (Mi := fun _ => κ * 3)
    (Hi := fun _ => κ * 3 + κ * 2) fun i _ => (hb i).mul (holder2_bdryDF he hα₀ hα₁ i k)
  have h := h1.add h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have t1 := mul_le_mul_of_nonneg_left hek (mul_nonneg hn hκ)
  exact h.mono (by nlinarith) (by nlinarith)

end ChartCoeff

section Frozen

theorem abs_bilin_stdE_le (B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) (i j : Fin n) :
    |B (stdE i) (stdE j)| ≤ ‖B‖ := by
  have := abs_apply_apply_le_opNorm_mul B (stdE i) (stdE j)
  rwa [norm_stdE, norm_stdE, mul_one, mul_one] at this

theorem abs_clm_stdE_le (ℓ : (E n) →L[ℝ] ℝ) (i : Fin n) : |ℓ (stdE i)| ≤ ‖ℓ‖ := by
  have := ℓ.le_opNorm (stdE i)
  rwa [norm_stdE, mul_one, Real.norm_eq_abs] at this

theorem sum_mul_mul_le_of_abs_le [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ}
    (hA : ∀ i j, |A i j| ≤ κ) (ξ : E n) :
    ∑ i, ∑ j, A i j * ξ i * ξ j ≤ n * n * κ * ‖ξ‖ ^ 2 := by
  have hX : ∀ i j, |ξ i * ξ j| ≤ ‖ξ‖ ^ 2 := fun i j => by
    rw [abs_mul, sq]
    exact mul_le_mul (abs_apply_le_norm ξ i) (abs_apply_le_norm ξ j) (abs_nonneg _)
      (norm_nonneg _)
  have := abs_sum_sum_mul_le (a := fun i j => A i j) (X := fun i j => ξ i * ξ j) hA hX
  have e1 : ∑ i, ∑ j, A i j * ξ i * ξ j = ∑ i, ∑ j, A i j * (ξ i * ξ j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1]
  calc _ ≤ |∑ i, ∑ j, A i j * (ξ i * ξ j)| := le_abs_self _
    _ ≤ n * n * (κ * ‖ξ‖ ^ 2) := this
    _ = n * n * κ * ‖ξ‖ ^ 2 := by ring

theorem frozen_arith {C₆ M N2 K Aw s t κ m : ℝ} (hC₆ : 0 ≤ C₆) (hM0 : 0 ≤ M) (hN0 : 0 ≤ N2)
    (hK0 : 0 ≤ K) (hAw0 : 0 ≤ Aw) (hκ : 0 ≤ κ) (hm : 0 ≤ m) (hs : 0 < s) (hs1 : s ≤ 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) (hst : s ≤ t) :
    C₆ * (M + s ^ 2 * (K + m * m * (2 * κ * t * N2) + m * (κ * N2)) +
        s ^ 2 * t * (K + m * m * (κ * N2 + 2 * κ * t * Aw) + m * (κ * N2 + κ * (2 * N2)))) /
        (s ^ 2 * t) ≤
      C₆ * (2 + 3 * (m * m * κ) + 4 * (m * κ)) * (t * Aw + (M + N2 + K) / s ^ 3) := by
  set p := m * m * κ with hp
  set q := m * κ with hq
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  set F0 := K + 2 * p * t * N2 + q * N2 with hF0
  set F1' := K + p * N2 + 3 * q * N2 with hF1'
  have hF00 : 0 ≤ F0 := by positivity
  have hF1'0 : 0 ≤ F1' := by positivity
  have e0 : M + s ^ 2 * (K + m * m * (2 * κ * t * N2) + m * (κ * N2)) +
      s ^ 2 * t * (K + m * m * (κ * N2 + 2 * κ * t * Aw) + m * (κ * N2 + κ * (2 * N2))) =
      M + s ^ 2 * F0 + s ^ 2 * t * (F1' + 2 * p * t * Aw) := by
    rw [hF0, hF1', hp, hq]; ring
  rw [e0]
  have hs3 : 0 < s ^ 3 := by positivity
  have hs2t : s ^ 3 ≤ s ^ 2 * t := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hst (by positivity)
  have hs3t : s ^ 3 ≤ t := by
    calc s ^ 3 ≤ s ^ 2 * t := hs2t
      _ ≤ 1 * t := mul_le_mul_of_nonneg_right (pow_le_one₀ hs.le hs1) ht0.le
      _ = t := one_mul t
  have hs31 : s ^ 3 ≤ 1 := pow_le_one₀ hs.le hs1
  have e1 : C₆ * (M + s ^ 2 * F0 + s ^ 2 * t * (F1' + 2 * p * t * Aw)) / (s ^ 2 * t) =
      C₆ * (M / (s ^ 2 * t) + F0 / t + F1' + 2 * p * t * Aw) := by
    field_simp
    ring
  rw [e1, mul_assoc C₆ (2 + 3 * p + 4 * q)]
  refine mul_le_mul_of_nonneg_left ?_ hC₆
  have b1 : M / (s ^ 2 * t) ≤ M / s ^ 3 := div_le_div_of_nonneg_left hM0 hs3 hs2t
  have b2 : F0 / t ≤ F0 / s ^ 3 := div_le_div_of_nonneg_left hF00 hs3 hs3t
  have b3 : F1' ≤ F1' / s ^ 3 := le_div_self hF1'0 hs3 hs31
  have hsum : M + F0 + F1' ≤ (2 + 3 * p + 4 * q) * (M + N2 + K) := by
    rw [hF0, hF1']
    have : p * t * N2 ≤ p * N2 := by
      have := mul_le_mul_of_nonneg_left ht1 (mul_nonneg hp0 hN0)
      nlinarith
    nlinarith [mul_nonneg hp0 hM0, mul_nonneg hq0 hM0, mul_nonneg hp0 hK0, mul_nonneg hq0 hK0]
  have hfin : M / s ^ 3 + F0 / s ^ 3 + F1' / s ^ 3 ≤
      (2 + 3 * p + 4 * q) * ((M + N2 + K) / s ^ 3) := by
    rw [← add_div, ← add_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right hsum hs3.le
  have hAw : 2 * p * t * Aw ≤ (2 + 3 * p + 4 * q) * (t * Aw) := by
    have h1 : 2 * p ≤ 2 + 3 * p + 4 * q := by linarith
    have := mul_le_mul_of_nonneg_right h1 (mul_nonneg ht0.le hAw0)
    linarith
  calc M / (s ^ 2 * t) + F0 / t + F1' + 2 * p * t * Aw
      ≤ M / s ^ 3 + F0 / s ^ 3 + F1' / s ^ 3 + 2 * p * t * Aw := by linarith
    _ ≤ (2 + 3 * p + 4 * q) * ((M + N2 + K) / s ^ 3) + (2 + 3 * p + 4 * q) * (t * Aw) :=
        add_le_add hfin hAw
    _ = (2 + 3 * p + 4 * q) * (t * Aw + (M + N2 + K) / s ^ 3) := by ring

/-- **Frozen-coefficient local estimate at the flat boundary (variable coefficients, before
absorption)**: if `linOp a b w = g` on `B_s⁺ = B_s ∩ {⟪x, e⟫ > 0}` (`0 < s ≤ 1`), `w = 0` on
the flat part, the coefficients are `C^α` (constants `θ⁻¹`) on a set `S ⊇ B_s⁺` containing a
point `p`, `‖p‖ ≤ s`, where `a p` is symmetric and `θ`-elliptic, then
`‖w‖_{C^{2,α}(B_{ρs}⁺)} ≤ C (s^α [D²w]_α + (|w|₀ + ‖Dw‖₀ + ‖D²w‖₀ + ‖g‖_α) / s³)`.
(Freeze `a` at `p`, move `(a - a(p)) : D²w + b · Dw` to the right-hand side, and apply the
scaled L6a.) -/
theorem exists_hasC2AlphaBound_halfBall_frozen [NeZero n] {α θ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ e : E n, ‖e‖ = 1 → ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ (S : Set (E n)) (p : E n) (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n)
        (w g : (E n) → ℝ) (Aw M N2 K : ℝ),
      ball (0 : E n) s ∩ upperH e ⊆ S → p ∈ S → ‖p‖ ≤ s →
      (a p).IsSymm → (∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a p i j * ξ i * ξ j) →
      (∀ i j, Holder2 S (fun x => a x i j) α θ⁻¹ θ⁻¹) →
      (∀ i, Holder2 S (fun x => b x i) α θ⁻¹ θ⁻¹) →
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) s ∩ upperH e) w α Aw →
      ContinuousOn w (ball (0 : E n) s ∩ {x | 0 ≤ inner ℝ x e}) →
      (∀ x ∈ ball (0 : E n) s, inner ℝ x e = 0 → w x = 0) →
      (∀ x ∈ ball (0 : E n) s ∩ upperH e, linOp a b w x = g x) →
      Holder2 (ball (0 : E n) s ∩ upperH e) g α K K →
      (∀ x ∈ ball (0 : E n) s ∩ upperH e, |w x| ≤ M) →
      (∀ x ∈ ball (0 : E n) s ∩ upperH e,
        ‖fderiv ℝ w x‖ ≤ N2 ∧ ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ N2) →
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) (ρ * s) ∩ upperH e) w α
        (C * (s ^ α * Aw + (M + N2 + K) / s ^ 3)) := by
  set κ := θ⁻¹ with hκ
  have hκ0 : 0 < κ := inv_pos.2 hθ
  set θ₁ := θ / (n * n + 1) with hθ₁
  have hθ₁0 : 0 < θ₁ := by positivity
  have hθ₁inv : θ₁⁻¹ = (n * n + 1) * κ := by rw [hθ₁, hκ]; field_simp
  have hθ₁le : θ₁ ≤ θ := div_le_self hθ.le (by have := mul_self_nonneg (n : ℝ); linarith)
  obtain ⟨C₆, ρ, hC₆, hρ, hρ1, hL⟩ := exists_hasC2AlphaBound_halfBall_scaled (n := n) hα₀ hα₁
    hθ₁0
  set Cn : ℝ := 2 + 3 * (n * n * κ) + 4 * (n * κ) with hCn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnnκ : 0 ≤ n * n * κ := by positivity
  have hnκ : 0 ≤ n * κ := by positivity
  refine ⟨C₆ * Cn, ρ, by positivity, hρ, hρ1, ?_⟩
  intro e he s hs hs1 S p a b w g Aw M N2 K hVS hpS hps hsym hell ha hb hw hwc hw0 heq hg hM hN
  set V := ball (0 : E n) s ∩ upperH e with hV
  have hVo : IsOpen V := isOpen_ball.inter (isOpen_upperH e)
  have hVc : Convex ℝ V := convex_ball_zero_inter_upperH e s
  -- a point of `V` gives the signs of the constants
  have hy₀ : (s / 2) • e ∈ V := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    · change 0 < inner ℝ ((s / 2) • e) e
      rw [real_inner_smul_left, real_inner_self_eq_one_of_norm_one he, mul_one]; positivity
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ hy₀)
  have hN0 : 0 ≤ N2 := (norm_nonneg _).trans (hN _ hy₀).1
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hg _ hy₀ _ hy₀).1
  have hAw0 : 0 ≤ Aw := (abs_nonneg _).trans (hw.2.2 _ hy₀ _ hy₀).1
  set t := s ^ α with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hs _
  have ht1 : t ≤ 1 := Real.rpow_le_one hs.le hs1 hα₀.le
  have hst : s ≤ t := by
    calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
      _ ≤ s ^ α := Real.rpow_le_rpow_of_exponent_ge hs hs1 hα₁.le
  -- the frozen matrix
  set A : Matrix (Fin n) (Fin n) ℝ := a p with hA
  have hAbd : ∀ i j, |A i j| ≤ κ := fun i j => (ha i j p hpS p hpS).1
  have hell' : ∀ ξ : E n, θ₁ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
      ∑ i, ∑ j, A i j * ξ i * ξ j ≤ θ₁⁻¹ * ‖ξ‖ ^ 2 := fun ξ => by
    refine ⟨(mul_le_mul_of_nonneg_right hθ₁le (by positivity)).trans (hell ξ),
      (sum_mul_mul_le_of_abs_le hAbd ξ).trans ?_⟩
    rw [hθ₁inv]
    have : 0 ≤ κ * ‖ξ‖ ^ 2 := by positivity
    nlinarith
  have hAbd' : ∀ i j, |A i j| ≤ θ₁⁻¹ := fun i j => (hAbd i j).trans (by
    rw [hθ₁inv]; nlinarith)
  -- the right-hand side
  set f : (E n) → ℝ := fun y => g y -
    ∑ i, ∑ j, (a y i j - A i j) * fderiv ℝ (fderiv ℝ w) y (stdE i) (stdE j) -
    ∑ i, b y i * fderiv ℝ w y (stdE i) with hf
  have hfeq : ∀ y ∈ V, ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ w) y (stdE i) (stdE j) = f y := by
    intro y hy
    rw [hf]
    dsimp only
    rw [← heq y hy, linOp]
    simp only [show ∀ i : Fin n, EuclideanSpace.single i (1 : ℝ) = stdE i from fun _ => rfl,
      sub_mul, Finset.sum_sub_distrib]
    ring
  -- Hölder bounds of the pieces on `V`
  have hdist : ∀ y ∈ V, ∀ z ∈ V, dist y z ≤ 2 := fun y hy z hz =>
    dist_le_two_of_mem_ball hs1 hy.1 hz.1
  have hpa : ∀ i j, Holder2 V (fun y => a y i j - A i j) α (2 * κ * t) κ := by
    intro i j y hy z hz
    obtain ⟨-, h1⟩ := ha i j y (hVS hy) p hpS
    obtain ⟨-, h2⟩ := ha i j y (hVS hy) z (hVS hz)
    refine ⟨h1.trans ?_, by rw [sub_sub_sub_cancel_right]; exact h2⟩
    have hyp : dist y p ≤ 2 * s := by
      have := hy.1; rw [mem_ball, dist_zero_right] at this
      calc dist y p ≤ ‖y‖ + ‖p‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
        _ ≤ 2 * s := by linarith
    have h3 : dist y p ^ α ≤ (2 * s) ^ α := Real.rpow_le_rpow dist_nonneg hyp hα₀.le
    rw [Real.mul_rpow (by norm_num) hs.le] at h3
    have h4 : (2 : ℝ) ^ α ≤ 2 := by
      calc (2 : ℝ) ^ α ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα₁.le
        _ = 2 := Real.rpow_one 2
    calc κ * dist y p ^ α ≤ κ * (2 ^ α * t) := mul_le_mul_of_nonneg_left h3 hκ0.le
      _ ≤ κ * (2 * t) := by gcongr
      _ = 2 * κ * t := by ring
  have hD2 : ∀ i j, Holder2 V (fun y => fderiv ℝ (fderiv ℝ w) y (stdE i) (stdE j)) α N2 Aw := by
    intro i j y hy z hz
    refine ⟨(abs_bilin_stdE_le _ i j).trans (hN y hy).2, ?_⟩
    have := abs_bilin_stdE_le (fderiv ℝ (fderiv ℝ w) y - fderiv ℝ (fderiv ℝ w) z) i j
    simp only [sub_apply] at this
    exact this.trans (hw.2.2 y hy z hz).2.2.2
  have hD1 : ∀ i, Holder2 V (fun y => fderiv ℝ w y (stdE i)) α N2 (2 * N2) := by
    intro i y hy z hz
    refine ⟨(abs_clm_stdE_le _ i).trans (hN y hy).1, ?_⟩
    have := abs_clm_stdE_le (fderiv ℝ w y - fderiv ℝ w z) i
    simp only [sub_apply] at this
    refine this.trans ((norm_fderiv_sub_le_of_hess hVo hVc hw.2.1 (fun x hx => (hN x hx).2) hy
      hz).trans ?_)
    rw [← dist_eq_norm]
    have := rpow_two_mul_le dist_nonneg (hdist y hy z hz) hα₀ hα₁.le
    nlinarith
  have hbV : ∀ i, Holder2 V (fun y => b y i) α κ κ := fun i => (hb i).mono_set hVS
  have hT2 := Holder2.sum (s := V) (α := α) Finset.univ
    (F := fun i y => ∑ j, (a y i j - A i j) * fderiv ℝ (fderiv ℝ w) y (stdE i) (stdE j))
    (Mi := fun _ => ∑ _j : Fin n, 2 * κ * t * N2)
    (Hi := fun _ => ∑ _j : Fin n, (κ * N2 + 2 * κ * t * Aw))
    fun i _ => Holder2.sum Finset.univ fun j _ => (hpa i j).mul (hD2 i j)
  have hT3 := Holder2.sum (s := V) (α := α) Finset.univ
    (F := fun i y => b y i * fderiv ℝ w y (stdE i)) (Mi := fun _ => κ * N2)
    (Hi := fun _ => κ * N2 + κ * (2 * N2)) fun i _ => (hbV i).mul (hD1 i)
  have hfH := (hg.sub hT2).sub hT3
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hfH
  set F0 := K + n * n * (2 * κ * t * N2) + n * (κ * N2) with hF0
  set F1 := K + n * n * (κ * N2 + 2 * κ * t * Aw) + n * (κ * N2 + κ * (2 * N2)) with hF1
  have hF00 : 0 ≤ F0 := by positivity
  have hF10 : 0 ≤ F1 := by positivity
  have hfH' : Holder2 V f α F0 F1 :=
    hfH.mono (le_of_eq (by rw [hF0]; ring)) (le_of_eq (by rw [hF1]; ring))
  have hres := hL e he s hs hs1 A w f M F0 F1 hsym hell' hAbd' ⟨Aw, hw⟩ hwc hw0 hfeq hF00 hF10
    hfH' hM
  refine hasC2AlphaBound_mono_const hres ?_
  rw [hF0, hF1, hCn]
  exact frozen_arith hC₆ hM0 hN0 hK0 hAw0 hκ0.le hn0 hs hs1 ht0 ht1 hst

end Frozen

section ChartEllipt

variable {e : E n}

theorem norm_bdryDF_self (he : ‖e‖ = 1) (ξ : E n) : ‖bdryDF e e ξ‖ = ‖ξ‖ := by
  rw [bdryDF_apply]
  have h : ‖ξ - inner ℝ (e + e) ξ • e‖ ^ 2 = ‖ξ‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, real_inner_self_eq_one_of_norm_one he, real_inner_comm e ξ]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem sum_bdryDF_stdE_mul (e ξ : E n) (i : Fin n) :
    ∑ k, bdryDF e e (stdE i) k * ξ k = bdryDF e e ξ i := by
  have h1 : ∑ k, (stdE i : E n) k * ξ k = ξ i := by
    rw [← inner_eq_sum_mul, inner_stdE]
  have h2 : ∑ k, bdryDF e e (stdE i) k * ξ k =
      ∑ k, (stdE i : E n) k * ξ k - (e i + e i) * ∑ k, e k * ξ k := by
    simp only [bdryDF_stdE_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2, h1, bdryDF_apply]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_eq_sum_mul, PiLp.add_apply,
    add_mul, Finset.sum_add_distrib]
  ring

/-- The frozen chart coefficients at the boundary point: `∑ (chartA a F e)ₖₗ ξₖ ξₗ =
∑ aᵢⱼ(e) ηᵢ ηⱼ` with `η = D bdryF(e) ξ` (a reflection, `‖η‖ = ‖ξ‖`). -/
theorem sum_chartA_bdryF_self (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (ξ : E n) :
    ∑ k, ∑ l, chartA a (bdryF e) e k l * ξ k * ξ l =
      ∑ i, ∑ j, a e i j * bdryDF e e ξ i * bdryDF e e ξ j := by
  simp only [chartA_bdryF, Finset.sum_mul]
  rw [sum_four_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_bdryDF_stdE_mul e ξ i, ← sum_bdryDF_stdE_mul e ξ j, mul_assoc, Finset.sum_mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem chartA_isSymm {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {F : (E n) → E n} {x : E n}
    (h : (a x).IsSymm) : (chartA a F x).IsSymm := Matrix.IsSymm.ext fun k l => by
  simp only [chartA, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h.apply i j]; ring

end ChartEllipt

section BallBdry

theorem norm_fderiv_fderiv_bdryF_sub {e : E n} (x y : E n) :
    ‖fderiv ℝ (fderiv ℝ (bdryF e)) x - fderiv ℝ (fderiv ℝ (bdryF e)) y‖ = 0 := by
  rw [fderiv_fderiv_bdryF_sub]; exact ContinuousLinearMap.opNorm_zero

theorem bdry_local_arith {KF C₁ Kc L N0 N2 K Au r : ℝ} {α : ℝ} (hα : 0 ≤ α) (hKF : 0 ≤ KF)
    (hC₁ : 0 ≤ C₁) (hKc : 0 ≤ Kc) (hL : 1 ≤ L) (hN0 : 0 ≤ N0) (hN2 : 0 ≤ N2) (hK : 0 ≤ K)
    (hAu : 0 ≤ Au) (hr : 0 < r) :
    KF * (C₁ * ((r / 4) ^ α * (Kc * Au) + (N0 + (L * L + L) * N2 + K * L) / (r / 4) ^ 3)) ≤
      KF * C₁ * (Kc + 64 * (L * L + L + 1)) * (r ^ α * Au + (N0 + N2 + K) / r ^ 3) := by
  rw [mul_assoc KF C₁, mul_assoc KF, mul_assoc C₁]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC₁) hKF
  have h1 : (r / 4) ^ α ≤ r ^ α := Real.rpow_le_rpow (by positivity) (by linarith) hα
  have hr3 : 0 < r ^ 3 := by positivity
  have h2 : (N0 + (L * L + L) * N2 + K * L) / (r / 4) ^ 3 =
      64 * (N0 + (L * L + L) * N2 + K * L) / r ^ 3 := by
    field_simp; ring
  have hLL : 0 ≤ L * L := mul_nonneg (by linarith) (by linarith)
  have h3 : N0 + (L * L + L) * N2 + K * L ≤ (L * L + L + 1) * (N0 + N2 + K) := by
    have e : (L * L + L + 1) * (N0 + N2 + K) - (N0 + (L * L + L) * N2 + K * L) =
        (L * L + L) * N0 + N2 + K * (L * L + 1) := by ring
    have : 0 ≤ (L * L + L) * N0 + N2 + K * (L * L + 1) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ L * L + L) hN0
      have := mul_nonneg hK (by linarith : (0 : ℝ) ≤ L * L + 1)
      linarith
    linarith
  have h4 : 64 * (N0 + (L * L + L) * N2 + K * L) / r ^ 3 ≤
      64 * (L * L + L + 1) * ((N0 + N2 + K) / r ^ 3) := by
    calc 64 * (N0 + (L * L + L) * N2 + K * L) / r ^ 3
        ≤ 64 * ((L * L + L + 1) * (N0 + N2 + K)) / r ^ 3 := by gcongr
      _ = 64 * (L * L + L + 1) * ((N0 + N2 + K) / r ^ 3) := by ring
  have h5 : (r / 4) ^ α * (Kc * Au) ≤ Kc * (r ^ α * Au) := by
    calc (r / 4) ^ α * (Kc * Au) ≤ r ^ α * (Kc * Au) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Kc * (r ^ α * Au) := by ring
  have hX : 0 ≤ r ^ α * Au := by positivity
  have hY : 0 ≤ (N0 + N2 + K) / r ^ 3 := by positivity
  rw [h2]
  nlinarith

theorem chart_const_le {m κ L : ℝ} (hm : 0 ≤ m) (hκ : 0 ≤ κ) (hL : 1 ≤ L) :
    m * m * (9 * κ) ≤ 21 * (m * m + 1) * L * κ ∧
      m * m * (21 * κ) * L ≤ 21 * (m * m + 1) * L * κ ∧
      m * (4 * κ) ≤ 21 * (m * m + 1) * L * κ ∧
      m * (6 * κ) * L ≤ 21 * (m * m + 1) * L * κ := by
  have hmm : 0 ≤ m * m := mul_nonneg hm hm
  have hm1 : m ≤ m * m + 1 := by nlinarith [sq_nonneg (m - 1)]
  have hLκ : 0 ≤ L * κ := mul_nonneg (by linarith) hκ
  have hκL : κ ≤ L * κ := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : m * m * (9 * κ) ≤ 21 * (m * m + 1) * κ := by nlinarith [mul_nonneg hmm hκ]
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 21) (by linarith : 0 ≤ m * m + 1)) hκ]
  · nlinarith [mul_nonneg hmm hLκ]
  · have : m * (4 * κ) ≤ 21 * (m * m + 1) * κ := by nlinarith [mul_nonneg hm hκ]
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 21) (by linarith : 0 ≤ m * m + 1)) hκ]
  · nlinarith [mul_nonneg hm hLκ, mul_nonneg hmm hLκ]

/-- **Local `C^{2,α}` estimate at the boundary of the unit ball (before absorption)**: near a
boundary point `e`, at scale `r ≤ 1`,
`‖u‖_{C^{2,α}(B ∩ B_{cr}(e))} ≤ C (r^α ‖u‖_{C^{2,α}(B)} + (|u|₀ + ‖Du‖₀ + ‖D²u‖₀ + ‖h‖_α) / r³)`
for `linOp a b u = h` in `B`, `u = 0` on `∂B`, with `C, c` independent of `e`, `r`, `u`.
Proof: flatten by `bdryF e`, apply `exists_hasC2AlphaBound_halfBall_frozen` to
`w = u ∘ bdryG e` (coefficients `chartA`, `chartB`, frozen at `e`), and pull back. -/
theorem exists_hasC2AlphaBound_ball_bdry_local [NeZero n] {α θ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ ∀ e : E n, ‖e‖ = 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ (a : (E n) → Matrix (Fin n) (Fin n) ℝ) (b : (E n) → E n) (u h : (E n) → ℝ)
        (Au N0 N2 K : ℝ),
      (∀ x ∈ closedBall (0 : E n) 1, (a x).IsSymm) →
      (∀ x ∈ closedBall (0 : E n) 1, ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ i j, CAlphaBound (closedBall (0 : E n) 1) (fun x => a x i j) α θ⁻¹) →
      (∀ i, CAlphaBound (closedBall (0 : E n) 1) (fun x => b x i) α θ⁻¹) →
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1) u α Au →
      ContinuousOn u (closedBall (0 : E n) 1) → (∀ x : E n, ‖x‖ = 1 → u x = 0) →
      (∀ x ∈ ball (0 : E n) 1, linOp a b u x = h x) → CAlphaBound (ball (0 : E n) 1) h α K →
      (∀ x ∈ ball (0 : E n) 1, |u x| ≤ N0) →
      (∀ x ∈ ball (0 : E n) 1, ‖fderiv ℝ u x‖ ≤ N2 ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ N2) →
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) 1 ∩ ball e (c * r)) u α
        (C * (r ^ α * Au + (N0 + N2 + K) / r ^ 3)) := by
  obtain ⟨L, hL1, hLb⟩ := exists_bdryG_bounds (n := n)
  set κ := θ⁻¹ with hκ
  have hκ0 : 0 < κ := inv_pos.2 hθ
  have hL0 : 0 < L := by linarith
  set θ₂ := θ / (21 * (n * n + 1) * L) with hθ₂
  have hθ₂0 : 0 < θ₂ := by positivity
  have hθ₂inv : θ₂⁻¹ = 21 * (n * n + 1) * L * κ := by rw [hθ₂, hκ]; field_simp
  have hθ₂le : θ₂ ≤ θ := div_le_self hθ.le (by
    have := mul_self_nonneg (n : ℝ)
    have : (1 : ℝ) ≤ 21 * (n * n + 1) := by linarith
    nlinarith)
  obtain ⟨C₁, ρ, hC₁, hρ, hρ1, hF⟩ := exists_hasC2AlphaBound_halfBall_frozen (n := n) hα₀ hα₁
    hθ₂0
  set Kc : ℝ := 2 * max 1 L ^ 3 + 3 * max 1 L ^ 2 * 1 ^ (1 - α) with hKc
  set KF : ℝ := 2 * max 1 3 ^ 3 + 3 * max 1 3 ^ 2 * 2 ^ (1 - α) with hKF
  refine ⟨KF * C₁ * (Kc + 64 * (L * L + L + 1)), ρ / 12, by positivity, by positivity,
    by linarith, ?_⟩
  intro e he r hr hr1 a b u h Au N0 N2 K hsym hell ha hb hu huc hu0 heq hh hN0 hN
  obtain ⟨hGc, hGb⟩ := hLb e he
  have h0B : (0 : E n) ∈ ball (0 : E n) 1 := by simp
  have hAu0 : 0 ≤ Au := (abs_nonneg _).trans (hu.2.2 0 h0B 0 h0B).1
  have hN00 : 0 ≤ N0 := (abs_nonneg _).trans (hN0 0 h0B)
  have hN20 : 0 ≤ N2 := (norm_nonneg _).trans (hN 0 h0B).1
  have hK0 : 0 ≤ K := hh.nonneg h0B
  set G := bdryG e with hGdef
  set F := bdryF e with hFdef
  set V₀ := ball (0 : E n) (1 / 4) ∩ upperH e with hV₀
  have hV₀o : IsOpen V₀ := isOpen_ball.inter (isOpen_upperH e)
  set S := ball (0 : E n) (1 / 4) ∩ {x | 0 ≤ inner ℝ x e} with hS
  have hq : ∀ y ∈ ball (0 : E n) (1 / 4), 0 < bdryQ e y := fun y hy =>
    bdryQ_pos he (by rw [mem_ball, dist_zero_right] at hy; linarith)
  have hGS : ∀ y ∈ S, G y ∈ closedBall (0 : E n) 1 := fun y hy => by
    have h1 := norm_sq_bdryG he (hq y hy.1).le
    have h2 : (0 : ℝ) ≤ inner ℝ y e := hy.2
    rw [mem_closedBall, dist_zero_right]
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [h1]; linarith)
  have hGV : ∀ y ∈ V₀, G y ∈ ball (0 : E n) 1 := fun y hy => by
    have h1 := norm_sq_bdryG he (hq y hy.1).le
    have h2 : (0 : ℝ) < inner ℝ y e := hy.2
    rw [mem_ball, dist_zero_right]
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [h1]; linarith)
  have hGe : ∀ y ∈ V₀, 0 < inner ℝ (G y) e := fun y hy => by
    rw [inner_bdryG he]; exact Real.sqrt_pos.2 (hq y hy.1)
  have hGlip : ∀ y ∈ ball (0 : E n) (1 / 4), ∀ z ∈ ball (0 : E n) (1 / 4),
      dist (G y) (G z) ≤ L * dist y z := fun y hy z hz => by
    rw [dist_eq_norm, dist_eq_norm]; exact ((hGb y hy).2.2 z hz).1
  -- `w = u ∘ G`
  set w : (E n) → ℝ := fun y => u (G y) with hw
  have hwreg : MongeAmpere.HasC2AlphaBound V₀ w α (Kc * Au) := by
    have := hasC2AlphaBound_comp (D := 1) (L := L) hα₀ hα₁.le hV₀o
      (convex_ball_zero_inter_upperH e _) (fun y hy z hz => by
        have h1 := hy.1; have h2 := hz.1
        rw [mem_ball, dist_zero_right] at h1 h2
        calc dist y z ≤ ‖y‖ + ‖z‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
          _ ≤ 1 := by linarith) hu ((hGc.of_le (by norm_num)).mono inter_subset_left)
      (fun y hy => hGV y hy) (fun y hy => (hGb y hy.1).1) (fun y hy => (hGb y hy.1).2.1)
      (fun y hy z hz => by
        refine ((hGb y hy.1).2.2 z hz.1).2.trans ?_
        rw [← dist_eq_norm]
        have hd : dist y z ≤ 1 := by
          have h1 := hy.1; have h2 := hz.1
          rw [mem_ball, dist_zero_right] at h1 h2
          calc dist y z ≤ ‖y‖ + ‖z‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
            _ ≤ 1 := by linarith
        have := le_rpow_mul_rpow dist_nonneg hd hα₀ hα₁.le
        rw [Real.one_rpow, one_mul] at this
        exact mul_le_mul_of_nonneg_left this hL0.le)
    exact this
  have hwD : ∀ y ∈ V₀, ‖fderiv ℝ w y‖ ≤ (L * L + L) * N2 ∧
      ‖fderiv ℝ (fderiv ℝ w) y‖ ≤ (L * L + L) * N2 := by
    intro y hy
    have hGy := hGV y hy
    have hG2 : ContDiffOn ℝ 2 G V₀ := (hGc.of_le (by norm_num)).mono inter_subset_left
    have h1 := fderiv_comp_eq isOpen_ball hV₀o hu.2.1 hG2 (fun z hz => hGV z hz) hy
    have hDG := (hGb y hy.1).1
    have hD2G := (hGb y hy.1).2.1
    refine ⟨?_, ?_⟩
    · rw [h1]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have := mul_le_mul (hN _ hGy).1 hDG (norm_nonneg _) hN20
      refine this.trans ?_
      rw [add_mul, mul_comm N2 L]
      linarith [mul_nonneg (mul_nonneg hL0.le hL0.le) hN20]
    · refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v z => ?_
      rw [fderiv_fderiv_comp_apply isOpen_ball hV₀o hu.2.1 hG2 (fun z hz => hGV z hz) hy,
        Real.norm_eq_abs]
      have t1 : |fderiv ℝ (fderiv ℝ u) (G y) (fderiv ℝ G y v) (fderiv ℝ G y z)| ≤
          N2 * (L * ‖v‖) * (L * ‖z‖) :=
        (abs_apply_apply_le_opNorm_mul _ _ _).trans (by
          gcongr
          · exact (hN _ hGy).2
          · exact norm_apply_le_of_le hDG v
          · exact norm_apply_le_of_le hDG z)
      have t2 : |fderiv ℝ u (G y) (fderiv ℝ (fderiv ℝ G) y v z)| ≤ N2 * (L * ‖v‖ * ‖z‖) := by
        rw [← Real.norm_eq_abs]
        refine ((fderiv ℝ u (G y)).le_opNorm _).trans ?_
        gcongr
        · exact (hN _ hGy).1
        · exact ((fderiv ℝ (fderiv ℝ G) y).le_opNorm₂ v z).trans (by gcongr)
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ N2 * (L * ‖v‖) * (L * ‖z‖) + N2 * (L * ‖v‖ * ‖z‖) := add_le_add t1 t2
        _ = (L * L + L) * N2 * ‖v‖ * ‖z‖ := by ring
  -- transformed coefficients
  set a' : (E n) → Matrix (Fin n) (Fin n) ℝ := fun y => chartA a F (G y) with ha'def
  set b' : (E n) → E n := fun y => chartB a b F (G y) with hb'def
  have hS0 : (0 : E n) ∈ S := ⟨by simp, by simp⟩
  have hSG : ∀ y ∈ S, ∀ z ∈ S, dist (G y) (G z) ≤ L * dist y z := fun y hy z hz =>
    hGlip y hy.1 z hz.1
  obtain ⟨c1, c2, c3, c4⟩ := chart_const_le (Nat.cast_nonneg n) hκ0.le hL1
  have ha' : ∀ i j, Holder2 S (fun y => a' y i j) α θ₂⁻¹ θ₂⁻¹ := by
    intro i j
    have := (holder2_chartA he hα₀ hα₁.le (fun i j => Holder2.of_cAlphaBound (ha i j)) i j).comp
      hα₀.le hα₁.le (by positivity) hL1 hGS hSG
    rw [hθ₂inv]
    exact this.mono c1 c2
  have hb' : ∀ i, Holder2 S (fun y => b' y i) α θ₂⁻¹ θ₂⁻¹ := by
    intro i
    have := (holder2_chartB he hα₀ hα₁.le hκ0.le (fun i j => Holder2.of_cAlphaBound (ha i j))
      (fun i => Holder2.of_cAlphaBound (hb i)) i).comp hα₀.le hα₁.le (by positivity) hL1 hGS hSG
    rw [hθ₂inv]
    exact this.mono c3 c4
  have hG0 : G 0 = e := bdryG_zero
  have he1 : e ∈ closedBall (0 : E n) 1 := by simp [he]
  have hsym0 : (a' 0).IsSymm := by
    change (chartA a F (G 0)).IsSymm
    rw [hG0]; exact chartA_isSymm (hsym e he1)
  have hell0 : ∀ ξ : E n, θ₂ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a' 0 i j * ξ i * ξ j := fun ξ => by
    change θ₂ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, chartA a F (G 0) i j * ξ i * ξ j
    rw [hG0, sum_chartA_bdryF_self]
    have := hell e he1 (bdryDF e e ξ)
    rw [norm_bdryDF_self he] at this
    exact (mul_le_mul_of_nonneg_right hθ₂le (by positivity)).trans this
  -- the equation for `w`
  set s := r / 4 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by linarith
  have hsq : s ≤ 1 / 4 := by linarith
  set V := ball (0 : E n) s ∩ upperH e with hV
  have hVV₀ : V ⊆ V₀ := inter_subset_inter_left _ (ball_subset_ball hsq)
  have hVS : V ⊆ S := fun y hy => ⟨ball_subset_ball hsq hy.1, by
    change 0 ≤ inner ℝ y e; exact le_of_lt hy.2⟩
  set O := ball (0 : E n) 1 ∩ upperH e ∩ F ⁻¹' V₀ with hO
  have hOo : IsOpen O := (isOpen_ball.inter (isOpen_upperH e)).inter
    (hV₀o.preimage contDiff_bdryF.continuous)
  have hwF : ∀ x ∈ O, u x = w (F x) := fun x hx => by
    simp only [hw, hFdef, hGdef]; rw [bdryG_bdryF he (le_of_lt hx.1.2)]
  have hweq : ∀ y ∈ V, linOp a' b' w y = h (G y) := by
    intro y hy
    have hy₀ := hVV₀ hy
    have hGO : G y ∈ O := ⟨⟨hGV y hy₀, hGe y hy₀⟩, by
      change F (G y) ∈ V₀; rw [hFdef, hGdef, bdryF_bdryG he (hq y hy₀.1).le]; exact hy₀⟩
    have hFG : F (G y) = y := bdryF_bdryG he (hq y hy₀.1).le
    rw [← heq _ (hGV y hy₀)]
    have hev : u =ᶠ[𝓝 (G y)] fun x => w (F x) := by
      filter_upwards [hOo.mem_nhds hGO] with x hx using hwF x hx
    rw [linOp_congr_of_eventuallyEq a b hev, linOp_comp hV₀o hOo hwreg.2.1
      (contDiff_bdryF.of_le le_top).contDiffOn (fun x hx => hx.2) a b hGO]
    have hFG' : bdryF e (G y) = y := hFG
    simp only [hFG']
    rfl
  -- apply the frozen estimate
  have hhG : Holder2 V (fun y => h (G y)) α (K * L) (K * L) := by
    have := (Holder2.of_cAlphaBound hh).comp hα₀.le hα₁.le hK0 hL1 (fun y hy => hGV y (hVV₀ hy))
      (fun y hy z hz => hGlip y (hVV₀ hy).1 z (hVV₀ hz).1)
    exact this.mono (le_mul_of_one_le_right hK0 hL1) le_rfl
  have hwc : ContinuousOn w (ball (0 : E n) s ∩ {x | 0 ≤ inner ℝ x e}) :=
    huc.comp ((hGc.continuousOn).mono fun y hy => ball_subset_ball hsq hy.1)
      fun y hy => hGS y ⟨ball_subset_ball hsq hy.1, hy.2⟩
  have hw0 : ∀ y ∈ ball (0 : E n) s, inner ℝ y e = 0 → w y = 0 := fun y hy hy0 => by
    have hy' := ball_subset_ball hsq hy
    have h1 := norm_sq_bdryG he (hq y hy').le
    rw [hy0, mul_zero, sub_zero] at h1
    exact hu0 _ ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1)
  have hres := hF e he s hs0 hs1 S 0 a' b' w (fun y => h (G y)) (Kc * Au) N0
    ((L * L + L) * N2) (K * L) hVS hS0 (by rw [norm_zero]; positivity) hsym0 hell0 ha' hb'
    (hasC2AlphaBound_mono_set hwreg (isOpen_ball.inter (isOpen_upperH e)) hVV₀) hwc hw0 hweq hhG
    (fun y hy => hN0 _ (hGV y (hVV₀ hy))) (fun y hy => hwD y (hVV₀ hy))
  -- pull back by `F`
  set Vx := ball (0 : E n) 1 ∩ ball e (ρ / 12 * r) with hVx
  have hVxo : IsOpen Vx := isOpen_ball.inter isOpen_ball
  have hFVx : MapsTo F Vx (ball (0 : E n) (ρ * s) ∩ upperH e) := fun x hx => by
    have hx1 : ‖x‖ ≤ 1 := by have := hx.1; rw [mem_ball, dist_zero_right] at this; linarith
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right]
      have h2 := hx.2; rw [mem_ball, dist_eq_norm] at h2
      calc ‖F x‖ ≤ 3 * ‖x - e‖ := norm_bdryF_le he hx1
        _ < 3 * (ρ / 12 * r) := by linarith
        _ = ρ * s := by rw [hs]; ring
    · change 0 < inner ℝ (F x) e
      rw [hFdef, inner_bdryF he]
      have := hx.1; rw [mem_ball, dist_zero_right] at this
      have := (pow_lt_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).2 this
      linarith
  have hpb := hasC2AlphaBound_comp (D := 2) (L := 3) hα₀ hα₁.le hVxo
    ((convex_ball _ _).inter (convex_ball _ _))
    (fun y hy z hz => dist_le_two_of_mem_ball le_rfl hy.1 hz.1) hres
    (contDiff_bdryF.of_le le_top).contDiffOn hFVx (fun x hx => by
      rw [fderiv_bdryF]
      refine (norm_bdryDF_le he x).trans ?_
      have := hx.1; rw [mem_ball, dist_zero_right] at this; linarith)
    (fun x _ => (norm_fderiv_fderiv_bdryF_le he x).trans (by norm_num))
    (fun x _ z _ => by
      rw [norm_fderiv_fderiv_bdryF_sub]; positivity)
  have hpb' := hasC2AlphaBound_congr hpb (w := u) fun x hx => by
    have h2 := hx.2; rw [mem_ball, dist_eq_norm] at h2
    have hxe : 0 ≤ inner ℝ x e := by
      have h3 : inner ℝ x e = 1 + inner ℝ (x - e) e := by
        rw [inner_sub_left, real_inner_self_eq_one_of_norm_one he]; ring
      have h4 : |inner ℝ (x - e) e| ≤ ‖x - e‖ := by
        have := abs_real_inner_le_norm (x - e) e; rwa [he, mul_one] at this
      have : ρ / 12 * r ≤ 1 := by
        calc ρ / 12 * r ≤ 1 * 1 := mul_le_mul (by linarith) hr1 hr.le zero_le_one
          _ = 1 := one_mul 1
      rw [h3]; linarith [(abs_le.1 h4).1]
    simp only [hw, hGdef]; rw [bdryG_bdryF he hxe]
  refine hasC2AlphaBound_mono_const hpb' ?_
  exact bdry_local_arith hα₀.le (by positivity) hC₁ (by positivity) hL1 hN00 hN20 hK0 hAu0 hr

end BallBdry

end MongeAmpere

end
