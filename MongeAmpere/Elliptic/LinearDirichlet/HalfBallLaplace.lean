/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.OddReflection
public import MongeAmpere.Elliptic.LinearDirichlet.BoundaryLift
public import MongeAmpere.Elliptic.LinearDirichlet.InteriorSchauderRhs
import MongeAmpere.Elliptic.LinearDirichlet.PolynomialApproximation
import MongeAmpere.Elliptic.LinearDirichlet.C2AlphaComposition

/-!
# The half-ball Schauder estimate for `Δ` with zero flat data

Step L5d of the linear Schauder theory used in the continuity method for (F7).
For a unit vector `e`, `u ∈ C^{2,α}` on `B₁⁺ = B₁ ∩ {⟪x, e⟫ > 0}`, continuous up to the flat
part `T` with `u = 0` on `T` and `Δu = f` on `B₁⁺`:
`‖u‖_{C^{2,α}(B_{1/2}⁺)} ≤ C (|u|_{0,B₁⁺} + ‖f‖_{C^α(B₁⁺)})`.
Route: Hölder extension of `f` (L4), lifting `liftQ` (L5b), odd reflection (L5c), interior
estimate with `a = I` (L5a) on `B₁`.

## Main results

* `hasC2AlphaBound_mono_const`, `hasC2AlphaBound_mono_set`, `hasC2AlphaBound_congr`,
  `hasC2AlphaBound_add`, `hasC2AlphaBound_sub`: calculus of the `C^{2,α}` bound `HasC2AlphaBound`.
* `exists_hasC2AlphaBound_halfBall_laplace`: the half-ball estimate.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

section C2Alpha

variable {V W : Set (E n)} {u w : (E n) → ℝ} {α A B : ℝ}

theorem hasC2AlphaBound_mono_const (h : MongeAmpere.HasC2AlphaBound V u α A)
    (hAB : A ≤ B) : MongeAmpere.HasC2AlphaBound V u α B := by
  obtain ⟨hV, hu, hb⟩ := h
  refine ⟨hV, hu, fun x hx y hy => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hb x hx y hy
  exact ⟨b1.trans hAB, b2.trans hAB, b3.trans hAB,
    b4.trans (mul_le_mul_of_nonneg_right hAB (Real.rpow_nonneg dist_nonneg _))⟩

theorem hasC2AlphaBound_mono_set (h : MongeAmpere.HasC2AlphaBound V u α A)
    (hW : IsOpen W) (hWV : W ⊆ V) : MongeAmpere.HasC2AlphaBound W u α A := by
  obtain ⟨hV, hu, hb⟩ := h
  exact ⟨hW, hu.mono hWV, fun x hx y hy => hb x (hWV hx) y (hWV hy)⟩

theorem hasC2AlphaBound_congr (h : MongeAmpere.HasC2AlphaBound V u α A)
    (huw : EqOn u w V) : MongeAmpere.HasC2AlphaBound V w α A := by
  obtain ⟨hV, hu, hb⟩ := h
  have e1 : ∀ x ∈ V, w =ᶠ[𝓝 x] u := fun x hx => by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact (huw hy).symm
  have e2 : ∀ x ∈ V, fderiv ℝ (fderiv ℝ w) x = fderiv ℝ (fderiv ℝ u) x := fun x hx => by
    have : fderiv ℝ w =ᶠ[𝓝 x] fderiv ℝ u := by
      filter_upwards [hV.mem_nhds hx] with y hy
      exact (e1 y hy).fderiv_eq
    exact this.fderiv_eq
  refine ⟨hV, hu.congr fun x hx => (huw hx).symm, fun x hx y hy => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hb x hx y hy
  rw [← huw hx, (e1 x hx).fderiv_eq, e2 x hx, e2 y hy]
  exact ⟨b1, b2, b3, b4⟩

theorem hasC2AlphaBound_add (h₁ : MongeAmpere.HasC2AlphaBound V u α A)
    (h₂ : MongeAmpere.HasC2AlphaBound V w α B) :
    MongeAmpere.HasC2AlphaBound V (fun x => u x + w x) α (A + B) := by
  obtain ⟨hV, hu, hbu⟩ := h₁
  obtain ⟨-, hw, hbw⟩ := h₂
  have hdu : ∀ x ∈ V, DifferentiableAt ℝ u x := fun x hx =>
    (hu.differentiableOn (by norm_num)).differentiableAt (hV.mem_nhds hx)
  have hdw : ∀ x ∈ V, DifferentiableAt ℝ w x := fun x hx =>
    (hw.differentiableOn (by norm_num)).differentiableAt (hV.mem_nhds hx)
  have hddu : ∀ x ∈ V, DifferentiableAt ℝ (fderiv ℝ u) x := fun x hx =>
    ((hu.fderiv_of_isOpen hV (m := 1) (by norm_num)).differentiableOn (by norm_num))
      |>.differentiableAt (hV.mem_nhds hx)
  have hddw : ∀ x ∈ V, DifferentiableAt ℝ (fderiv ℝ w) x := fun x hx =>
    ((hw.fderiv_of_isOpen hV (m := 1) (by norm_num)).differentiableOn (by norm_num))
      |>.differentiableAt (hV.mem_nhds hx)
  have e1 : ∀ x ∈ V, fderiv ℝ (fun x => u x + w x) x = fderiv ℝ u x + fderiv ℝ w x :=
    fun x hx => fderiv_add (hdu x hx) (hdw x hx)
  have e2 : ∀ x ∈ V, fderiv ℝ (fderiv ℝ (fun x => u x + w x)) x =
      fderiv ℝ (fderiv ℝ u) x + fderiv ℝ (fderiv ℝ w) x := fun x hx => by
    have : fderiv ℝ (fun x => u x + w x) =ᶠ[𝓝 x] fun y => fderiv ℝ u y + fderiv ℝ w y := by
      filter_upwards [hV.mem_nhds hx] with y hy
      exact e1 y hy
    rw [this.fderiv_eq]
    exact fderiv_add (hddu x hx) (hddw x hx)
  refine ⟨hV, hu.add hw, fun x hx y hy => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hbu x hx y hy
  obtain ⟨b1, b2, b3, b4⟩ := hbw x hx y hy
  rw [e1 x hx, e2 x hx, e2 y hy]
  refine ⟨(abs_add_le _ _).trans (add_le_add a1 b1),
    (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add a2 b2),
    (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add a3 b3), ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add a4 b4)

theorem hasC2AlphaBound_neg' (h : MongeAmpere.HasC2AlphaBound V u α A) :
    MongeAmpere.HasC2AlphaBound V (fun x => -u x) α A := by
  obtain ⟨hV, hu, hb⟩ := h
  have h1 : fderiv ℝ (fun x => -u x) = fun x => -fderiv ℝ u x := funext fun x => fderiv_neg
  have h2 : fderiv ℝ (fderiv ℝ (fun x => -u x)) = fun x => -fderiv ℝ (fderiv ℝ u) x := by
    rw [h1]; exact funext fun x => fderiv_neg
  refine ⟨hV, hu.neg, fun x hx y hy => ?_⟩
  obtain ⟨b1, b2, b3, b4⟩ := hb x hx y hy
  refine ⟨by rw [abs_neg]; exact b1, ?_, ?_, ?_⟩
  · rw [h1]; dsimp only; rw [ContinuousLinearMap.opNorm_neg]; exact b2
  · rw [h2]; dsimp only; rw [ContinuousLinearMap.opNorm_neg]; exact b3
  · rw [h2]; dsimp only
    rw [neg_sub_neg, ← ContinuousLinearMap.opNorm_neg, neg_sub]; exact b4

theorem hasC2AlphaBound_sub (h₁ : MongeAmpere.HasC2AlphaBound V u α A)
    (h₂ : MongeAmpere.HasC2AlphaBound V w α B) :
    MongeAmpere.HasC2AlphaBound V (fun x => u x - w x) α (A + B) := by
  have := hasC2AlphaBound_add h₁ (hasC2AlphaBound_neg' h₂)
  simpa [sub_eq_add_neg] using this

end C2Alpha

theorem sum_one_mul_mul (ξ : E n) :
    ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j * ξ i * ξ j = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Matrix.one_apply, Real.norm_eq_abs, sq]

theorem sum_one_mul_apply (Bm : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) :
    ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j * Bm (stdE i) (stdE j) =
      ∑ i, Bm (stdE i) (stdE i) := by
  simp [Matrix.one_apply]

theorem fderiv_fderiv_sub_of_isOpen {V : Set (E n)} (hV : IsOpen V) {u w : (E n) → ℝ}
    (hu : ContDiffOn ℝ 2 u V) (hw : ContDiffOn ℝ 2 w V) {x : E n} (hx : x ∈ V) :
    fderiv ℝ (fderiv ℝ (fun y => u y - w y)) x =
      fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ w) x := by
  have hdu : ∀ y ∈ V, DifferentiableAt ℝ u y := fun y hy =>
    (hu.differentiableOn (by norm_num)).differentiableAt (hV.mem_nhds hy)
  have hdw : ∀ y ∈ V, DifferentiableAt ℝ w y := fun y hy =>
    (hw.differentiableOn (by norm_num)).differentiableAt (hV.mem_nhds hy)
  have this : fderiv ℝ (fun y => u y - w y) =ᶠ[𝓝 x] fun y => fderiv ℝ u y - fderiv ℝ w y := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact fderiv_sub (hdu y hy) (hdw y hy)
  rw [this.fderiv_eq]
  exact fderiv_sub
    (((hu.fderiv_of_isOpen hV (m := 1) (by norm_num)).differentiableOn (by norm_num))
      |>.differentiableAt (hV.mem_nhds hx))
    (((hw.fderiv_of_isOpen hV (m := 1) (by norm_num)).differentiableOn (by norm_num))
      |>.differentiableAt (hV.mem_nhds hx))

theorem norm_stdE (i : Fin n) : ‖(stdE i : E n)‖ = 1 := by simp [stdE]

theorem abs_sum_sum_mul_le {a X : Fin n → Fin n → ℝ} {κ b : ℝ}
    (ha : ∀ i j, |a i j| ≤ κ) (hX : ∀ i j, |X i j| ≤ b) :
    |∑ i, ∑ j, a i j * X i j| ≤ n * n * (κ * b) := by
  have hκ : 0 ≤ κ ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · exact Or.inl ((abs_nonneg _).trans (ha ⟨0, h⟩ ⟨0, h⟩))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |∑ j, a i j * X i j| ≤ ∑ _i : Fin n, ∑ _j : Fin n, κ * b := by
        refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        rcases hκ with hκ | hn
        · exact mul_le_mul (ha i j) (hX i j) (abs_nonneg _) hκ
        · exact absurd i.2 (by omega)
    _ = n * n * (κ * b) := by simp; ring

/-- **Half-ball Schauder estimate with zero data on the flat part (L5d)**, constant
coefficients `a` having `e` as an eigenvector (`a e = c e`; `a = I` is the Laplacian): if
`u ∈ C^{2,α}` on `B₁⁺ = B₁ ∩ {⟪x, e⟫ > 0}` (qualitatively), `u` is continuous up to the flat part
`T` and vanishes there, and `∑ aᵢⱼ Dᵢⱼu = f` on `B₁⁺`, then
`‖u‖_{C^{2,α}(B_{1/2}⁺)} ≤ C (|u|_{0, B₁⁺} + ‖f‖_{C^α(B₁⁺)})`, `C = C(n, e, α, θ)`. Proof:
subtract the lifting `liftQ e (f̃ / c)` of a Hölder extension `f̃` of `f` (L5b), so that
`v = u - liftQ e (f̃ / c)` has `v → 0` and `a : D²v = O(t^α)` at `T`; reflect oddly (L5c; `a`
commutes with the reflection) and apply the interior estimate (L5a) to the reflection on
`B₁`. -/
theorem exists_hasC2AlphaBound_halfBall_const [NeZero n] {e : E n} (he : ‖e‖ = 1) {α θ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hθ : 0 < θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (u f : (E n) → ℝ) (M K : ℝ),
      a.IsSymm →
      (∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) →
      (∀ i j, |a i j| ≤ θ⁻¹) →
      (∀ i, ∑ j, a i j * e j = c * e i) →
      (∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (unitHalfBall e) u α C') →
      ContinuousOn u (ball (0 : E n) 1 ∩ {x | 0 ≤ inner ℝ x e}) →
      (∀ x ∈ ball (0 : E n) 1, inner ℝ x e = 0 → u x = 0) →
      (∀ x ∈ unitHalfBall e, ∑ i, ∑ j, a i j * fderiv ℝ (fderiv ℝ u) x (stdE i) (stdE j) = f x) →
      CAlphaBound (unitHalfBall e) f α K →
      (∀ x ∈ unitHalfBall e, |u x| ≤ M) →
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) (1 / 2) ∩ upperH e) u α
        (C * (M + K)) := by
  obtain ⟨CL, hCL, hLift⟩ := exists_lift e he hα₀ hα₁.le
  obtain ⟨C5, hC5⟩ := exists_hasC2AlphaBound_of_nondivergence_rhs (n := n) hα₀ hα₁ hθ
  set c5 := max C5 0 with hc5
  have hc50 : 0 ≤ c5 := le_max_right _ _
  set κ := θ⁻¹ with hκdef
  have hκ : 0 < κ := inv_pos.2 hθ
  refine ⟨c5 * (1 + CL * κ + 2 * (1 + n * n * κ * CL * κ)) + CL * κ, by positivity, ?_⟩
  rintro a c u f M K hsym hell hbd hae ⟨C', hu⟩ huc hu0 heq hf hM
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have ha : ∀ i j, a i j = a j i := fun i j => (hsym.apply j i)
  -- `c ≥ θ`
  have hcθ : θ ≤ c := by
    have h1 := (hell e).1
    have h2 : ∑ i, ∑ j, a i j * e i * e j = c := by
      have := sum_sum_mul_eigen hae (fun i => e i)
      rw [show ∑ i, ∑ j, a i j * e i * e j = ∑ i, ∑ j, a i j * e j * e i from
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring, this,
        sum_sq_coord he, mul_one]
    rw [he, h2] at h1; linarith
  have hc0 : 0 < c := hθ.trans_le hcθ
  have hcinv : |c⁻¹| ≤ κ := by
    rw [abs_of_pos (inv_pos.2 hc0)]; exact inv_anti₀ hθ hcθ
  have hmid : (1 / 2 : ℝ) • e ∈ unitHalfBall e := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, he]; norm_num
    · change 0 < inner ℝ ((1 / 2 : ℝ) • e) e
      rw [real_inner_smul_left, hee]; norm_num
  have hK : 0 ≤ K := hf.nonneg hmid
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ hmid)
  obtain ⟨g, hg, hfg⟩ := CAlphaBound.exists_extension hα₀ hα₁.le hK hf
  set K' := |c⁻¹| * K with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hK'κ : K' ≤ κ * K := mul_le_mul_of_nonneg_right hcinv hK
  obtain ⟨hq, hq0, -, hq2⟩ := hLift (fun x => c⁻¹ * g x) K' (hg.const_mul c⁻¹)
  set q := liftQ e (fun x => c⁻¹ * g x) with hqdef
  set v : (E n) → ℝ := fun x => u x - q x with hvdef
  have hv := hasC2AlphaBound_sub hu hq
  have hCLK : 0 ≤ CL * K' := by positivity
  -- boundary behaviour of `v`
  have hP : ∀ z ∈ ball (0 : E n) 1,
      𝓝[upperH e] z ≤ 𝓝[ball (0 : E n) 1 ∩ {x | 0 ≤ inner ℝ x e}] z := by
    intro z hz
    rw [← nhdsWithin_halfBall hz]
    exact nhdsWithin_mono _ (fun x hx => ⟨hx.1, show 0 ≤ inner ℝ x e from le_of_lt hx.2⟩)
  have hinner_t : ∀ z : E n, inner ℝ z e = 0 →
      Tendsto (fun y : E n => inner ℝ y e) (𝓝[upperH e] z) (𝓝 0) := by
    intro z hze
    have : Continuous fun y : E n => inner ℝ y e := continuous_id.inner continuous_const
    rw [← hze]; exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 → Tendsto v (𝓝[upperH e] z) (𝓝 0) := by
    intro z hz hze
    have h1 : Tendsto u (𝓝[upperH e] z) (𝓝 0) := by
      have := (huc z ⟨hz, hze.ge⟩).tendsto
      rw [hu0 z hz hze] at this
      exact this.mono_left (hP z hz)
    have h2 : Tendsto q (𝓝[upperH e] z) (𝓝 0) := by
      have hb : Tendsto (fun y : E n => CL * K' * inner ℝ y e ^ 2) (𝓝[upperH e] z) (𝓝 0) := by
        simpa using ((hinner_t z hze).pow 2).const_mul (CL * K')
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [eventually_mem_halfBall hz] with y hy
      rw [Real.norm_eq_abs]; exact hq0 y hy
    simpa using h1.sub h2
  -- `a : D²v` is `O(t^α)`
  have hD2v : ∀ x ∈ unitHalfBall e, fderiv ℝ (fderiv ℝ v) x =
      fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ q) x :=
    fun x hx => fderiv_fderiv_sub_of_isOpen (isOpen_unitHalfBall e) hu.2.1 hq.2.1 hx
  set Fl : (E n) → ℝ := fun y => ∑ i, ∑ j, a i j * fderiv ℝ (fderiv ℝ v) y (stdE i) (stdE j)
    with hFldef
  set Lq : (E n) → ℝ := fun y => ∑ i, ∑ j, a i j * fderiv ℝ (fderiv ℝ q) y (stdE i) (stdE j)
    with hLqdef
  have hFl : ∀ y ∈ unitHalfBall e, Fl y = f y - Lq y := by
    intro y hy
    simp only [Fl, Lq, hD2v y hy, sub_apply, mul_sub, Finset.sum_sub_distrib, heq y hy]
  have hlapq : ∀ y ∈ unitHalfBall e, |Lq y - g y| ≤ n * n * (κ * (CL * K' * inner ℝ y e ^ α)) := by
    intro y hy
    have hsum : ∑ i, ∑ j, a i j * (c⁻¹ * g y * inner ℝ (stdE i) e * inner ℝ (stdE j) e) =
        g y := by
      simp_rw [inner_stdE]
      have := sum_sum_mul_eigen hae (fun i => c⁻¹ * g y * e i)
      rw [show ∑ i, ∑ j, a i j * (c⁻¹ * g y * e i * e j) =
          ∑ i, ∑ j, a i j * e j * (c⁻¹ * g y * e i) from
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring, this]
      rw [show ∑ i, e i * (c⁻¹ * g y * e i) = c⁻¹ * g y * ∑ i, e i * e i from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, sum_sq_coord he]
      field_simp
    rw [← hsum]
    simp only [Lq]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    refine abs_sum_sum_mul_le hbd fun i j => ?_
    have := hq2 y hy (stdE i) (stdE j)
    rwa [norm_stdE, norm_stdE, mul_one, mul_one] at this
  have hFlb : ∀ y ∈ unitHalfBall e, |Fl y| ≤ n * n * (κ * (CL * K' * inner ℝ y e ^ α)) := by
    intro y hy
    rw [hFl y hy, hfg hy, abs_sub_comm]
    exact hlapq y hy
  have h2 : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 → Tendsto Fl (𝓝[upperH e] z) (𝓝 0) := by
    intro z hz hze
    have hb : Tendsto (fun y : E n => n * n * (κ * (CL * K' * inner ℝ y e ^ α)))
        (𝓝[upperH e] z) (𝓝 0) := by
      have := ((((hinner_t z hze).rpow_const (Or.inr hα₀.le)).const_mul (CL * K')).const_mul
        κ).const_mul ((n : ℝ) * n)
      rwa [Real.zero_rpow hα₀.ne', mul_zero, mul_zero, mul_zero] at this
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_mem_halfBall hz] with y hy
    rw [Real.norm_eq_abs]; exact hFlb y hy
  -- odd reflection
  obtain ⟨hR, hRD2, hRM⟩ := hasC2AlphaBound_reflExt he hα₀ hv h0 ha hae hc0.ne' h2
  set vb := reflExt e (fun c : ℝ => -c) v with hvb
  have H2 : ∀ x ∈ unitHalfBall e, ∀ y ∈ unitHalfBall e,
      ‖fderiv ℝ (fderiv ℝ v) x - fderiv ℝ (fderiv ℝ v) y‖ ≤ (C' + CL * K') * ‖x - y‖ ^ α := by
    intro x hx y hy
    rw [← dist_eq_norm x y]; exact (hv.2.2 x hx y hy).2.2.2
  set Hf := (1 + n * n * κ * CL * κ) * K with hHf
  have HFl : ∀ x ∈ unitHalfBall e, ∀ y ∈ unitHalfBall e, ‖Fl x - Fl y‖ ≤ Hf * ‖x - y‖ ^ α := by
    intro x hx y hy
    rw [hFl x hx, hFl y hy, Real.norm_eq_abs]
    have hd : 0 ≤ ‖x - y‖ ^ α := by positivity
    have h1 : |f x - f y| ≤ K * ‖x - y‖ ^ α := by
      rw [← dist_eq_norm]; exact (hf x hx y hy).2
    have h2 : |Lq x - Lq y| ≤ n * n * (κ * (CL * K' * ‖x - y‖ ^ α)) := by
      simp only [Lq]
      rw [← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
      refine abs_sum_sum_mul_le hbd fun i j => ?_
      have hb := abs_apply_apply_le_opNorm_mul (fderiv ℝ (fderiv ℝ q) x - fderiv ℝ (fderiv ℝ q) y)
        (stdE i) (stdE j)
      rw [norm_stdE, norm_stdE, mul_one, mul_one, sub_apply, sub_apply] at hb
      refine hb.trans ?_
      rw [← dist_eq_norm x y]; exact (hq.2.2 x hx y hy).2.2.2
    have h3 : n * n * (κ * (CL * K' * ‖x - y‖ ^ α)) ≤
        n * n * κ * CL * κ * K * ‖x - y‖ ^ α := by
      have : CL * K' * ‖x - y‖ ^ α ≤ CL * (κ * K) * ‖x - y‖ ^ α := by gcongr
      calc n * n * (κ * (CL * K' * ‖x - y‖ ^ α)) ≤ n * n * (κ * (CL * (κ * K) * ‖x - y‖ ^ α)) := by
            gcongr
        _ = _ := by ring
    calc |f x - Lq x - (f y - Lq y)| ≤ |f x - f y| + |Lq x - Lq y| := by
          rw [show f x - Lq x - (f y - Lq y) = (f x - f y) - (Lq x - Lq y) by ring]
          exact abs_sub _ _
      _ ≤ K * ‖x - y‖ ^ α + n * n * κ * CL * κ * K * ‖x - y‖ ^ α := by linarith
      _ = Hf * ‖x - y‖ ^ α := by rw [hHf]; ring
  have hσ0 : ∀ g g' : ℝ, ‖-g - -g'‖ ≤ ‖g - g'‖ := fun g g' => by
    rw [show -g - -g' = -(g - g') by ring, norm_neg]
  set Fr := reflExt e (fun c : ℝ => -c) Fl with hFr
  have hFr0 : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 → Fr z = 0 := fun z hz hze => by
    have := neBot_upperH he0 hze.ge
    exact tendsto_nhds_unique (tendsto_reflExt he hα₀ HFl hz hze.ge) (h2 z hz hze)
  have CFr : ∀ z ∈ ball (0 : E n) 1, inner ℝ z e = 0 → -Fr z = Fr z := fun z hz hze => by
    rw [hFr0 z hz hze, neg_zero]
  have GF := fun x (hx : x ∈ ball (0 : E n) 1) y (hy : y ∈ ball (0 : E n) 1) =>
    norm_reflExt_sub_le he hα₀ (by positivity) HFl hσ0 CFr hx hy
  set gl : (E n) → ℝ := fun x => ∑ i, ∑ j, a i j * fderiv ℝ (fderiv ℝ vb) x (stdE i) (stdE j)
    with hgl
  have hglFr : ∀ x ∈ ball (0 : E n) 1, gl x = Fr x := by
    intro x hx
    simp only [gl]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hRD2 x hx]]
    rcases lt_trichotomy (inner ℝ x e) 0 with hneg | hzero | hpos
    · rw [reflExt_of_neg hneg, hFr, reflExt_of_neg hneg]
      simp only [refl2_apply, mul_neg, Finset.sum_neg_distrib]
      rw [sum_mul_apply_reflE_stdE he ha hae]
    · rw [hFr0 x hx hzero]
      have := neBot_upperH he0 hzero.ge
      have hlim : Tendsto Fl (𝓝[upperH e] x)
          (𝓝 (∑ i, ∑ j, a i j *
            reflExt e (refl2 e) (fderiv ℝ (fderiv ℝ v)) x (stdE i) (stdE j))) := by
        refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
        exact (((ContinuousLinearMap.apply ℝ ℝ (stdE j)).continuous.tendsto _).comp
          (((ContinuousLinearMap.apply ℝ _ (stdE i)).continuous.tendsto _).comp
            (tendsto_reflExt he hα₀ H2 hx hzero.ge))).const_mul _
      exact tendsto_nhds_unique hlim (h2 x hx hzero)
    · rw [reflExt_of_pos hpos, hFr, reflExt_of_pos hpos]
  -- interior estimate on `B₁` with the constant coefficients `a`
  have hsub34 : ball (0 : E n) (3 / 4) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hB := hC5 (fun _ => a) vb gl (M + CL * K') (2 * Hf)
    (fun _ _ => hsym)
    (fun x _ ξ => hell ξ)
    (fun i j x _ y _ z _ => by
      rw [sub_self, abs_zero, zero_div, add_zero]; exact hbd i j)
    (fun r hr => ⟨_, hasC2AlphaBound_mono_set hR isOpen_ball (ball_subset_ball (by linarith))⟩)
    (fun x _ => rfl)
    (fun p hp p' hp' => by
      rw [hglFr p (hsub34 hp), hglFr p' (hsub34 hp'), ← Real.norm_eq_abs]
      exact GF p (hsub34 hp) p' (hsub34 hp'))
    (by positivity)
    (fun x hx => hRM (M + CL * K') (fun y hy => by
      have h1 := hM y hy
      have h2 := (hq.2.2 y hy y hy).1
      calc |v y| = |u y - q y| := rfl
        _ ≤ |u y| + |q y| := abs_sub _ _
        _ ≤ M + CL * K' := add_le_add h1 h2) x (hsub34 hx))
  -- back to `u` on `B_{1/2}⁺`
  have hSo : IsOpen (ball (0 : E n) (1 / 2) ∩ upperH e) := isOpen_ball.inter (isOpen_upperH e)
  have h1 := hasC2AlphaBound_congr (hasC2AlphaBound_mono_set hB hSo inter_subset_left)
    (w := v) (fun x hx => reflExt_of_pos hx.2)
  have h2' := hasC2AlphaBound_mono_set hq hSo (fun x hx =>
    ⟨ball_subset_ball (by norm_num) hx.1, hx.2⟩)
  have h3 := hasC2AlphaBound_congr (hasC2AlphaBound_add h1 h2') (w := u)
    (fun x _ => by simp [v])
  refine hasC2AlphaBound_mono_const h3 ?_
  set X := M + CL * K' + 2 * Hf with hX
  have hX0 : 0 ≤ X := by positivity
  have hc : C5 * X ≤ c5 * X := mul_le_mul_of_nonneg_right (le_max_left _ _) hX0
  have hXle : X ≤ M + CL * κ * K + 2 * Hf := by
    have : CL * K' ≤ CL * (κ * K) := mul_le_mul_of_nonneg_left hK'κ hCL
    rw [hX]; nlinarith
  have hc' : c5 * X ≤ c5 * (M + CL * κ * K + 2 * Hf) := mul_le_mul_of_nonneg_left hXle hc50
  have hq' : CL * K' ≤ CL * κ * K := by
    have := mul_le_mul_of_nonneg_left hK'κ hCL; linarith [mul_assoc CL κ K]
  have key : (c5 * (1 + CL * κ + 2 * (1 + n * n * κ * CL * κ)) + CL * κ) * (M + K) -
      (c5 * (M + CL * κ * K + 2 * Hf) + CL * κ * K) =
      c5 * ((CL * κ + 2 * (1 + n * n * κ * CL * κ)) * M + K) + CL * κ * M := by
    rw [hHf]; ring
  have : 0 ≤ c5 * ((CL * κ + 2 * (1 + n * n * κ * CL * κ)) * M + K) + CL * κ * M := by
    positivity
  linarith

/-- **Half-ball Schauder estimate for `Δ` with zero data on the flat part (L5d, `a = I`)**. -/
theorem exists_hasC2AlphaBound_halfBall_laplace [NeZero n] {e : E n} (he : ‖e‖ = 1) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u f : (E n) → ℝ) (M K : ℝ),
      (∃ C' : ℝ, MongeAmpere.HasC2AlphaBound (unitHalfBall e) u α C') →
      ContinuousOn u (ball (0 : E n) 1 ∩ {x | 0 ≤ inner ℝ x e}) →
      (∀ x ∈ ball (0 : E n) 1, inner ℝ x e = 0 → u x = 0) →
      (∀ x ∈ unitHalfBall e, ∑ i, fderiv ℝ (fderiv ℝ u) x (stdE i) (stdE i) = f x) →
      CAlphaBound (unitHalfBall e) f α K →
      (∀ x ∈ unitHalfBall e, |u x| ≤ M) →
      MongeAmpere.HasC2AlphaBound (ball (0 : E n) (1 / 2) ∩ upperH e) u α
        (C * (M + K)) := by
  obtain ⟨C, hC0, hC⟩ := exists_hasC2AlphaBound_halfBall_const (n := n) he hα₀ hα₁ one_pos
  refine ⟨C, hC0, fun u f M K hreg huc hu0 heq hf hM => ?_⟩
  refine hC 1 1 u f M K Matrix.isSymm_one (fun ξ => ?_) (fun i j => ?_) (fun i => ?_) hreg huc
    hu0 (fun x hx => by rw [sum_one_mul_apply]; exact heq x hx) hf hM
  · rw [sum_one_mul_mul, inv_one, one_mul]; exact ⟨le_rfl, le_rfl⟩
  · rw [inv_one, Matrix.one_apply]; split_ifs <;> norm_num
  · simp [Matrix.one_apply]

end MongeAmpere

end
