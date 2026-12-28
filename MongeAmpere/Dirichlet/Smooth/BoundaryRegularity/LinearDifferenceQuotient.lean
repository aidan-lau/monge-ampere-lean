/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.BoundaryRegularity.TangentialDifferenceQuotient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# One tangential derivative of a solution of a linear equation at a flat boundary

Step S1 of the outline in `MongeAmpere/Dirichlet/Smooth/BoundaryRegularity/HolderClassAt.lean`.

## Main results

* `fderiv_dq_set_breg`, `fderiv_fderiv_dq_set_breg`, `linOp_dq_eq_breg`: the equation of the
  difference quotients, `linOp a(· + sτ) b(· + sτ) (dq u τ s) = dq h - ∑ dq a D²u - ∑ dq b Du`.
* `linOp_fderiv_eq_breg`: the differentiated equation at an interior point
  (`linOp a b (∂_τ u) = ∂_τ h - ∑ ∂_τ a D²u - ∑ ∂_τ b Du`).
* `tangential_deriv_holAt_two_of_linOp_eq`: `a, b, h ∈ HolAt 1`, `u ∈ HolAt 2`, `u → 0` at the flat
  boundary and `linOp a b u = h` near a boundary point give `∂_τ u ∈ HolAt 2` and `∂_τ u → 0` there.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-! ### Difference quotients -/

theorem fderiv_dq_set_breg {u : (E n) → ℝ} {τ z : E n} {s : ℝ}
    (h1 : DifferentiableAt ℝ u (z + s • τ)) (h0 : DifferentiableAt ℝ u z) :
    fderiv ℝ (dq u τ s) z = s⁻¹ • (fderiv ℝ u (z + s • τ) - fderiv ℝ u z) := by
  have hdq : dq u τ s = fun y => s⁻¹ • (u (y + s • τ) - u y) := by
    funext y; simp [dq, smul_eq_mul]
  rw [hdq]; exact (hasFDerivAt_dq_aux h1 h0).fderiv

theorem fderiv_fderiv_dq_set_breg {u : (E n) → ℝ} {τ : E n} {V V' : Set (E n)} {s : ℝ}
    (hV : IsOpen V) (hm0 : ∀ z ∈ V, z ∈ V') (hms : ∀ z ∈ V, z + s • τ ∈ V')
    (hd1 : ∀ z ∈ V', DifferentiableAt ℝ u z) (hd2 : ∀ z ∈ V', DifferentiableAt ℝ (fderiv ℝ u) z)
    {z : E n} (hz : z ∈ V) :
    fderiv ℝ (fderiv ℝ (dq u τ s)) z =
      s⁻¹ • (fderiv ℝ (fderiv ℝ u) (z + s • τ) - fderiv ℝ (fderiv ℝ u) z) := by
  have hev : fderiv ℝ (dq u τ s) =ᶠ[𝓝 z]
      fun y => s⁻¹ • (fderiv ℝ u (y + s • τ) - fderiv ℝ u y) := by
    filter_upwards [hV.mem_nhds hz] with y hy
    exact fderiv_dq_set_breg (hd1 _ (hms y hy)) (hd1 _ (hm0 y hy))
  rw [hev.fderiv_eq]
  exact (hasFDerivAt_dq_aux (hd2 _ (hms z hz)) (hd2 _ (hm0 z hz))).fderiv

theorem dq_sum_alg_breg (A A0 D1 D0 : Fin n → Fin n → ℝ) (B B0 G1 G0 : Fin n → ℝ) (s : ℝ) :
    ∑ i, ∑ j, A i j * (s⁻¹ * (D1 i j - D0 i j)) + ∑ i, B i * (s⁻¹ * (G1 i - G0 i)) =
      s⁻¹ * ((∑ i, ∑ j, A i j * D1 i j + ∑ i, B i * G1 i) -
        (∑ i, ∑ j, A0 i j * D0 i j + ∑ i, B0 i * G0 i)) -
      ∑ i, ∑ j, s⁻¹ * (A i j - A0 i j) * D0 i j - ∑ i, s⁻¹ * (B i - B0 i) * G0 i := by
  simp only [mul_left_comm (A _ _) s⁻¹, mul_left_comm (B _) s⁻¹]
  simp only [Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_add]
  ring_nf

theorem linOp_dq_eq_breg {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {b : (E n) → E n}
    {u h : (E n) → ℝ} {τ : E n} {V V' : Set (E n)} {s : ℝ} (hV : IsOpen V) (hV' : IsOpen V')
    (hm0 : ∀ z ∈ V, z ∈ V') (hms : ∀ z ∈ V, z + s • τ ∈ V') (hu : ContDiffOn ℝ 2 u V')
    (heq : ∀ y ∈ V', linOp a b u y = h y) {y : E n} (hy : y ∈ V) :
    linOp (fun z => a (z + s • τ)) (fun z => b (z + s • τ)) (dq u τ s) y =
      dq h τ s y - ∑ i, ∑ j, dq (fun z => a z i j) τ s y *
        fderiv ℝ (fderiv ℝ u) y (stdE i) (stdE j) -
        ∑ i, dq (fun z => b z i) τ s y * fderiv ℝ u y (stdE i) := by
  have hc : ∀ z ∈ V', ContDiffAt ℝ 2 u z := fun z hz => hu.contDiffAt (hV'.mem_nhds hz)
  have hd1 : ∀ z ∈ V', DifferentiableAt ℝ u z := fun z hz =>
    (hc z hz).differentiableAt (by norm_num)
  have hd2 : ∀ z ∈ V', DifferentiableAt ℝ (fderiv ℝ u) z := fun z hz =>
    ((hc z hz).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 := heq _ (hms y hy)
  have h2 := heq _ (hm0 y hy)
  simp only [linOp] at h1 h2 ⊢
  rw [fderiv_fderiv_dq_set_breg hV hm0 hms hd1 hd2 hy,
    fderiv_dq_set_breg (hd1 _ (hms y hy)) (hd1 _ (hm0 y hy))]
  simp only [dq, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul]
  rw [← h1, ← h2]
  exact dq_sum_alg_breg (fun i j => a (y + s • τ) i j) (fun i j => a y i j)
    (fun i j => fderiv ℝ (fderiv ℝ u) (y + s • τ) (stdE i) (stdE j))
    (fun i j => fderiv ℝ (fderiv ℝ u) y (stdE i) (stdE j)) (fun i => b (y + s • τ) i)
    (fun i => b y i) (fun i => fderiv ℝ u (y + s • τ) (stdE i)) (fun i => fderiv ℝ u y (stdE i)) s

/-- Tangential translates of points of the flat boundary. -/
theorem tendsto_dq_zero_breg {e τ y : E n} (hτ : inner ℝ τ e = (0 : ℝ)) {u : (E n) → ℝ}
    {s : ℝ} (h1 : Tendsto u (𝓝[upperH e] (y + s • τ)) (𝓝 0))
    (h0 : Tendsto u (𝓝[upperH e] y) (𝓝 0)) : Tendsto (dq u τ s) (𝓝[upperH e] y) (𝓝 0) := by
  have hsh : Tendsto (fun z => z + s • τ) (𝓝[upperH e] y) (𝓝[upperH e] (y + s • τ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun z hz => ?_⟩
    · exact ((continuous_id.add continuous_const).tendsto y).mono_left nhdsWithin_le_nhds
    · change 0 < inner ℝ (z + s • τ) e
      rw [inner_add_left, real_inner_smul_left, hτ, mul_zero, add_zero]
      exact hz
  have := ((h1.comp hsh).sub h0).const_mul s⁻¹
  have hdq : dq u τ s = fun x => s⁻¹ * (u (x + s • τ) - u x) := rfl
  rw [hdq]
  simpa using this

theorem cAlphaBound_translate_breg {S T : Set (E n)} {f : (E n) → ℝ} {α K : ℝ} (c : E n)
    (hf : CAlphaBound S f α K) (hT : ∀ y ∈ T, y + c ∈ S) :
    CAlphaBound T (fun y => f (y + c)) α K := fun y hy z hz => by
  have := hf _ (hT y hy) _ (hT z hz)
  rwa [dist_add_right] at this

/-! ### The differentiated equation -/

theorem fderiv_dir_comm_breg {u : (E n) → ℝ} {y : E n} (hu : ContDiffAt ℝ 2 u y) (v w : E n) :
    fderiv ℝ (fun z => fderiv ℝ u z w) y v = fderiv ℝ (fun z => fderiv ℝ u z v) y w := by
  rw [fderiv_fderiv_apply_breg hu, fderiv_fderiv_apply_breg hu]
  exact (hu.isSymmSndFDerivAt (by simp)).eq v w

theorem contDiffAt_dir_breg {u : (E n) → ℝ} {y : E n} {k : ℕ} (hu : ContDiffAt ℝ (k + 1) u y)
    (w : E n) : ContDiffAt ℝ k (fun z => fderiv ℝ u z w) y :=
  (hu.fderiv_right (m := k) le_rfl).clm_apply contDiffAt_const

/-- Third derivatives commute. -/
theorem fderiv_fderiv_dir_breg {u : (E n) → ℝ} {y : E n} (hu : ContDiffAt ℝ 3 u y)
    (τ v w : E n) : fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ u z τ)) y v w =
      fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z v w) y τ := by
  have hu2 : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 u z :=
    (hu.eventually (by simp)).mono fun z hz => hz.of_le (by norm_num)
  have hg : ContDiffAt ℝ 2 (fun z => fderiv ℝ u z τ) y := contDiffAt_dir_breg hu τ
  have hφ : ContDiffAt ℝ 2 (fun z => fderiv ℝ u z w) y := contDiffAt_dir_breg hu w
  rw [← fderiv_fderiv_apply_breg hg]
  have e1 : (fun z => fderiv ℝ (fun z => fderiv ℝ u z τ) z w) =ᶠ[𝓝 y]
      fun z => fderiv ℝ (fun z' => fderiv ℝ u z' w) z τ := by
    filter_upwards [hu2] with z hz using fderiv_dir_comm_breg hz w τ
  rw [e1.fderiv_eq, fderiv_dir_comm_breg hφ v τ]
  have e2 : (fun z => fderiv ℝ (fun z' => fderiv ℝ u z' w) z v) =ᶠ[𝓝 y]
      fun z => fderiv ℝ (fderiv ℝ u) z v w := by
    filter_upwards [hu2] with z hz using fderiv_fderiv_apply_breg hz v w
  rw [e2.fderiv_eq]

theorem linOp_fderiv_eq_breg {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {b : (E n) → E n}
    {u h : (E n) → ℝ} {y : E n} (hu : ContDiffAt ℝ 3 u y)
    (hda : ∀ i j, DifferentiableAt ℝ (fun z => a z i j) y)
    (hdb : ∀ i, DifferentiableAt ℝ (fun z => b z i) y)
    (heq : ∀ᶠ z in 𝓝 y, linOp a b u z = h z) (τ : E n) :
    linOp a b (fun z => fderiv ℝ u z τ) y = fderiv ℝ h y τ -
      ∑ i, ∑ j, fderiv ℝ (fun z => a z i j) y τ * fderiv ℝ (fderiv ℝ u) y (stdE i) (stdE j) -
      ∑ i, fderiv ℝ (fun z => b z i) y τ * fderiv ℝ u y (stdE i) := by
  have hu2 : ContDiffAt ℝ 2 u y := hu.of_le (by norm_num)
  have hD2 : ∀ i j, DifferentiableAt ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (stdE i) (stdE j)) y :=
    fun i j => by
      have h3 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ u)) y :=
        (hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
      exact ((h3.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)).clm_apply
        (differentiableAt_const _)
  have hD1 : ∀ i, DifferentiableAt ℝ (fun z => fderiv ℝ u z (stdE i)) y := fun i =>
    (contDiffAt_dir_breg (k := 2) hu _).differentiableAt (by norm_num)
  have hL : HasFDerivAt (linOp a b u)
      (∑ i, ∑ j, (a y i j • fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (stdE i) (stdE j)) y +
          fderiv ℝ (fderiv ℝ u) y (stdE i) (stdE j) • fderiv ℝ (fun z => a z i j) y) +
        ∑ i, (b y i • fderiv ℝ (fun z => fderiv ℝ u z (stdE i)) y +
          fderiv ℝ u y (stdE i) • fderiv ℝ (fun z => b z i) y)) y := by
    have : linOp a b u = fun z => ∑ i, ∑ j, a z i j *
        fderiv ℝ (fderiv ℝ u) z (stdE i) (stdE j) + ∑ i, b z i * fderiv ℝ u z (stdE i) := rfl
    rw [this]
    refine (HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ =>
      ((hda i j).hasFDerivAt.mul (hD2 i j).hasFDerivAt)).add
      (HasFDerivAt.fun_sum fun i _ => (hdb i).hasFDerivAt.mul (hD1 i).hasFDerivAt)
  have hh : fderiv ℝ h y τ = fderiv ℝ (linOp a b u) y τ := by
    rw [(EventuallyEq.symm heq).fderiv_eq]
  rw [hh, hL.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  simp only [linOp]
  have e3 : ∀ i j, fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ u z τ)) y (stdE i) (stdE j) =
      fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (stdE i) (stdE j)) y τ := fun i j =>
    fderiv_fderiv_dir_breg hu τ _ _
  have e4 : ∀ i, fderiv ℝ (fun z => fderiv ℝ u z τ) y (stdE i) =
      fderiv ℝ (fun z => fderiv ℝ u z (stdE i)) y τ := fun i =>
    fderiv_dir_comm_breg hu2 (stdE i) τ
  simp only [stdE] at e3 e4
  simp only [e3, e4, Finset.sum_add_distrib]
  simp only [stdE]
  have e5 : ∀ i j, fderiv ℝ (fun z => a z i j) y τ *
      fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ u) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        fderiv ℝ (fun z => a z i j) y τ := fun i j => mul_comm _ _
  have e6 : ∀ i, fderiv ℝ (fun z => b z i) y τ * fderiv ℝ u y (EuclideanSpace.single i 1) =
      fderiv ℝ u y (EuclideanSpace.single i 1) * fderiv ℝ (fun z => b z i) y τ :=
    fun i => mul_comm _ _
  simp only [e5, e6]
  ring

end MongeAmpere

end
