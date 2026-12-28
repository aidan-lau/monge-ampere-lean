/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MongeAmpere.Basic.Hessian
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.Compact

/-!
# Theorem L in dimension one

The case `n = 1` of Theorem L (`w2p:thm:L#n1`): a convex viscosity solution of `u'' = f` on an open
interval, with `f` continuous and positive, is `C²` with `u'' = f`.

The source derives this from Lemma 3(d) (`u'(b⁻) - u'(a⁺) = ∫_a^b f`, left implicit in the source).
Here the identity is obtained directly by comparison: on `[a, b]` the `C²` function `W` with
`W'' = f` and the boundary values of `u` (a double primitive of `f`) is compared with `u` through
the strict test functions `W ∓ δ (t - a)(t - b)`, which `u` cannot touch from above (by (S1)) or
from below (by (S2)) at an interior point. So `u = W` on `[a, b]`.

The carrier is `EuclideanSpace ℝ (Fin 1)`; `π x = x 0` and `ι t = single 0 t` identify it with
`ℝ`.

## Main results

* `contDiffOn_two_and_norm_fderiv_fderiv_sub_le_of_dim_one`: `u ∈ C²(U)` and
  `‖D²u(x) - D²u(y)‖ ≤ |f x - f y|`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology

/-- The coordinate `π x = x 0` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable abbrev proj1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0

/-- The inverse `ι t = single 0 t` of `proj1`. -/
noncomputable abbrev inj1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 t

theorem proj1_inj1 (t : ℝ) : proj1 (inj1 t) = t := by simp [proj1, inj1]

theorem inj1_proj1 (x : EuclideanSpace ℝ (Fin 1)) : inj1 (proj1 x) = x := by
  ext i
  fin_cases i
  simp [proj1, inj1]

theorem inj1_add_smul (a b α β : ℝ) : inj1 (α * a + β * b) = α • inj1 a + β • inj1 b := by
  ext i
  fin_cases i
  simp [inj1]

/-- In dimension one the Hessian determinant is the second derivative along `e₀`. -/
theorem det_fderiv_gradient_dim_one (φ : EuclideanSpace ℝ (Fin 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    (fderiv ℝ (gradient φ) x).det = fderiv ℝ (fderiv ℝ φ) x (inj1 1) (inj1 1) := by
  rw [← det_hessian_def, det_hessian_eq_det_matrix, Matrix.det_unique]
  simp only [Matrix.of_apply]
  rw [hessian_inner]
  rfl

/-- The second derivative of `Q ∘ π`. -/
theorem fderiv_fderiv_comp_proj1 {Q Q' : ℝ → ℝ} {q : ℝ} {x : EuclideanSpace ℝ (Fin 1)}
    (hQ : ∀ᶠ s in 𝓝 (proj1 x), HasDerivAt Q (Q' s) s) (hQ' : HasDerivAt Q' q (proj1 x)) :
    fderiv ℝ (fderiv ℝ (fun y => Q (proj1 y))) x = (q • proj1).smulRight proj1 := by
  have hev : fderiv ℝ (fun y => Q (proj1 y)) =ᶠ[𝓝 x] fun y => Q' (proj1 y) • proj1 := by
    have := proj1.continuous.continuousAt.eventually hQ
    filter_upwards [this] with y hy
    exact (hy.comp_hasFDerivAt y proj1.hasFDerivAt).fderiv
  rw [hev.fderiv_eq]
  exact ((hQ'.comp_hasFDerivAt x proj1.hasFDerivAt).smul_const proj1).fderiv

/-- `deriv Q` is differentiable at a point where `Q` is `C²`. -/
theorem differentiableAt_deriv_of_contDiffAt {Q : ℝ → ℝ} {t : ℝ} (hQ : ContDiffAt ℝ 2 Q t) :
    DifferentiableAt ℝ (deriv Q) t := by
  have h := (hQ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact h.clm_apply (differentiableAt_const (1 : ℝ))

/-- The Hessian determinant of `Q ∘ π` at `ι t` is `Q''(t)`, for `Q` `C²` at `t`. -/
theorem det_hessian_comp_proj1 {Q : ℝ → ℝ} {t : ℝ} (hQ : ContDiffAt ℝ 2 Q t) :
    (fderiv ℝ (gradient fun y => Q (proj1 y)) (inj1 t)).det = deriv (deriv Q) t := by
  rw [det_fderiv_gradient_dim_one]
  have hd : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ Q s :=
    (hQ.eventually (by simp)).mono fun s hs => hs.differentiableAt (by simp)
  rw [fderiv_fderiv_comp_proj1 (Q' := deriv Q) (q := deriv (deriv Q) t)]
  · simp
  · rw [proj1_inj1]; exact hd.mono fun s hs => hs.hasDerivAt
  · rw [proj1_inj1]; exact (differentiableAt_deriv_of_contDiffAt hQ).hasDerivAt

section Transfer

variable {U : Set (EuclideanSpace ℝ (Fin 1))} {f u : EuclideanSpace ℝ (Fin 1) → ℝ}

private theorem tendsto_proj1 (t : ℝ) :
    Tendsto proj1 (𝓝[U] (inj1 t)) (𝓝[inj1 ⁻¹' U] t) := by
  have h := proj1.continuous.continuousWithinAt (s := U) (x := inj1 t)
  rw [ContinuousWithinAt, proj1_inj1] at h
  refine tendsto_nhdsWithin_iff.2 ⟨h, eventually_nhdsWithin_of_forall fun y hy => ?_⟩
  change inj1 (proj1 y) ∈ U
  rw [inj1_proj1]
  exact hy

private theorem u_eq (x : EuclideanSpace ℝ (Fin 1)) : u x = u (inj1 (proj1 x)) := by
  rw [inj1_proj1]

/-- (S1) on the line. -/
theorem le_deriv_deriv_of_detHessianGEFun (hu : MongeAmpere.DetHessianGEFun U u f) {t : ℝ}
    (ht : t ∈ inj1 ⁻¹' U) {Q : ℝ → ℝ} (hQ : ContDiffAt ℝ 2 Q t)
    (hmax : IsLocalMaxOn (fun s => u (inj1 s) - Q s) (inj1 ⁻¹' U) t) :
    f (inj1 t) ≤ deriv (deriv Q) t := by
  have hφ : ContDiffAt ℝ 2 (fun y => Q (proj1 y)) (inj1 t) := by
    have hQ' : ContDiffAt ℝ 2 Q (proj1 (inj1 t)) := by rwa [proj1_inj1]
    exact hQ'.comp (inj1 t) proj1.contDiff.contDiffAt
  have hmax' : IsLocalMaxOn (u - fun y => Q (proj1 y)) U (inj1 t) := by
    have := (tendsto_proj1 (U := U) t).eventually hmax
    refine this.mono fun y hy => ?_
    simp only [Pi.sub_apply]
    rw [u_eq (u := u) y, u_eq (u := u) (inj1 t), proj1_inj1]
    exact hy
  have := hu (inj1 t) ht _ hφ hmax'
  rwa [det_hessian_comp_proj1 hQ] at this

/-- (S2) on the line. -/
theorem deriv_deriv_le_of_detHessianLEFun (hu : MongeAmpere.DetHessianLEFun U u f) {t : ℝ}
    (ht : t ∈ inj1 ⁻¹' U) {Q : ℝ → ℝ} (hQ : ContDiffAt ℝ 2 Q t)
    (hconv : ∃ s ∈ 𝓝 t, ConvexOn ℝ s Q)
    (hmin : IsLocalMinOn (fun s => u (inj1 s) - Q s) (inj1 ⁻¹' U) t) :
    deriv (deriv Q) t ≤ f (inj1 t) := by
  have hφ : ContDiffAt ℝ 2 (fun y => Q (proj1 y)) (inj1 t) := by
    have hQ' : ContDiffAt ℝ 2 Q (proj1 (inj1 t)) := by rwa [proj1_inj1]
    exact hQ'.comp (inj1 t) proj1.contDiff.contDiffAt
  have hmin' : IsLocalMinOn (u - fun y => Q (proj1 y)) U (inj1 t) := by
    have := (tendsto_proj1 (U := U) t).eventually hmin
    refine this.mono fun y hy => ?_
    simp only [Pi.sub_apply]
    rw [u_eq (u := u) y, u_eq (u := u) (inj1 t), proj1_inj1]
    exact hy
  obtain ⟨s, hs, hsc⟩ := hconv
  have hconv' : ∃ s ∈ 𝓝 (inj1 t), ConvexOn ℝ s fun y => Q (proj1 y) := by
    refine ⟨proj1 ⁻¹' s, proj1.continuous.continuousAt.preimage_mem_nhds (by rwa [proj1_inj1]),
      ?_⟩
    exact hsc.comp_linearMap (proj1 : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ)
  have := hu (inj1 t) ht _ hφ hconv' hmin'
  rwa [det_hessian_comp_proj1 hQ] at this

end Transfer

/-! ### The comparison on `[a, b]` -/

section Comparison

variable {J : Set ℝ} {F g W : ℝ → ℝ}

/-- The perturbed function `Q = W + κ (t - a)(t - b)`: `Q'' = W'' + 2κ`. -/
theorem deriv_deriv_add_quadratic (hJ : IsOpen J) (hW : ContDiffOn ℝ 2 W J) (κ a b : ℝ) {s : ℝ}
    (hs : s ∈ J) :
    deriv (deriv fun r => W r + κ * ((r - a) * (r - b))) s = deriv (deriv W) s + 2 * κ := by
  have hWd : ∀ r ∈ J, DifferentiableAt ℝ W r := fun r hr =>
    ((hW.differentiableOn (by norm_num)) r hr).differentiableAt (hJ.mem_nhds hr)
  have hW1 : ContDiffOn ℝ 1 (deriv W) J := hW.deriv_of_isOpen hJ (by norm_num)
  have hWdd : DifferentiableAt ℝ (deriv W) s :=
    ((hW1.differentiableOn (by norm_num)) s hs).differentiableAt (hJ.mem_nhds hs)
  have hpoly : ∀ r, HasDerivAt (fun r => κ * ((r - a) * (r - b))) (κ * ((r - b) + (r - a))) r :=
    fun r => by
      have h1 := ((hasDerivAt_id r).sub_const a).mul ((hasDerivAt_id r).sub_const b)
      simpa [mul_comm, add_comm] using h1.const_mul κ
  have hev : deriv (fun r => W r + κ * ((r - a) * (r - b))) =ᶠ[𝓝 s]
      fun r => deriv W r + κ * ((r - b) + (r - a)) :=
    eventually_of_mem (hJ.mem_nhds hs) fun r hr => ((hWd r hr).hasDerivAt.add (hpoly r)).deriv
  rw [hev.deriv_eq]
  have h2 : HasDerivAt (fun r => κ * ((r - b) + (r - a))) (2 * κ) s := by
    have := (((hasDerivAt_id s).sub_const b).add ((hasDerivAt_id s).sub_const a)).const_mul κ
    exact this.congr_deriv (by ring)
  exact (hWdd.hasDerivAt.add h2).deriv

theorem contDiffOn_add_quadratic (hW : ContDiffOn ℝ 2 W J) (κ a b : ℝ) :
    ContDiffOn ℝ 2 (fun r => W r + κ * ((r - a) * (r - b))) J :=
  hW.add (contDiffOn_const.mul ((contDiffOn_id.sub contDiffOn_const).mul
    (contDiffOn_id.sub contDiffOn_const)))

private theorem quad_bound {a b t : ℝ} (ht : t ∈ Icc a b) : -(b - a) ^ 2 ≤ (t - a) * (t - b) := by
  obtain ⟨h1, h2⟩ := ht
  nlinarith

/-- **Comparison**: a viscosity solution `g` (on the line) of `g'' = F` agrees on `[a, b]` with a
`C²` function `W` with `W'' = F` and the same boundary values. -/
theorem eqOn_of_viscosity_line {U : Set (EuclideanSpace ℝ (Fin 1))}
    {f u : EuclideanSpace ℝ (Fin 1) → ℝ} (hu_ge : MongeAmpere.DetHessianGEFun U u f)
    (hu_le : MongeAmpere.DetHessianLEFun U u f) (hf_pos : ∀ x ∈ U, 0 < f x)
    (hJ : IsOpen (inj1 ⁻¹' U)) {a b : ℝ} (hab : a < b) (habJ : Icc a b ⊆ inj1 ⁻¹' U)
    (hg : ContinuousOn (fun s => u (inj1 s)) (Icc a b)) (hW : ContDiffOn ℝ 2 W (inj1 ⁻¹' U))
    (hW'' : ∀ s ∈ inj1 ⁻¹' U, deriv (deriv W) s = f (inj1 s)) (hWa : W a = u (inj1 a))
    (hWb : W b = u (inj1 b)) : ∀ t ∈ Icc a b, u (inj1 t) = W t := by
  set J := inj1 ⁻¹' U
  have hWc : ContinuousOn W (Icc a b) := hW.continuousOn.mono habJ
  have hIoo : ∀ {t}, t ∈ Ioo a b → Ioo a b ∈ 𝓝 t := fun ht => isOpen_Ioo.mem_nhds ht
  have hab2 : 0 < (b - a) ^ 2 := by nlinarith
  intro t ht
  refine le_antisymm ?_ ?_
  · -- `u ≤ W`
    by_contra hlt
    push Not at hlt
    set M := u (inj1 t) - W t
    have hM : 0 < M := by simp only [M]; linarith
    set δ := M / (2 * (b - a) ^ 2)
    have hδ : 0 < δ := by positivity
    set Φ := fun s => u (inj1 s) - (W s + (-δ) * ((s - a) * (s - b)))
    have hΦc : ContinuousOn Φ (Icc a b) :=
      hg.sub (hWc.add (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_id.sub continuousOn_const))))
    obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ hΦc
    have hΦt : 0 < Φ t := by
      have := quad_bound ht
      have hδM : δ * (b - a) ^ 2 = M / 2 := by simp only [δ]; field_simp
      simp only [Φ]
      nlinarith
    have hΦa : Φ a = 0 := by simp [Φ, hWa]
    have hΦb : Φ b = 0 := by simp [Φ, hWb]
    have ht₀' : t₀ ∈ Ioo a b := by
      refine ⟨lt_of_le_of_ne ht₀.1 fun h => ?_, lt_of_le_of_ne ht₀.2 fun h => ?_⟩
      · have : Φ t ≤ Φ t₀ := hmax ht; rw [← h, hΦa] at this; linarith
      · have : Φ t ≤ Φ t₀ := hmax ht; rw [h, hΦb] at this; linarith
    have hloc : IsLocalMaxOn Φ J t₀ :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_of_mem (hIoo ht₀') fun s hs => hmax (Ioo_subset_Icc_self hs))
    have hQ : ContDiffAt ℝ 2 (fun r => W r + (-δ) * ((r - a) * (r - b))) t₀ :=
      (contDiffOn_add_quadratic hW (-δ) a b).contDiffAt
        (hJ.mem_nhds (habJ (Ioo_subset_Icc_self ht₀')))
    have key := le_deriv_deriv_of_detHessianGEFun hu_ge (habJ (Ioo_subset_Icc_self ht₀')) hQ hloc
    rw [deriv_deriv_add_quadratic hJ hW, hW'' _ (habJ (Ioo_subset_Icc_self ht₀'))] at key
    · linarith
    · exact habJ (Ioo_subset_Icc_self ht₀')
  · -- `W ≤ u`
    by_contra hlt
    push Not at hlt
    set M := W t - u (inj1 t)
    have hM : 0 < M := by simp only [M]; linarith
    set δ := M / (2 * (b - a) ^ 2)
    have hδ : 0 < δ := by positivity
    set Φ := fun s => u (inj1 s) - (W s + δ * ((s - a) * (s - b)))
    have hΦc : ContinuousOn Φ (Icc a b) :=
      hg.sub (hWc.add (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_id.sub continuousOn_const))))
    obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨t, ht⟩ hΦc
    have hΦt : Φ t < 0 := by
      have := quad_bound ht
      have hδM : δ * (b - a) ^ 2 = M / 2 := by simp only [δ]; field_simp
      simp only [Φ]
      nlinarith
    have hΦa : Φ a = 0 := by simp [Φ, hWa]
    have hΦb : Φ b = 0 := by simp [Φ, hWb]
    have ht₀' : t₀ ∈ Ioo a b := by
      refine ⟨lt_of_le_of_ne ht₀.1 fun h => ?_, lt_of_le_of_ne ht₀.2 fun h => ?_⟩
      · have : Φ t₀ ≤ Φ t := hmin ht; rw [← h, hΦa] at this; linarith
      · have : Φ t₀ ≤ Φ t := hmin ht; rw [h, hΦb] at this; linarith
    have hloc : IsLocalMinOn Φ J t₀ :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_of_mem (hIoo ht₀') fun s hs => hmin (Ioo_subset_Icc_self hs))
    have hQ2 := contDiffOn_add_quadratic hW δ a b
    have hQ : ContDiffAt ℝ 2 (fun r => W r + δ * ((r - a) * (r - b))) t₀ :=
      hQ2.contDiffAt (hJ.mem_nhds (habJ (Ioo_subset_Icc_self ht₀')))
    have hconv : ∃ s ∈ 𝓝 t₀, ConvexOn ℝ s fun r => W r + δ * ((r - a) * (r - b)) := by
      refine ⟨Ioo a b, hIoo ht₀', ?_⟩
      have hIJ : Ioo a b ⊆ J := Ioo_subset_Icc_self.trans habJ
      have hQ2' := hQ2.mono hIJ
      refine convexOn_of_deriv2_nonneg (convex_Ioo a b) hQ2'.continuousOn ?_ ?_ ?_
      · rw [interior_Ioo]
        exact hQ2'.differentiableOn (by norm_num)
      · rw [interior_Ioo]
        exact ((hQ2.deriv_of_isOpen hJ (m := 1) (by norm_num)).mono hIJ).differentiableOn
          (by norm_num)
      · intro s hs
        rw [interior_Ioo] at hs
        rw [Function.iterate_succ_apply, Function.iterate_one,
          deriv_deriv_add_quadratic hJ hW δ a b (hIJ hs), hW'' s (hIJ hs)]
        have := hf_pos _ (hIJ hs)
        linarith
    have key := deriv_deriv_le_of_detHessianLEFun hu_le (habJ (Ioo_subset_Icc_self ht₀')) hQ
      hconv hloc
    rw [deriv_deriv_add_quadratic hJ hW δ a b (habJ (Ioo_subset_Icc_self ht₀')),
      hW'' _ (habJ (Ioo_subset_Icc_self ht₀'))] at key
    linarith

end Comparison

/-! ### The double primitive -/

section Primitive

variable {J : Set ℝ} {F : ℝ → ℝ}

theorem hasDerivAt_primitive (hJ : IsOpen J) (hJc : J.OrdConnected) (hF : ContinuousOn F J)
    {a : ℝ} (ha : a ∈ J) : ∀ s ∈ J, HasDerivAt (fun s => ∫ r in a..s, F r) (F s) s :=
  fun s hs => intervalIntegral.integral_hasDerivAt_right
    ((hF.mono (hJc.uIcc_subset ha hs)).intervalIntegrable)
    (hF.stronglyMeasurableAtFilter hJ s hs) (hF.continuousAt (hJ.mem_nhds hs))

/-- The double primitive `W s = c₀ + ∫ₐˢ ∫ₐʳ F + κ (s - a)` is `C²` on `J` with `W'' = F`. -/
theorem contDiffOn_doublePrimitive (hJ : IsOpen J) (hJc : J.OrdConnected)
    (hF : ContinuousOn F J) {a : ℝ} (ha : a ∈ J) (c₀ κ : ℝ) :
    ContDiffOn ℝ 2 (fun s => c₀ + (∫ r in a..s, ∫ q in a..r, F q) + κ * (s - a)) J ∧
      ∀ s ∈ J, deriv (deriv fun s => c₀ + (∫ r in a..s, ∫ q in a..r, F q) + κ * (s - a)) s =
        F s := by
  set G : ℝ → ℝ := fun r => ∫ q in a..r, F q
  have hG := hasDerivAt_primitive hJ hJc hF ha
  have hGc : ContinuousOn G J := fun s hs => (hG s hs).continuousAt.continuousWithinAt
  have hH := hasDerivAt_primitive hJ hJc hGc ha
  set W : ℝ → ℝ := fun s => c₀ + (∫ r in a..s, G r) + κ * (s - a)
  have hW' : ∀ s ∈ J, HasDerivAt W (G s + κ) s := fun s hs => by
    have h1 := ((hH s hs).const_add c₀).add (((hasDerivAt_id s).sub_const a).const_mul κ)
    exact h1.congr_deriv (by simp)
  have hdW : ∀ s ∈ J, deriv W =ᶠ[𝓝 s] fun s => G s + κ := fun s hs =>
    eventually_of_mem (hJ.mem_nhds hs) fun r hr => (hW' r hr).deriv
  have hdd : ∀ s ∈ J, deriv (deriv W) s = F s := fun s hs => by
    rw [(hdW s hs).deriv_eq]
    exact ((hG s hs).add_const κ).deriv
  refine ⟨?_, hdd⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hJ]
  refine ⟨fun s hs => (hW' s hs).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  have h1 : ContDiffOn ℝ 1 (fun s => G s + κ) J := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hJ]
    refine ⟨fun s hs => ((hG s hs).add_const κ).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    refine (contDiffOn_zero.2 hF).congr fun s hs => ((hG s hs).add_const κ).deriv
  exact h1.congr fun s hs => (hdW s hs).eq_of_nhds

end Primitive

theorem continuous_inj1 : Continuous inj1 := by
  have h : inj1 = fun t => t • inj1 1 := by
    funext t
    ext i
    fin_cases i
    simp [inj1]
  rw [h]
  fun_prop

/-- **Theorem L, `n = 1`, on the line** (`w2p:thm:L#n1`): `g = u ∘ ι` is `C²` on `J = ι⁻¹ U`
with `g'' = f ∘ ι`. -/
theorem contDiffOn_and_deriv_deriv_of_dim_one {U : Set (EuclideanSpace ℝ (Fin 1))}
    {f u : EuclideanSpace ℝ (Fin 1) → ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hf_cont : ContinuousOn f U) (hf_pos : ∀ x ∈ U, 0 < f x) (hu_conv : ConvexOn ℝ U u)
    (hu_ge : MongeAmpere.DetHessianGEFun U u f) (hu_le : MongeAmpere.DetHessianLEFun U u f) :
    ContDiffOn ℝ 2 (fun s => u (inj1 s)) (inj1 ⁻¹' U) ∧
      ∀ s ∈ inj1 ⁻¹' U, deriv (deriv fun s => u (inj1 s)) s = f (inj1 s) := by
  set J := inj1 ⁻¹' U
  have hJ : IsOpen J := hU_open.preimage continuous_inj1
  have hJconv : Convex ℝ J := by
    intro a ha b hb α β hα hβ hαβ
    change inj1 (α • a + β • b) ∈ U
    rw [smul_eq_mul, smul_eq_mul, inj1_add_smul]
    exact hU_conv ha hb hα hβ hαβ
  have hJc : J.OrdConnected := convex_iff_ordConnected.1 hJconv
  have hgc : ContinuousOn (fun s => u (inj1 s)) J :=
    (hu_conv.continuousOn hU_open).comp continuous_inj1.continuousOn fun s hs => hs
  have hFc : ContinuousOn (fun s => f (inj1 s)) J :=
    hf_cont.comp continuous_inj1.continuousOn fun s hs => hs
  have hloc : ∀ t ∈ J, ∃ W : ℝ → ℝ, ContDiffOn ℝ 2 W J ∧
      (∀ s ∈ J, deriv (deriv W) s = f (inj1 s)) ∧ (fun s => u (inj1 s)) =ᶠ[𝓝 t] W := by
    intro t ht
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJ t ht
    set a := t - ε / 2
    set b := t + ε / 2
    have hab : a < b := by simp only [a, b]; linarith
    have habJ : Icc a b ⊆ J := fun s hs => hball (by
      rw [mem_ball, Real.dist_eq, abs_lt]
      simp only [a, b] at hs
      constructor <;> linarith [hs.1, hs.2])
    have haJ : a ∈ J := habJ ⟨le_rfl, hab.le⟩
    set I := ∫ r in a..b, ∫ q in a..r, f (inj1 q)
    set κ := (u (inj1 b) - u (inj1 a) - I) / (b - a)
    obtain ⟨hW2, hW''⟩ := contDiffOn_doublePrimitive hJ hJc hFc haJ (u (inj1 a)) κ
    refine ⟨_, hW2, hW'', ?_⟩
    have heq := eqOn_of_viscosity_line hu_ge hu_le hf_pos hJ hab habJ (hgc.mono habJ) hW2 hW''
      (by simp) (by
        simp only [κ]
        field_simp
        ring)
    have hIoo : Ioo a b ∈ 𝓝 t := isOpen_Ioo.mem_nhds ⟨by simp only [a]; linarith,
      by simp only [b]; linarith⟩
    exact eventually_of_mem hIoo fun s hs => heq s (Ioo_subset_Icc_self hs)
  constructor
  · intro t ht
    obtain ⟨W, hW2, -, hev⟩ := hloc t ht
    exact ((hW2.contDiffAt (hJ.mem_nhds ht)).congr_of_eventuallyEq hev).contDiffWithinAt
  · intro t ht
    obtain ⟨W, -, hW'', hev⟩ := hloc t ht
    rw [hev.deriv.deriv_eq, hW'' t ht]

/-- **Theorem L, `n = 1`** (`w2p:thm:L#n1`): a convex viscosity solution of `det D²u = f` on an
open convex `U ⊆ ℝ¹`, `f` continuous and positive, is `C²` on `U` with
`‖D²u(x) - D²u(y)‖ ≤ |f x - f y|`. -/
theorem contDiffOn_two_and_norm_fderiv_fderiv_sub_le_of_dim_one
    {U : Set (EuclideanSpace ℝ (Fin 1))} {f u : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hf_cont : ContinuousOn f U)
    (hf_pos : ∀ x ∈ U, 0 < f x) (hu_conv : ConvexOn ℝ U u)
    (hu_ge : MongeAmpere.DetHessianGEFun U u f)
    (hu_le : MongeAmpere.DetHessianLEFun U u f) :
    ContDiffOn ℝ 2 u U ∧ ∀ x ∈ U, ∀ y ∈ U,
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ |f x - f y| := by
  obtain ⟨hg2, hg''⟩ :=
    contDiffOn_and_deriv_deriv_of_dim_one hU_open hU_conv hf_cont hf_pos hu_conv hu_ge hu_le
  set J := inj1 ⁻¹' U
  set g : ℝ → ℝ := fun s => u (inj1 s)
  have hJ : IsOpen J := hU_open.preimage continuous_inj1
  have hug : u = fun y => g (proj1 y) := by funext y; simp only [g, inj1_proj1]
  have hmaps : MapsTo proj1 U J := fun y hy => by
    change inj1 (proj1 y) ∈ U; rw [inj1_proj1]; exact hy
  have hg1 : ContDiffOn ℝ 1 (deriv g) J := hg2.deriv_of_isOpen hJ (by norm_num)
  have hD : ∀ x ∈ U, fderiv ℝ (fderiv ℝ u) x = (f x • proj1).smulRight proj1 := by
    intro x hx
    have hxJ : proj1 x ∈ J := hmaps hx
    rw [hug, fderiv_fderiv_comp_proj1 (Q' := deriv g) (q := deriv (deriv g) (proj1 x))]
    · rw [hg'' _ hxJ, inj1_proj1]
    · exact eventually_of_mem (hJ.mem_nhds hxJ) fun s hs =>
        (((hg2.differentiableOn (by norm_num)) s hs).differentiableAt
          (hJ.mem_nhds hs)).hasDerivAt
    · exact (((hg1.differentiableOn (by norm_num)) _ hxJ).differentiableAt
        (hJ.mem_nhds hxJ)).hasDerivAt
  refine ⟨?_, fun x hx y hy => ?_⟩
  · rw [hug]
    exact hg2.comp proj1.contDiff.contDiffOn hmaps
  · rw [hD x hx, hD y hy]
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (abs_nonneg _) fun v w => ?_
    have hv : |proj1 v| ≤ ‖v‖ := by
      have := PiLp.norm_apply_le v 0
      simpa [proj1] using this
    have hw : |proj1 w| ≤ ‖w‖ := by
      have := PiLp.norm_apply_le w 0
      simpa [proj1] using this
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      smul_eq_mul, Real.norm_eq_abs]
    rw [show f x * proj1 v * proj1 w - f y * proj1 v * proj1 w =
      (f x - f y) * proj1 v * proj1 w by ring, abs_mul, abs_mul]
    gcongr

end MongeAmpere

end
