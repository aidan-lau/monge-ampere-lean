/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.LinearDirichlet.HolderBound
public import MongeAmpere.Elliptic.LinearDirichlet.PolynomialDirichlet
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import MongeAmpere.Elliptic.Schauder.Interior.AbsorptionStep
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Polynomial approximation of `C^α` data with uniform bounds

Step L4 of the linear Schauder theory used in the continuity method for (F7).
For `h` with `CAlphaBound (closedBall 0 1) h α K` and every `ε > 0` there is a polynomial `p` with
`CAlphaBound (closedBall 0 1) (polyEval p) α (2 K)` and `|polyEval p - h| ≤ ε` on
`closedBall 0 1`.

Route (no mollification and no Stone–Weierstrass): extend `h` to `E n` keeping the Hölder
constant (McShane extension on the `α`-snowflake, `LipschitzOnWith.extend_real`, followed by a
clamp to `[-K, K]`), multiply by the cutoff `χ = clamp(2 - |x|)`, and average with the
Landau-type kernel `L_m(z) = (1 - |z|²/16)^m` restricted to `B̄₄`. Averaging against a
nonnegative kernel of mass one keeps the `C^α` bound (translation invariance of Lebesgue
measure); since `f χ` is supported in `B̄₂`, on `B̄₁` the average is `∫ f(y) L_m(x - y) dy`, a
polynomial in `x`; the kernel concentrates at `0`, which gives uniform convergence.

## Main results

* `CAlphaBound.exists_extension`: Hölder extension to the whole space with the same constant.
* `exists_integral_mul_eval_eq_polyEval`: `x ↦ ∫ f(y) Q(x, y) dy` is a polynomial.
* `exists_poly_approx`: the approximation theorem.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric MeasureTheory Filter Topology MvPolynomial

/-- **Hölder extension**: a `C^α` function on a set extends to the whole space with the same
bound. -/
theorem CAlphaBound.exists_extension {X : Type*} [PseudoMetricSpace X] {s : Set X} {f : X → ℝ}
    {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hK : 0 ≤ K) (hf : CAlphaBound s f α K) :
    ∃ g : X → ℝ, CAlphaBound univ g α K ∧ EqOn f g s := by
  set f' : Metric.Snowflaking X α hα₀ hα₁ → ℝ := fun z => f z.ofSnowflaking
  have hf' : LipschitzOnWith K.toNNReal f'
      (Metric.Snowflaking.ofSnowflaking ⁻¹' s) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ hK, Real.dist_eq]
    have := hf.abs_sub_le hx hy
    rwa [Metric.Snowflaking.dist_ofSnowflaking_ofSnowflaking,
      ← Real.rpow_mul dist_nonneg, inv_mul_cancel₀ hα₀.ne', Real.rpow_one] at this
  obtain ⟨g', hg', hfg'⟩ := hf'.extend_real
  set g : X → ℝ := fun x => max (min (g' (Metric.Snowflaking.toSnowflaking x)) K) (-K)
  refine ⟨g, fun x _ y _ => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · simp only [g]
    rw [_root_.abs_le]
    constructor
    · exact le_max_right _ _
    · exact max_le (min_le_right _ _) (by linarith)
  · have h1 := hg'.dist_le_mul (Metric.Snowflaking.toSnowflaking x)
      (Metric.Snowflaking.toSnowflaking y)
    rw [Real.coe_toNNReal _ hK, Metric.Snowflaking.dist_toSnowflaking_toSnowflaking,
      Real.dist_eq] at h1
    refine le_trans ?_ h1
    simp only [g]
    exact (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans (by simp))
  · have e := hfg' (show Metric.Snowflaking.toSnowflaking x ∈
      Metric.Snowflaking.ofSnowflaking ⁻¹' s from hx)
    simp only [f', Metric.Snowflaking.ofSnowflaking_toSnowflaking] at e
    simp only [g, ← e]
    have := hf.abs_le hx
    rw [_root_.abs_le] at this
    rw [min_eq_left this.2, max_eq_left this.1]

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- Evaluation at the pair `(x, y)`. -/
theorem continuous_eval_pair (Q : MvPolynomial (Fin n ⊕ Fin n) ℝ) (x : E n) :
    Continuous fun y : E n => eval (Sum.elim (fun i => x i) (fun i => y i)) Q := by
  refine (MvPolynomial.continuous_eval Q).comp (continuous_pi fun j => ?_)
  rcases j with i | i
  · exact continuous_const
  · exact (EuclideanSpace.proj i).continuous

/-- **Polynomiality of parameter integrals**: `x ↦ ∫ f(y) Q(x, y) dy` is a polynomial for `f`
continuous with compact support. -/
theorem exists_integral_mul_eval_eq_polyEval (Q : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    ∀ f : (E n) → ℝ, Continuous f → HasCompactSupport f →
      ∃ p : MvPolynomial (Fin n) ℝ, ∀ x : E n,
        ∫ y, f y * eval (Sum.elim (fun i => x i) (fun i => y i)) Q = polyEval p x := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    intro f _ _
    refine ⟨C ((∫ y, f y) * a), fun x => ?_⟩
    rw [polyEval_C]
    simp only [eval_C]
    exact integral_mul_const a f
  | add P Q hP hQ =>
    intro f hf hfs
    obtain ⟨p₁, h₁⟩ := hP f hf hfs
    obtain ⟨p₂, h₂⟩ := hQ f hf hfs
    refine ⟨p₁ + p₂, fun x => ?_⟩
    rw [polyEval_add, ← h₁, ← h₂, ← integral_add]
    · simp only [map_add, mul_add]
    · exact (hf.mul (continuous_eval_pair P x)).integrable_of_hasCompactSupport hfs.mul_right
    · exact (hf.mul (continuous_eval_pair Q x)).integrable_of_hasCompactSupport hfs.mul_right
  | mul_X P j hP =>
    intro f hf hfs
    rcases j with i | i
    · obtain ⟨p₁, h₁⟩ := hP f hf hfs
      refine ⟨p₁ * X i, fun x => ?_⟩
      rw [polyEval_mul, polyEval_X, ← h₁, ← integral_mul_const]
      congr 1; ext y
      simp only [map_mul, eval_X, Sum.elim_inl]
      ring
    · have hc : Continuous fun y : E n => f y * y i :=
        hf.mul (EuclideanSpace.proj i).continuous
      obtain ⟨p₁, h₁⟩ := hP (fun y => f y * y i) hc hfs.mul_right
      refine ⟨p₁, fun x => ?_⟩
      rw [← h₁]
      congr 1; ext y
      simp only [map_mul, eval_X, Sum.elim_inr]
      ring

/-- The Landau-type kernel `(1 - |z|²/16)^m`. -/
noncomputable def landau (m : ℕ) (z : E n) : ℝ := (1 - ‖z‖ ^ 2 / 16) ^ m

/-- The kernel as a polynomial in `(x, y)`, evaluated at `x - y`. -/
noncomputable def landauPoly (m : ℕ) : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  (1 - C (1 / 16) * ∑ i, (X (Sum.inl i) - X (Sum.inr i)) ^ 2) ^ m

theorem eval_landauPoly (m : ℕ) (x y : E n) :
    eval (Sum.elim (fun i => x i) (fun i => y i)) (landauPoly m) = landau m (x - y) := by
  rw [landauPoly, landau, EuclideanSpace.real_norm_sq_eq]
  simp only [map_pow, map_sub, map_one, map_mul, eval_C, map_sum, eval_X, Sum.elim_inl,
    Sum.elim_inr, PiLp.sub_apply]
  congr 1
  rw [Finset.mul_sum, Finset.sum_div]
  congr 1; congr 1; ext i; ring

theorem continuous_landau (m : ℕ) : Continuous (landau (n := n) m) := by
  unfold landau; fun_prop

theorem landau_nonneg (m : ℕ) {z : E n} (hz : z ∈ closedBall (0 : E n) 4) : 0 ≤ landau m z := by
  rw [mem_closedBall, dist_zero_right] at hz
  unfold landau
  apply pow_nonneg
  have : ‖z‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg z]
  linarith

theorem landau_le_of_le (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) {z : E n} (hz : ‖z‖ ≤ 4) (hδz : δ ≤ ‖z‖) :
    landau m z ≤ (1 - δ ^ 2 / 16) ^ m := by
  unfold landau
  have h0 : ‖z‖ ^ 2 ≤ 16 := by nlinarith [norm_nonneg z]
  have h1 : δ ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ hδ hδz 2
  exact pow_le_pow_left₀ (by linarith) (by linarith) m

theorem le_landau_of_le (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) {z : E n}
    (hz : ‖z‖ ≤ δ / 2) : (1 - δ ^ 2 / 64) ^ m ≤ landau m z := by
  unfold landau
  have h1 : ‖z‖ ^ 2 ≤ (δ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have h2 : δ ^ 2 ≤ 1 := by nlinarith
  exact pow_le_pow_left₀ (by nlinarith) (by nlinarith) m

/-- The mass of the kernel on `B̄₄`. -/
noncomputable def landauMass (n m : ℕ) : ℝ := ∫ z in closedBall (0 : E n) 4, landau m z

theorem integrableOn_landau (m : ℕ) :
    IntegrableOn (landau (n := n) m) (closedBall (0 : E n) 4) :=
  (continuous_landau m).continuousOn.integrableOn_compact (isCompact_closedBall _ _)

/-- Lower bound of the mass by the mass near `0`. -/
theorem landauMass_ge (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    volume.real (closedBall (0 : E n) (δ / 2)) * (1 - δ ^ 2 / 64) ^ m ≤ landauMass n m := by
  have hsub : closedBall (0 : E n) (δ / 2) ⊆ closedBall 0 4 :=
    closedBall_subset_closedBall (by linarith)
  calc volume.real (closedBall (0 : E n) (δ / 2)) * (1 - δ ^ 2 / 64) ^ m
      = ∫ _ in closedBall (0 : E n) (δ / 2), (1 - δ ^ 2 / 64) ^ m := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ z in closedBall (0 : E n) (δ / 2), landau m z := by
        refine setIntegral_mono_on ?_ ((integrableOn_landau m).mono_set hsub)
          measurableSet_closedBall fun z hz => le_landau_of_le m hδ.le hδ1
            (by rwa [mem_closedBall, dist_zero_right] at hz)
        exact integrableOn_const (measure_closedBall_lt_top.ne)
    _ ≤ landauMass n m :=
        setIntegral_mono_set (integrableOn_landau m)
          (ae_restrict_of_forall_mem measurableSet_closedBall fun z hz => landau_nonneg m hz)
          (Eventually.of_forall hsub)

theorem landauMass_pos (m : ℕ) : 0 < landauMass n m := by
  refine lt_of_lt_of_le ?_ (landauMass_ge (n := n) m one_pos le_rfl)
  refine mul_pos ?_ (pow_pos (by norm_num) m)
  rw [measureReal_def]
  exact ENNReal.toReal_pos (measure_closedBall_pos volume _ (by norm_num)).ne'
    measure_closedBall_lt_top.ne

/-- The kernel average `A_m f (x) = (∫_{B̄₄} L_m)⁻¹ ∫_{B̄₄} f(x - z) L_m(z) dz`. -/
noncomputable def landauAvg (m : ℕ) (f : (E n) → ℝ) (x : E n) : ℝ :=
  (landauMass n m)⁻¹ * ∫ z in closedBall (0 : E n) 4, f (x - z) * landau m z

/-- `|∫_{B̄₄} F L_m| ≤ ∫_{B̄₄} G L_m` when `|F| ≤ G` on `B̄₄`. -/
theorem abs_setIntegral_mul_landau_le (m : ℕ) {F G : (E n) → ℝ} (hF : Continuous F)
    (hG : Continuous G) (hFG : ∀ z ∈ closedBall (0 : E n) 4, |F z| ≤ G z) :
    |∫ z in closedBall (0 : E n) 4, F z * landau m z| ≤
      ∫ z in closedBall (0 : E n) 4, G z * landau m z := by
  have hc : IsCompact (closedBall (0 : E n) 4) := isCompact_closedBall _ _
  refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on ?_ ?_ measurableSet_closedBall
    fun z hz => ?_)
  · exact ((hF.mul (continuous_landau m)).abs).continuousOn.integrableOn_compact hc
  · exact (hG.mul (continuous_landau m)).continuousOn.integrableOn_compact hc
  · rw [abs_mul, abs_of_nonneg (landau_nonneg m hz)]
    exact mul_le_mul_of_nonneg_right (hFG z hz) (landau_nonneg m hz)

theorem setIntegral_const_mul_landau (m : ℕ) (c : ℝ) :
    ∫ z in closedBall (0 : E n) 4, c * landau m z = c * landauMass n m :=
  integral_const_mul c _

/-- Hölder functions are continuous. -/
theorem CAlphaBound.continuous {f : (E n) → ℝ} {α K : ℝ} (hα : 0 < α)
    (hf : CAlphaBound univ f α K) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_dist_tendsto_zero.2 ?_
  have ht : Tendsto (fun y => K * dist y x ^ α) (𝓝 x) (𝓝 0) := by
    have : Tendsto (fun y => dist y x ^ α) (𝓝 x) (𝓝 (dist x x ^ α)) :=
      ((continuous_id.dist continuous_const).rpow_const fun _ => Or.inr hα.le).tendsto x
    rw [dist_self, Real.zero_rpow hα.ne'] at this
    simpa using this.const_mul K
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) ht
  rw [Real.dist_eq]
  exact hf.abs_sub_le (mem_univ y) (mem_univ x)

/-- Averaging keeps the `C^α` bound. -/
theorem CAlphaBound.landauAvg (m : ℕ) {f : (E n) → ℝ} {α K : ℝ} (hα : 0 < α)
    (hf : CAlphaBound univ f α K) : CAlphaBound univ (landauAvg m f) α K := by
  have hfc := hf.continuous hα
  have hM := landauMass_pos (n := n) m
  intro x _ y _
  have hK : 0 ≤ K := hf.nonneg (mem_univ x)
  have hc : ∀ w : E n, Continuous fun z : E n => f (w - z) :=
    fun w => hfc.comp (continuous_const.sub continuous_id)
  constructor
  · have h := abs_setIntegral_mul_landau_le m (hc x) continuous_const
      (fun z _ => hf.abs_le (mem_univ (x - z)))
    rw [setIntegral_const_mul_landau] at h
    unfold MongeAmpere.landauAvg
    rw [abs_mul, abs_of_pos (inv_pos.2 hM)]
    calc (landauMass n m)⁻¹ * |∫ z in closedBall (0 : E n) 4, f (x - z) * landau m z|
        ≤ (landauMass n m)⁻¹ * (K * landauMass n m) :=
          mul_le_mul_of_nonneg_left h (inv_pos.2 hM).le
      _ = K := by field_simp
  · have h := abs_setIntegral_mul_landau_le m ((hc x).sub (hc y)) continuous_const
      (fun z _ => by
        have := hf.abs_sub_le (mem_univ (x - z)) (mem_univ (y - z))
        rwa [dist_sub_right] at this)
    rw [setIntegral_const_mul_landau] at h
    have hcomp : IsCompact (closedBall (0 : E n) 4) := isCompact_closedBall _ _
    have hi : ∀ w : E n, IntegrableOn (fun z => f (w - z) * landau m z) (closedBall 0 4) :=
      fun w => ((hc w).mul (continuous_landau m)).continuousOn.integrableOn_compact hcomp
    unfold MongeAmpere.landauAvg
    rw [← mul_sub, ← integral_sub (hi x) (hi y), abs_mul, abs_of_pos (inv_pos.2 hM)]
    simp_rw [← sub_mul]
    calc (landauMass n m)⁻¹ *
          |∫ z in closedBall (0 : E n) 4, (f (x - z) - f (y - z)) * landau m z|
        ≤ (landauMass n m)⁻¹ * (K * dist x y ^ α * landauMass n m) :=
          mul_le_mul_of_nonneg_left h (inv_pos.2 hM).le
      _ = K * dist x y ^ α := by field_simp

/-- The deviation of the average: `|A_m f x - f x| ≤ K (∫ L_m)⁻¹ ∫_{B̄₄} |z|^α L_m(z) dz`. -/
theorem abs_landauAvg_sub_le (m : ℕ) {f : (E n) → ℝ} {α K : ℝ} (hα : 0 < α)
    (hf : CAlphaBound univ f α K) (x : E n) :
    |landauAvg m f x - f x| ≤
      K * ((landauMass n m)⁻¹ * ∫ z in closedBall (0 : E n) 4, ‖z‖ ^ α * landau m z) := by
  have hfc := hf.continuous hα
  have hM := landauMass_pos (n := n) m
  have hcomp : IsCompact (closedBall (0 : E n) 4) := isCompact_closedBall _ _
  have hc : Continuous fun z : E n => f (x - z) := hfc.comp (continuous_const.sub continuous_id)
  have hG : Continuous fun z : E n => K * ‖z‖ ^ α :=
    continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr hα.le)
  have h := abs_setIntegral_mul_landau_le m (hc.sub continuous_const) hG (fun z _ => by
    have := hf.abs_sub_le (mem_univ (x - z)) (mem_univ x)
    rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg] at this)
  have e1 : f x = (landauMass n m)⁻¹ * ∫ z in closedBall (0 : E n) 4, f x * landau m z := by
    rw [setIntegral_const_mul_landau]; field_simp
  have hi1 : IntegrableOn (fun z => f (x - z) * landau m z) (closedBall 0 4) :=
    (hc.mul (continuous_landau m)).continuousOn.integrableOn_compact hcomp
  have hi2 : IntegrableOn (fun z : E n => f x * landau m z) (closedBall 0 4) :=
    (continuous_const.mul (continuous_landau m)).continuousOn.integrableOn_compact hcomp
  unfold MongeAmpere.landauAvg
  rw [e1, ← mul_sub, ← integral_sub hi1 hi2, abs_mul, abs_of_pos (inv_pos.2 hM)]
  simp_rw [← sub_mul]
  have e2 : ∫ z in closedBall (0 : E n) 4, K * ‖z‖ ^ α * landau m z =
      K * ∫ z in closedBall (0 : E n) 4, ‖z‖ ^ α * landau m z := by
    rw [← integral_const_mul]; simp_rw [mul_assoc]
  rw [e2] at h
  calc (landauMass n m)⁻¹ * |∫ z in closedBall (0 : E n) 4, (f (x - z) - f x) * landau m z|
      ≤ (landauMass n m)⁻¹ * (K * ∫ z in closedBall (0 : E n) 4, ‖z‖ ^ α * landau m z) :=
        mul_le_mul_of_nonneg_left h (inv_pos.2 hM).le
    _ = _ := by ring

/-- **Concentration of the kernel**: `∫_{B̄₄} |z|^α L_m ≤ ε ∫_{B̄₄} L_m` for some `m`. -/
theorem exists_landau_concentration {α ε : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (hε : 0 < ε) :
    ∃ m : ℕ, ∫ z in closedBall (0 : E n) 4, ‖z‖ ^ α * landau m z ≤ ε * landauMass n m := by
  obtain ⟨δ, hδ0, hδ1, hδε⟩ := exists_small (tendsto_rpow_nhdsGT_zero hα₀) (half_pos hε) one_pos
  set q₁ : ℝ := 1 - δ ^ 2 / 16 with hq₁
  set q₂ : ℝ := 1 - δ ^ 2 / 64 with hq₂
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hδ2' : 0 < δ ^ 2 := by positivity
  have hq₁0 : 0 ≤ q₁ := by rw [hq₁]; linarith
  have hq₂0 : 0 < q₂ := by rw [hq₂]; linarith
  have hr0 : 0 ≤ q₁ / q₂ := div_nonneg hq₁0 hq₂0.le
  have hr1 : q₁ / q₂ < 1 := by rw [div_lt_one hq₂0, hq₁, hq₂]; linarith
  set V₄ := volume.real (closedBall (0 : E n) 4) with hV₄
  set Vδ := volume.real (closedBall (0 : E n) (δ / 2)) with hVδ
  have hV₄0 : 0 ≤ V₄ := measureReal_nonneg
  have hVδ0 : 0 < Vδ := by
    rw [hVδ, measureReal_def]
    exact ENNReal.toReal_pos (measure_closedBall_pos volume _ (by positivity)).ne'
      measure_closedBall_lt_top.ne
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε * Vδ / (8 * V₄ + 1) by positivity) hr1
  refine ⟨m, ?_⟩
  have hcomp : IsCompact (closedBall (0 : E n) 4) := isCompact_closedBall _ _
  have hpt : ∀ z ∈ closedBall (0 : E n) 4,
      ‖z‖ ^ α * landau m z ≤ δ ^ α * landau m z + 4 * q₁ ^ m := by
    intro z hz
    have hL0 := landau_nonneg m hz
    have hz4 : ‖z‖ ≤ 4 := by rwa [mem_closedBall, dist_zero_right] at hz
    have hq : 0 ≤ 4 * q₁ ^ m := by positivity
    rcases le_or_gt ‖z‖ δ with h | h
    · have := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg z) h hα₀.le) hL0
      linarith
    · have hL := landau_le_of_le m hδ0.le hz4 h.le
      have h4 : ‖z‖ ^ α ≤ 4 := by
        calc ‖z‖ ^ α ≤ 4 ^ α := Real.rpow_le_rpow (norm_nonneg z) hz4 hα₀.le
          _ ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα₁
          _ = 4 := Real.rpow_one 4
      have := mul_le_mul h4 hL hL0 (by norm_num)
      have : 0 ≤ δ ^ α * landau m z := mul_nonneg (Real.rpow_nonneg hδ0.le _) hL0
      linarith
  have hint : ∫ z in closedBall (0 : E n) 4, ‖z‖ ^ α * landau m z ≤
      δ ^ α * landauMass n m + 4 * q₁ ^ m * V₄ := by
    have hi1 : IntegrableOn (fun z : E n => δ ^ α * landau m z) (closedBall 0 4) :=
      (continuous_const.mul (continuous_landau m)).continuousOn.integrableOn_compact hcomp
    have hi2 : IntegrableOn (fun _ : E n => 4 * q₁ ^ m) (closedBall (0 : E n) 4) :=
      integrableOn_const measure_closedBall_lt_top.ne
    refine (setIntegral_mono_on ?_ (hi1.add hi2) measurableSet_closedBall hpt).trans_eq ?_
    · exact ((continuous_norm.rpow_const fun _ => Or.inr hα₀.le).mul
        (continuous_landau m)).continuousOn.integrableOn_compact hcomp
    · simp only [Pi.add_apply]
      rw [integral_add hi1 hi2, setIntegral_const_mul_landau, setIntegral_const, smul_eq_mul]
      ring
  have hmass := landauMass_ge (n := n) m hδ0 hδ1
  have hq1 : q₁ ^ m = (q₁ / q₂) ^ m * q₂ ^ m := by
    rw [div_pow, div_mul_cancel₀ _ (pow_pos hq₂0 m).ne']
  have hkey : 4 * V₄ * (q₁ / q₂) ^ m ≤ ε / 2 * Vδ := by
    have h1 : (8 * V₄ + 1) * (q₁ / q₂) ^ m ≤ ε * Vδ := by
      rw [lt_div_iff₀ (by positivity)] at hm; linarith
    have : 0 ≤ (q₁ / q₂) ^ m := pow_nonneg hr0 m
    nlinarith
  have hq2m : 0 ≤ q₂ ^ m := (pow_pos hq₂0 m).le
  have h2 : 4 * q₁ ^ m * V₄ ≤ ε / 2 * landauMass n m := by
    rw [hq1]
    calc 4 * ((q₁ / q₂) ^ m * q₂ ^ m) * V₄ = 4 * V₄ * (q₁ / q₂) ^ m * q₂ ^ m := by ring
      _ ≤ ε / 2 * Vδ * q₂ ^ m := mul_le_mul_of_nonneg_right hkey hq2m
      _ = ε / 2 * (Vδ * q₂ ^ m) := by ring
      _ ≤ ε / 2 * landauMass n m := mul_le_mul_of_nonneg_left hmass (by positivity)
  have h3 : δ ^ α * landauMass n m ≤ ε / 2 * landauMass n m :=
    mul_le_mul_of_nonneg_right hδε (landauMass_pos m).le
  linarith

/-- **The average is a polynomial** on `B̄₂` when `f` vanishes outside `B̄₂`. -/
theorem exists_landauAvg_eq_polyEval (m : ℕ) {f : (E n) → ℝ} (hf : Continuous f)
    (hfs : ∀ x, x ∉ closedBall (0 : E n) 2 → f x = 0) :
    ∃ p : MvPolynomial (Fin n) ℝ, ∀ x ∈ closedBall (0 : E n) 2,
      landauAvg m f x = polyEval p x := by
  have hcs : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall _ _) hfs
  obtain ⟨p₀, hp₀⟩ := exists_integral_mul_eval_eq_polyEval (landauPoly (n := n) m) f hf hcs
  refine ⟨C (landauMass n m)⁻¹ * p₀, fun x hx => ?_⟩
  rw [polyEval_mul, polyEval_C, ← hp₀]
  unfold MongeAmpere.landauAvg
  congr 1
  have hx2 : ‖x‖ ≤ 2 := by rwa [mem_closedBall, dist_zero_right] at hx
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => ?_)]
  · have h1 := Measure.integral_comp_smul volume
      (fun w : E n => f (x + w) * landau m (-w)) (-1 : ℝ)
    simp only [neg_one_smul, neg_neg, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one,
      one_smul, ← sub_eq_add_neg] at h1
    have h2 := integral_add_left_eq_self (μ := volume)
      (fun w : E n => f w * landau m (x - w)) x
    simp only [sub_add_cancel_left] at h2
    have e : ∀ w : E n, landau m (-w) = landau m w := fun w => by simp [landau]
    simp_rw [e] at h1 h2
    rw [h1, h2]
    simp_rw [eval_landauPoly]
  · rw [mem_closedBall, dist_zero_right, not_le] at hz
    rw [hfs (x - z) (by
      rw [mem_closedBall, dist_zero_right, not_le]
      have := norm_sub_norm_le z x
      rw [norm_sub_rev] at this
      linarith), zero_mul]

/-- The cutoff `χ = clamp(2 - |x|)` is `C^α` with constant `1`. -/
theorem cAlphaBound_cutoff {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    CAlphaBound univ (fun x : E n => max 0 (min 1 (2 - ‖x‖))) α 1 := by
  intro x _ y _
  have hb : ∀ w : E n, 0 ≤ max 0 (min 1 (2 - ‖w‖)) ∧ max 0 (min 1 (2 - ‖w‖)) ≤ 1 :=
    fun w => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨by rw [abs_of_nonneg (hb x).1]; exact (hb x).2, ?_⟩
  have h1 : |max 0 (min 1 (2 - ‖x‖)) - max 0 (min 1 (2 - ‖y‖))| ≤ dist x y := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
    rw [show 2 - ‖x‖ - (2 - ‖y‖) = ‖y‖ - ‖x‖ by ring, dist_eq_norm, abs_sub_comm]
    exact abs_norm_sub_norm_le x y
  have h2 : |max 0 (min 1 (2 - ‖x‖)) - max 0 (min 1 (2 - ‖y‖))| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hb x, hb y]
  rw [one_mul]
  rcases le_or_gt (dist x y) 1 with h | h
  · rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with h0 | h0
    · rw [← h0] at h1 ⊢; rw [Real.zero_rpow hα₀.ne']; exact h1
    · refine h1.trans ?_
      calc dist x y = dist x y ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ dist x y ^ α := Real.rpow_le_rpow_of_exponent_ge h0 h hα₁
  · exact h2.trans (Real.one_le_rpow h.le hα₀.le)

/-- **Step L4**: polynomial approximation of `C^α(B̄₁)` data with uniform `C^α` bounds. -/
theorem exists_poly_approx {α K : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) {h : (E n) → ℝ}
    (hh : CAlphaBound (closedBall (0 : E n) 1) h α K) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin n) ℝ, CAlphaBound (closedBall (0 : E n) 1) (polyEval p) α (2 * K) ∧
      ∀ x ∈ closedBall (0 : E n) 1, |polyEval p x - h x| ≤ ε := by
  have hK : 0 ≤ K := hh.nonneg (mem_closedBall_self zero_le_one)
  obtain ⟨g, hg, hgh⟩ := hh.exists_extension hα₀ hα₁ hK
  set χ : (E n) → ℝ := fun x => max 0 (min 1 (2 - ‖x‖)) with hχ
  set f : (E n) → ℝ := fun x => g x * χ x with hfdef
  have hf : CAlphaBound univ f α (2 * K) := by
    have := hg.mul (cAlphaBound_cutoff hα₀ hα₁)
    rwa [mul_one] at this
  have hfh : ∀ x ∈ closedBall (0 : E n) 1, f x = h x := by
    intro x hx
    have hx1 : ‖x‖ ≤ 1 := by rwa [mem_closedBall, dist_zero_right] at hx
    simp only [hfdef, hχ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one, hgh hx]
  have hf0 : ∀ x, x ∉ closedBall (0 : E n) 2 → f x = 0 := by
    intro x hx
    rw [mem_closedBall, dist_zero_right, not_le] at hx
    simp only [hfdef, hχ]
    rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_zero]
  obtain ⟨m, hm⟩ := exists_landau_concentration (n := n) hα₀ hα₁
    (show 0 < ε / (2 * K + 1) by positivity)
  obtain ⟨p, hp⟩ := exists_landauAvg_eq_polyEval m (hf.continuous hα₀) hf0
  have hp1 : ∀ x ∈ closedBall (0 : E n) 1, landauAvg m f x = polyEval p x :=
    fun x hx => hp x (closedBall_subset_closedBall (by norm_num) hx)
  have hA := hf.landauAvg m hα₀
  refine ⟨p, fun x hx y hy => ?_, fun x hx => ?_⟩
  · rw [← hp1 x hx, ← hp1 y hy]
    exact hA x (mem_univ x) y (mem_univ y)
  · rw [← hp1 x hx, ← hfh x hx]
    refine (abs_landauAvg_sub_le m hα₀ hf x).trans ?_
    have hM := landauMass_pos (n := n) m
    have h1 : (landauMass n m)⁻¹ * ∫ z in closedBall (0 : E n) 4, ‖z‖ ^ α * landau m z ≤
        ε / (2 * K + 1) := by
      rw [inv_mul_le_iff₀ hM]; linarith
    calc 2 * K * ((landauMass n m)⁻¹ * ∫ z in closedBall (0 : E n) 4, ‖z‖ ^ α * landau m z)
        ≤ 2 * K * (ε / (2 * K + 1)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end MongeAmpere

end
