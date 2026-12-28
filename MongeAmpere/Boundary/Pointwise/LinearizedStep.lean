/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pointwise.QuadraticPolynomials
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import MongeAmpere.InteriorC2Alpha.LinearizedCoefficients
import MongeAmpere.Elliptic.LinearDirichlet.HalfBallVariableCoefficients
import MongeAmpere.Elliptic.LinearDirichlet.HalfBallLaplace
import MongeAmpere.Dirichlet.Smooth.Continuity.Closedness
import MongeAmpere.Dirichlet.Smooth.InteriorRegularity.AveragedInverse
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.PathC2Bound
import MongeAmpere.Dirichlet.Smooth.GlobalHolder.BoundaryAuxiliary
import MongeAmpere.Dirichlet.Smooth.BoundaryRegularity.ChartEquation
import MongeAmpere.Basic.JacobiFormula
import MongeAmpere.Viscosity.Stability
import MongeAmpere.Analysis.TaylorHolder

/-!
# The linear step of Savin's Lemma 7.6

Source: O. Savin, JAMS 26 (2013), arXiv 1101.5436, proof of Lemma 7.6, (7.11) (pp. 35–36).

Let `P = quadP A` with `A` in Savin's class (`QuadClass`), and let `w` be convex with
`‖w‖_{C^{2,β}(B⁺_{c₀})} ≤ c₀⁻¹` (the output of the half-domain Pogorelov estimate, Thm 6.4),
`det D²w = 1` in `B⁺_{c₀}` and `|w - P| ≤ K ε x_n` there. Then `u = w - P` solves
`∑ a_ij ∂_ij u = 0` with `a = ∫₀¹ (A + t(D²w - A))⁻¹ dt` (MA `regCoeff`, since
`log det D²w = log det A = 0`), which is `C^β`, symmetric and uniformly elliptic; MA's half-ball
Schauder estimate `exists_hasC2AlphaBound_halfBall_var_ball` gives `‖u‖_{C^{2,β}} ≤ C ε` near `0`.
The second-order Taylor polynomial of `u` at the face point `0` (limits of `Du`, `D²u` along
`t e`, `t → 0⁺`) vanishes on the face, so (`exists_linear_step`)

  `|w - P - γ x_n - P̃| ≤ C₃ ε |x|^{2+β}` in `B⁺_{r₃}`,  `P̃ = 0` on `{x_n = 0}`,
  `det(D²P + D²P̃) = 1`, `|γ|, ‖D²P̃‖ ≤ C₃ ε`

(Savin's (7.11) with `|x|^{2+β}` in place of `|x|³`; `β > α` is what the iteration needs).

Deviation from the requested statement: `w` is assumed convex on `B⁺_{c₀}` (Savin's `w` is a
convex solution); this gives `D²w ≥ 0`, hence (with `det D²w = 1` and `|D²w| ≤ c₀⁻¹`) the uniform
ellipticity of `D²w`.
-/

public section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MongeAmpere.BoundaryPointwise

open MongeAmpere

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### Small helpers -/

theorem quadP_eq_add (A : E →L[ℝ] E) : (fun y => quadP A y + ⟪(0 : E), y⟫ + 0) = quadP A := by
  funext y; simp

theorem hessian_quadP {A : E →L[ℝ] E} (hA : IsSymmOp A) (x : E) : hessian (quadP A) x = A := by
  have := hessian_quadP_add hA 0 0 x
  rwa [quadP_eq_add] at this

theorem gradient_quadP {A : E →L[ℝ] E} (hA : IsSymmOp A) : gradient (quadP A) = fun x => A x := by
  have := gradient_quadP_add hA 0 0
  rw [quadP_eq_add] at this
  rw [this]; funext x; simp

theorem contDiff_quadP (A : E →L[ℝ] E) {k : WithTop ℕ∞} : ContDiff ℝ k (quadP A) := by
  have := contDiff_quadP_add A 0 0 (k := k)
  rwa [quadP_eq_add] at this

theorem convex_halfBall (e : E) (s : ℝ) : Convex ℝ (ball (0 : E) s ∩ {x | 0 < ⟪x, e⟫}) := by
  refine (convex_ball 0 s).inter ?_
  intro x hx y hy a b ha hb hab
  simp only [mem_setOf_eq, inner_add_left, real_inner_smul_left] at hx hy ⊢
  rcases ha.eq_or_lt with h | h
  · subst h; simp only [zero_add] at hab; subst hab; simpa using hy
  · nlinarith [mul_pos h hx, mul_nonneg hb hy.le]

theorem isOpen_halfBall (e : E) (s : ℝ) : IsOpen (ball (0 : E) s ∩ {x | 0 < ⟪x, e⟫}) :=
  isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.inner continuous_const))

/-- A uniform bound on the tail distances gives a Cauchy sequence. -/
theorem cauchySeq_of_dist_le {X : Type*} [PseudoMetricSpace X] {f : ℕ → X} {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ N m, N ≤ m → dist (f m) (f N) ≤ b N) : CauchySeq f := by
  refine Metric.cauchySeq_iff'.2 fun δ hδ => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hb.eventually (gt_mem_nhds hδ))
  exact ⟨N, fun m hm => (h N m hm).trans_lt (hN N le_rfl)⟩

theorem tendsto_clm_apply {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ι : Type*} {l : Filter ι} {f : ι → X →L[ℝ] Y}
    {g : ι → X} {f₀ : X →L[ℝ] Y} {g₀ : X} (hf : Tendsto f l (𝓝 f₀)) (hg : Tendsto g l (𝓝 g₀)) :
    Tendsto (fun k => f k (g k)) l (𝓝 (f₀ g₀)) :=
  (isBoundedBilinearMap_apply.continuous.tendsto (f₀, g₀)).comp (hf.prodMk_nhds hg)

/-- If `|l a + l² b| ≤ c l² l^β` for all small `l > 0`, then `a = b = 0`. -/
theorem eq_zero_of_scaling {a b c β l₀ : ℝ} (hβ : 0 < β) (hl₀ : 0 < l₀)
    (h : ∀ l, 0 < l → l < l₀ → |l * a + l ^ 2 * b| ≤ c * (l ^ 2 * l ^ β)) : a = 0 ∧ b = 0 := by
  have hev : ∀ᶠ l in 𝓝[>] (0 : ℝ), l ∈ Ioo 0 l₀ := Ioo_mem_nhdsGT hl₀
  have hcont : ∀ d : ℝ, Tendsto (fun l : ℝ => l * d + c * l * l ^ β) (𝓝[>] 0) (𝓝 0) := by
    intro d
    have h1 : ContinuousAt (fun l : ℝ => l * d + c * l * l ^ β) 0 :=
      (continuousAt_id.mul continuousAt_const).add
        ((continuousAt_const.mul continuousAt_id).mul
          (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)))
    have h2 := h1.tendsto
    simp only [zero_mul, mul_zero, zero_add, Real.zero_rpow hβ.ne'] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have ha : a = 0 := by
    have hle : |a| ≤ 0 := by
      refine ge_of_tendsto (hcont |b|) (hev.mono fun l hl => ?_)
      have h1 := h l hl.1 hl.2
      have e1 : l * a + l ^ 2 * b = l * (a + l * b) := by ring
      rw [e1, abs_mul, abs_of_pos hl.1] at h1
      have h2 : |a + l * b| ≤ c * l * l ^ β := by
        have : l * |a + l * b| ≤ l * (c * l * l ^ β) := by nlinarith
        exact le_of_mul_le_mul_left this hl.1
      have h3 : |a| ≤ |a + l * b| + |l * b| := by
        have := abs_sub (a + l * b) (l * b)
        simpa using this
      rw [abs_mul, abs_of_pos hl.1] at h3
      linarith
    exact abs_nonpos_iff.1 hle
  refine ⟨ha, ?_⟩
  have hle : |b| ≤ 0 := by
    have hc0 : Tendsto (fun l : ℝ => c * l ^ β) (𝓝[>] 0) (𝓝 0) := by
      have h1 : ContinuousAt (fun l : ℝ => c * l ^ β) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le))
      have h2 := h1.tendsto
      simp only [Real.zero_rpow hβ.ne', mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hc0 (hev.mono fun l hl => ?_)
    have h1 := h l hl.1 hl.2
    rw [ha, mul_zero, zero_add, abs_mul, abs_of_pos (pow_pos hl.1 2)] at h1
    have hl2 : 0 < l ^ 2 := pow_pos hl.1 2
    have : l ^ 2 * |b| ≤ l ^ 2 * (c * l ^ β) := by nlinarith
    exact le_of_mul_le_mul_left this hl2
  exact abs_nonpos_iff.1 hle

/-! ### Taylor expansion at the face point `0` -/

theorem faceSeq_facts {e : E} (he : ‖e‖ = 1) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    0 < s / ((k + 2 : ℕ) : ℝ) ∧ s / ((k + 2 : ℕ) : ℝ) < s ∧
      ‖(s / ((k + 2 : ℕ) : ℝ)) • e‖ = s / ((k + 2 : ℕ) : ℝ) ∧
      ⟪(s / ((k + 2 : ℕ) : ℝ)) • e, e⟫ = s / ((k + 2 : ℕ) : ℝ) := by
  have hk : (1 : ℝ) < ((k + 2 : ℕ) : ℝ) := by norm_cast; omega
  have hk0 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by linarith
  have ht : 0 < s / ((k + 2 : ℕ) : ℝ) := div_pos hs hk0
  refine ⟨ht, div_lt_self hs hk, ?_, ?_⟩
  · rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring

/-- **Second-order Taylor expansion at a face point.** If `‖u‖_{C^{2,β}(B⁺_s)} ≤ C` and
`|u| ≤ M x_n`, the limits `G₀ = lim Du(t e)`, `F₀ = lim D²u(t e)` (`t → 0⁺`) exist, vanish on
the face, and `|u(x) - G₀ x - F₀(x, x)/2| ≤ C |x|^{2+β}` in `B⁺_s`. -/
theorem exists_face_taylor {e : E} (he : ‖e‖ = 1) {s β C M : ℝ} (hs : 0 < s) (hβ0 : 0 < β)
    (hC : 0 ≤ C) {u : E → ℝ}
    (hu : MongeAmpere.HasC2AlphaBound (ball (0 : E) s ∩ {x | 0 < ⟪x, e⟫}) u β C)
    (hbd : ∀ x ∈ ball (0 : E) s ∩ {x | 0 < ⟪x, e⟫}, |u x| ≤ M * ⟪x, e⟫) :
    ∃ (G₀ : E →L[ℝ] ℝ) (F₀ : E →L[ℝ] E →L[ℝ] ℝ), ‖G₀‖ ≤ C ∧ ‖F₀‖ ≤ C ∧
      (∀ v z, F₀ v z = F₀ z v) ∧
      Tendsto (fun k : ℕ => fderiv ℝ (fderiv ℝ u) ((s / ((k + 2 : ℕ) : ℝ)) • e)) atTop
        (𝓝 F₀) ∧
      (∀ z, ⟪z, e⟫ = 0 → G₀ z = 0 ∧ F₀ z z = 0) ∧
      ∀ x ∈ ball (0 : E) s ∩ {x | 0 < ⟪x, e⟫},
        |u x - G₀ x - F₀ x x / 2| ≤ C * ‖x‖ ^ (2 + β) := by
  set V := ball (0 : E) s ∩ {x | 0 < ⟪x, e⟫} with hV
  obtain ⟨hVo, hu2, hb⟩ := hu
  have hVc : Convex ℝ V := convex_halfBall e s
  set t : ℕ → ℝ := fun k => s / ((k + 2 : ℕ) : ℝ) with ht_def
  set y : ℕ → E := fun k => t k • e with hy_def
  have hyV : ∀ k, y k ∈ V := fun k => by
    obtain ⟨h1, h2, h3, h4⟩ := faceSeq_facts he hs k
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right]; simp only [hy_def, ht_def]; rw [h3]; exact h2
    · simp only [mem_setOf_eq, hy_def, ht_def]; rw [h4]; exact h1
  have hyt : ∀ k, ⟪y k, e⟫ = t k := fun k => (faceSeq_facts he hs k).2.2.2
  have ht0 : ∀ k, 0 < t k := fun k => (faceSeq_facts he hs k).1
  have htmono : ∀ N m, N ≤ m → t m ≤ t N := fun N m hNm => by
    simp only [ht_def]
    refine div_le_div_of_nonneg_left hs.le (by positivity) ?_
    exact_mod_cast (by omega : N + 2 ≤ m + 2)
  have httend : Tendsto t atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat s).comp (tendsto_add_atTop_nat 2)
  have hdist : ∀ N m, N ≤ m → ‖y m - y N‖ ≤ t N := fun N m hNm => by
    simp only [hy_def]
    rw [← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [htmono N m hNm])]
    linarith [ht0 m]
  have hytend : Tendsto y atTop (𝓝 0) := by
    have := httend.smul_const e
    rwa [zero_smul] at this
  have hdG : ∀ x ∈ V, DifferentiableAt ℝ (fderiv ℝ u) x := fun x hx =>
    ((hu2.fderiv_of_isOpen hVo (m := 1) (by norm_num)).differentiableOn (by norm_num))
      |>.differentiableAt (hVo.mem_nhds hx)
  -- the Cauchy sequences `D²u(y_k)`, `Du(y_k)`
  have hFc : CauchySeq (fun k => fderiv ℝ (fderiv ℝ u) (y k)) := by
    refine cauchySeq_of_dist_le (b := fun N => C * t N ^ β) ?_ fun N m hNm => ?_
    · have h1 := ((Real.continuousAt_rpow_const 0 β (Or.inr hβ0.le)).tendsto.comp
        httend).const_mul C
      simpa [Real.zero_rpow hβ0.ne'] using h1
    · rw [dist_eq_norm]
      refine ((hb _ (hyV m) _ (hyV N)).2.2.2).trans ?_
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hdist N m hNm) hβ0.le) hC
  have hGc : CauchySeq (fun k => fderiv ℝ u (y k)) := by
    refine cauchySeq_of_dist_le (b := fun N => C * t N) ?_ fun N m hNm => ?_
    · simpa using httend.const_mul C
    · rw [dist_eq_norm]
      have := hVc.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ u) hdG
        (fun x hx => (hb x hx x hx).2.2.1) (hyV N) (hyV m)
      exact this.trans (mul_le_mul_of_nonneg_left (hdist N m hNm) hC)
  obtain ⟨F₀, hF₀⟩ := cauchySeq_tendsto_of_complete hFc
  obtain ⟨G₀, hG₀⟩ := cauchySeq_tendsto_of_complete hGc
  have hG₀n : ‖G₀‖ ≤ C := le_of_tendsto' hG₀.norm fun k => (hb _ (hyV k) _ (hyV k)).2.1
  have hF₀n : ‖F₀‖ ≤ C := le_of_tendsto' hF₀.norm fun k => (hb _ (hyV k) _ (hyV k)).2.2.1
  have hsymm : ∀ v z, F₀ v z = F₀ z v := fun v z => by
    have h1 : Tendsto (fun k => fderiv ℝ (fderiv ℝ u) (y k) v z) atTop (𝓝 (F₀ v z)) :=
      tendsto_clm_apply (tendsto_clm_apply hF₀ tendsto_const_nhds) tendsto_const_nhds
    have h2 : Tendsto (fun k => fderiv ℝ (fderiv ℝ u) (y k) v z) atTop (𝓝 (F₀ z v)) := by
      have h3 := tendsto_clm_apply (tendsto_clm_apply hF₀ (tendsto_const_nhds (x := z)))
        (tendsto_const_nhds (x := v))
      refine h3.congr fun k => ?_
      exact ((hu2.contDiffAt (hVo.mem_nhds (hyV k))).isSymmSndFDerivAt (by simp)).eq z v
    exact tendsto_nhds_unique h1 h2
  have hu0 : Tendsto (fun k => u (y k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => |M| * t k) (fun k => ?_) (by
      simpa using httend.const_mul |M|)
    rw [Real.norm_eq_abs]
    refine (hbd _ (hyV k)).trans ?_
    rw [hyt k]
    exact mul_le_mul_of_nonneg_right (le_abs_self M) (ht0 k).le
  -- Taylor's formula at `y_k`, then `k → ∞`
  have htay : ∀ x ∈ V, |u x - G₀ x - F₀ x x / 2| ≤ C * ‖x‖ ^ (2 + β) := by
    intro x hx
    have hk : ∀ k, |u x - (u (y k) + fderiv ℝ u (y k) (x - y k) +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ u) (y k) (x - y k) (x - y k))|
        ≤ C / ((1 + β) * (2 + β)) * ‖x - y k‖ ^ (2 + β) := fun k => by
      have := norm_sub_taylor_two_le_of_holder (f := u) (U := V) (K := V) (x₀ := y k) (x := x)
        (H := C) (α := β) hVo hu2 subset_rfl hVc (hyV k) hx hβ0.le fun z hz => by
          have := (hb z hz (y k) (hyV k)).2.2.2
          rwa [dist_eq_norm] at this
      rwa [Real.norm_eq_abs] at this
    have hxy : Tendsto (fun k => x - y k) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.sub hytend
    have hL : Tendsto (fun k => |u x - (u (y k) + fderiv ℝ u (y k) (x - y k) +
        (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ u) (y k) (x - y k) (x - y k))|) atTop
        (𝓝 |u x - (0 + G₀ x + (1 / 2 : ℝ) • F₀ x x)|) :=
      (tendsto_const_nhds.sub ((hu0.add (tendsto_clm_apply hG₀ hxy)).add
        ((tendsto_clm_apply (tendsto_clm_apply hF₀ hxy) hxy).const_smul (1 / 2 : ℝ)))).abs
    have hR : Tendsto (fun k => C / ((1 + β) * (2 + β)) * ‖x - y k‖ ^ (2 + β)) atTop
        (𝓝 (C / ((1 + β) * (2 + β)) * ‖x‖ ^ (2 + β))) :=
      ((Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))).tendsto.comp
        hxy.norm).const_mul _
    have h1 := le_of_tendsto_of_tendsto' hL hR hk
    have hden : 1 ≤ (1 + β) * (2 + β) := by nlinarith
    have h2 : C / ((1 + β) * (2 + β)) ≤ C := div_le_self hC hden
    have h3 : |u x - G₀ x - F₀ x x / 2| = |u x - (0 + G₀ x + (1 / 2 : ℝ) • F₀ x x)| := by
      congr 1; simp only [smul_eq_mul, zero_add]; ring
    rw [h3]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (norm_nonneg _) _))
  -- the expansion on the face, by `x = z + τ e`, `τ → 0⁺`
  have hface1 : ∀ z, ⟪z, e⟫ = 0 → ‖z‖ < s → |G₀ z + F₀ z z / 2| ≤ C * ‖z‖ ^ (2 + β) := by
    intro z hz hzs
    have hpos : 0 < s - ‖z‖ := by linarith
    have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 (s - ‖z‖) := Ioo_mem_nhdsGT hpos
    have hze : ∀ τ : ℝ, ⟪z + τ • e, e⟫ = τ := fun τ => by
      rw [inner_add_left, hz, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
    have hxτ : ∀ τ ∈ Ioo 0 (s - ‖z‖), z + τ • e ∈ V := fun τ hτ => by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right]
        calc ‖z + τ • e‖ ≤ ‖z‖ + ‖τ • e‖ := norm_add_le _ _
          _ = ‖z‖ + τ := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos hτ.1]
          _ < s := by linarith [hτ.2]
      · show 0 < ⟪z + τ • e, e⟫
        rw [hze]; exact hτ.1
    have hcont : Continuous fun τ : ℝ => z + τ • e := by fun_prop
    have hL : Tendsto (fun τ : ℝ => |G₀ (z + τ • e) + F₀ (z + τ • e) (z + τ • e) / 2|)
        (𝓝[>] 0) (𝓝 |G₀ z + F₀ z z / 2|) := by
      have : Continuous fun τ : ℝ => |G₀ (z + τ • e) + F₀ (z + τ • e) (z + τ • e) / 2| := by
        fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have hR : Tendsto (fun τ : ℝ => |M| * τ + C * ‖z + τ • e‖ ^ (2 + β)) (𝓝[>] 0)
        (𝓝 (C * ‖z‖ ^ (2 + β))) := by
      have h1 : ContinuousAt (fun τ : ℝ => |M| * τ + C * ‖z + τ • e‖ ^ (2 + β)) 0 :=
        (continuousAt_const.mul continuousAt_id).add (continuousAt_const.mul
          ((Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))).comp
            hcont.norm.continuousAt))
      simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hL hR (hev.mono fun τ hτ => ?_)
    have hx := hxτ τ hτ
    have h1 := htay _ hx
    have h2 := hbd _ hx
    rw [hze] at h2
    have h4 : M * τ ≤ |M| * τ := mul_le_mul_of_nonneg_right (le_abs_self M) hτ.1.le
    have h5 := abs_sub (u (z + τ • e))
      (u (z + τ • e) - G₀ (z + τ • e) - F₀ (z + τ • e) (z + τ • e) / 2)
    have e1 : u (z + τ • e) -
        (u (z + τ • e) - G₀ (z + τ • e) - F₀ (z + τ • e) (z + τ • e) / 2) =
        G₀ (z + τ • e) + F₀ (z + τ • e) (z + τ • e) / 2 := by ring
    rw [e1] at h5
    linarith
  -- scaling: the expansion vanishes on the face
  have hface : ∀ z, ⟪z, e⟫ = 0 → G₀ z = 0 ∧ F₀ z z = 0 := by
    intro z hz
    have hl0 : 0 < s / (‖z‖ + 1) := div_pos hs (by positivity)
    have key := eq_zero_of_scaling (a := G₀ z) (b := F₀ z z / 2) (c := C * ‖z‖ ^ (2 + β))
      hβ0 hl0 fun l hl hll => by
        have hlz : ⟪l • z, e⟫ = 0 := by rw [real_inner_smul_left, hz, mul_zero]
        have hln : ‖l • z‖ < s := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
          rw [lt_div_iff₀ (by positivity)] at hll
          nlinarith [norm_nonneg z]
        have h1 := hface1 _ hlz hln
        have e1 : G₀ (l • z) + F₀ (l • z) (l • z) / 2 = l * G₀ z + l ^ 2 * (F₀ z z / 2) := by
          simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
        have e2 : ‖l • z‖ ^ (2 + β) = l ^ 2 * l ^ β * ‖z‖ ^ (2 + β) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl, Real.mul_rpow hl.le (norm_nonneg _),
            Real.rpow_add hl, Real.rpow_two]
        rw [e1, e2] at h1
        calc _ ≤ _ := h1
          _ = _ := by ring
    exact ⟨key.1, by linarith [key.2]⟩
  exact ⟨G₀, F₀, hG₀n, hF₀n, hsymm, hF₀, hface, htay⟩

/-! ### Second derivatives, the Riesz map and ellipticity -/

/-- The Riesz map `E* → E` as a continuous linear map (`hessian φ x = dualJ ∘ D²φ(x)`). -/
noncomputable def dualJ : StrongDual ℝ E →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap

theorem inner_dualJ_comp (F : E →L[ℝ] E →L[ℝ] ℝ) (v z : E) :
    ⟪(dualJ.comp F) v, z⟫ = F v z :=
  InnerProductSpace.toDual_symm_apply

theorem norm_dualJ_comp (F : E →L[ℝ] E →L[ℝ] ℝ) : ‖dualJ.comp F‖ = ‖F‖ := by
  unfold dualJ; exact LinearIsometry.norm_toContinuousLinearMap_comp _

theorem dualJ_comp_fderiv2 (φ : E → ℝ) (x : E) :
    dualJ.comp (fderiv ℝ (fderiv ℝ φ) x) = hessian φ x :=
  (MongeAmpere.hessian_eq_comp_bdry φ x).symm

theorem fderiv2_congr {f g : E → ℝ} {V : Set E} (hV : IsOpen V) (h : EqOn f g V) {x : E}
    (hx : x ∈ V) : fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := by
  have : fderiv ℝ f =ᶠ[𝓝 x] fderiv ℝ g := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact Filter.EventuallyEq.fderiv_eq (eventuallyEq_of_mem (hV.mem_nhds hy) h)
  exact this.fderiv_eq

theorem dualJ_comp_fderiv2_sub_quadP {w : E → ℝ} {A : E →L[ℝ] E} (hA : IsSymmOp A) {x : E}
    (hw : ContDiffAt ℝ 2 w x) :
    dualJ.comp (fderiv ℝ (fderiv ℝ (fun y => w y - quadP A y)) x) = hessian w x - A := by
  have hP : ContDiff ℝ 2 (quadP A) := contDiff_quadP A
  have h1 : fderiv ℝ (fun y => w y - quadP A y) =ᶠ[𝓝 x]
      fderiv ℝ w - fderiv ℝ (quadP A) := by
    filter_upwards [hw.eventually (by simp)] with y hy
    rw [Pi.sub_apply]
    exact fderiv_sub (hy.differentiableAt (by norm_num)) (hP.differentiable (by norm_num) y)
  have h2 := (((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.sub (((hP.fderiv_right (m := 1) (by norm_num)).differentiable
      (by norm_num) x).hasFDerivAt)).fderiv
  rw [h1.fderiv_eq, h2, ContinuousLinearMap.comp_sub, dualJ_comp_fderiv2, dualJ_comp_fderiv2, hessian_quadP hA]

theorem hasC2AlphaBound_quadP {A : E →L[ℝ] E} (hA : IsSymmOp A) {V : Set E} (hV : IsOpen V)
    (hV1 : V ⊆ ball 0 1) {β : ℝ} : MongeAmpere.HasC2AlphaBound V (quadP A) β ‖A‖ := by
  refine ⟨hV, (contDiff_quadP A).contDiffOn, fun x hx y hy => ⟨?_, ?_, ?_, ?_⟩⟩
  · have hx1 : ‖x‖ < 1 := by have := hV1 hx; rwa [mem_ball, dist_zero_right] at this
    refine (abs_quadP_le A x).trans ?_
    have : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
    nlinarith [norm_nonneg A]
  · have hx1 : ‖x‖ < 1 := by have := hV1 hx; rwa [mem_ball, dist_zero_right] at this
    have h1 : ‖fderiv ℝ (quadP A) x‖ = ‖gradient (quadP A) x‖ := by
      simp only [gradient, LinearIsometryEquiv.norm_map]
    rw [h1, gradient_quadP hA]
    exact (A.le_opNorm x).trans (by nlinarith [norm_nonneg A, norm_nonneg x])
  · rw [← MongeAmpere.norm_hessian_eq, hessian_quadP hA]
  · rw [← MongeAmpere.norm_hessian_sub, hessian_quadP hA, hessian_quadP hA, sub_self,
      norm_zero]
    positivity

theorem isEllipticOp_mono {θ θ' : ℝ} {H : E →L[ℝ] E} (h : MongeAmpere.IsEllipticOp θ H)
    (h0 : 0 < θ') (hle : θ' ≤ θ) : MongeAmpere.IsEllipticOp θ' H :=
  ⟨h.1, fun v => ⟨(mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (h.2 v).1,
    (h.2 v).2.trans (mul_le_mul_of_nonneg_right (inv_anti₀ h0 hle) (sq_nonneg _))⟩⟩

theorem QuadClass.isEllipticOp {lam Lam : ℝ} {A : E →L[ℝ] E} (hQ : QuadClass lam Lam A)
    (hlam : 0 < lam) : MongeAmpere.IsEllipticOp (min lam (max Lam 1)⁻¹) A := by
  have hθ : 0 < min lam (max Lam 1)⁻¹ := lt_min hlam (inv_pos.2 (by positivity))
  have hθ' : max Lam 1 ≤ (min lam (max Lam 1)⁻¹)⁻¹ := by
    have := inv_anti₀ hθ (min_le_right lam (max Lam 1)⁻¹)
    rwa [inv_inv] at this
  refine ⟨hQ.symm, fun v => ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (hQ.lower v)
  · exact (hQ.upper v).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hθ')
      (sq_nonneg _))

/-- `D²w` is uniformly elliptic when `w` is convex, `det D²w = 1` and `|D²w| ≤ c₀⁻¹`. -/
theorem isEllipticOp_hessian [NeZero n] {w : E → ℝ} {V : Set E} (hV : IsOpen V) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hw2 : ContDiffOn ℝ 2 w V) (hconv : ConvexOn ℝ V w) {x : E} (hx : x ∈ V)
    (hn : ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ c₀⁻¹) (hdet : (hessian w x).det = 1) :
    MongeAmpere.IsEllipticOp (min (1 / (2 ^ n * c₀⁻¹ ^ (n - 1))) c₀⁻¹⁻¹) (hessian w x) := by
  have hca : ContDiffAt ℝ 2 w x := hw2.contDiffAt (hV.mem_nhds hx)
  refine MongeAmpere.isEllipticOp_of_det_ge_breg (hessian_inner_symm hca)
    (fun v => hessian_inner_nonneg_of_convexOn hca ⟨V, hV.mem_nhds hx, hconv⟩ v)
    (inv_pos.2 hc₀) one_pos (fun v => ?_) hdet.ge
  have hn' : ‖hessian w x‖ ≤ c₀⁻¹ := by rw [MongeAmpere.norm_hessian_eq]; exact hn
  calc ⟪hessian w x v, v⟫ ≤ ‖hessian w x v‖ * ‖v‖ := real_inner_le_norm _ _
    _ ≤ ‖hessian w x‖ * ‖v‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right ((hessian w x).le_opNorm v) (norm_nonneg _)
    _ ≤ c₀⁻¹ * ‖v‖ * ‖v‖ := by gcongr
    _ = c₀⁻¹ * ‖v‖ ^ 2 := by ring

/-! ### The linear step -/

/-- **Savin Lemma 7.6, linear step ((7.11)).** If `P = quadP A` is in Savin's class, `w` is
convex, `‖w‖_{C^{2,β}(B⁺_{c₀})} ≤ c₀⁻¹`, `det D²w = 1` and `|w - P| ≤ K ε x_n` in `B⁺_{c₀}`, then
`w - P = γ x_n + P̃ + O(ε |x|^{2+β})` in `B⁺_{r₃}`, with `P̃ = quadP B` vanishing on the face,
`det(A + B) = 1` and `|γ|, ‖B‖ ≤ C₃ ε`. -/
theorem exists_linear_step [NeZero n] {e : E} (he : ‖e‖ = 1) {lam Lam β c₀ K : ℝ}
    (hlam : 0 < lam) (hβ0 : 0 < β) (hβ1 : β < 1) (hc₀ : 0 < c₀) (hK : 0 ≤ K) :
    ∃ C₃ r₃ : ℝ, 0 < C₃ ∧ 0 < r₃ ∧ ∀ (A : E →L[ℝ] E) (w : E → ℝ) (ε : ℝ),
      QuadClass lam Lam A → 0 < ε →
      MongeAmpere.HasC2AlphaBound (ball (0 : E) c₀ ∩ {x | 0 < ⟪x, e⟫}) w β c₀⁻¹ →
      ConvexOn ℝ (ball (0 : E) c₀ ∩ {x | 0 < ⟪x, e⟫}) w →
      (∀ x ∈ ball (0 : E) c₀ ∩ {x | 0 < ⟪x, e⟫}, (hessian w x).det = 1) →
      (∀ x ∈ ball (0 : E) c₀ ∩ {x | 0 < ⟪x, e⟫}, |w x - quadP A x| ≤ K * ε * ⟪x, e⟫) →
      ∃ (γ : ℝ) (B : E →L[ℝ] E), IsSymmOp B ∧ (∀ x, ⟪x, e⟫ = 0 → quadP B x = 0) ∧
        (A + B).det = 1 ∧ |γ| ≤ C₃ * ε ∧ ‖B‖ ≤ C₃ * ε ∧
        ∀ x ∈ ball (0 : E) r₃ ∩ {x | 0 < ⟪x, e⟫},
          |w x - quadP A x - γ * ⟪x, e⟫ - quadP B x| ≤ C₃ * ε * ‖x‖ ^ (2 + β) := by
  -- ellipticity constants: `A` (`θA`), `D²w` (`θH`), the Schauder constant `θs`
  set θA := min lam (max Lam 1)⁻¹ with hθA_def
  set θH := min (1 / (2 ^ n * c₀⁻¹ ^ (n - 1))) c₀⁻¹⁻¹ with hθH_def
  set θ := min θA θH with hθ_def
  set θs := min θ (θ ^ 2 * c₀) with hθs_def
  have hθA : 0 < θA := lt_min hlam (inv_pos.2 (lt_of_lt_of_le one_pos (le_max_right _ _)))
  have hθH : 0 < θH := lt_min (div_pos one_pos (mul_pos (pow_pos two_pos n)
    (pow_pos (inv_pos.2 hc₀) _))) (inv_pos.2 (inv_pos.2 hc₀))
  have hθ : 0 < θ := lt_min hθA hθH
  have hθs : 0 < θs := lt_min hθ (mul_pos (pow_pos hθ 2) hc₀)
  have hθinv : θ⁻¹ ≤ θs⁻¹ := inv_anti₀ hθs (min_le_left _ _)
  set r := min c₀ 1 with hr_def
  have hr : 0 < r := lt_min hc₀ one_pos
  have hr1 : r ≤ 1 := min_le_right _ _
  obtain ⟨Cs, ρ, hCs, hρ, hR⟩ :=
    MongeAmpere.exists_hasC2AlphaBound_halfBall_var_ball (n := n) he hβ0 hβ1 hθs
  set C₄ := Cs * K * r / (r ^ 2 * r ^ β) with hC₄
  have hC₄0 : 0 ≤ C₄ := div_nonneg (mul_nonneg (mul_nonneg hCs hK) hr.le)
    (mul_nonneg (pow_nonneg hr.le 2) (Real.rpow_nonneg hr.le _))
  set r₃ := min (ρ * r) r with hr₃_def
  have hr₃ : 0 < r₃ := lt_min (mul_pos hρ hr) hr
  have hr₃c : r₃ ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨max C₄ 1, r₃, lt_of_lt_of_le one_pos (le_max_right _ _), hr₃, ?_⟩
  intro A w ε hQ hε hwB hconv hdet hbd
  have hC₃ : C₄ * ε ≤ max C₄ 1 * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
  set V := ball (0 : E) c₀ ∩ {x | 0 < ⟪x, e⟫} with hV
  have hVo : IsOpen V := isOpen_halfBall e c₀
  set S := ball (0 : E) r ∩ MongeAmpere.upperH e with hS
  have hSo : IsOpen S := isOpen_halfBall e r
  have hSV : S ⊆ V := fun x hx => ⟨ball_subset_ball (min_le_left _ _) hx.1, hx.2⟩
  have hS1 : S ⊆ ball 0 1 := fun x hx => ball_subset_ball (min_le_right _ _) hx.1
  set u₀ : E → ℝ := fun x => w x - quadP A x with hu₀
  set u : E → ℝ := fun x => if 0 < ⟪x, e⟫ then u₀ x else 0 with hu
  have huu₀ : ∀ x, 0 < ⟪x, e⟫ → u x = u₀ x := fun x hx => if_pos hx
  have hEq : ∀ T ⊆ {x | 0 < ⟪x, e⟫}, EqOn u₀ u T := fun T hT x hx => (huu₀ x (hT hx)).symm
  -- ellipticity of `A` and `D²w`
  have hAθ : MongeAmpere.IsEllipticOp θ A :=
    isEllipticOp_mono (hQ.isEllipticOp hlam) hθ (min_le_left _ _)
  have hHθ : ∀ x ∈ V, MongeAmpere.IsEllipticOp θ (hessian w x) := fun x hx =>
    isEllipticOp_mono (isEllipticOp_hessian hVo hc₀ hwB.2.1 hconv hx
      (hwB.2.2 x hx x hx).2.2.1 (hdet x hx)) hθ (min_le_right _ _)
  -- `D²u₀ = D²w - A`
  have hD2 : ∀ x ∈ V, ∀ v z, fderiv ℝ (fderiv ℝ u₀) x v z = ⟪(hessian w x - A) v, z⟫ :=
    fun x hx v z => by
      rw [← dualJ_comp_fderiv2_sub_quadP hQ.symm (hwB.2.1.contDiffAt (hVo.mem_nhds hx)),
        inner_dualJ_comp]
  -- the coefficients `a = ∫₀¹ (A + t(D²w - A))⁻¹ dt`
  set a : E → Matrix (Fin n) (Fin n) ℝ := fun x => MongeAmpere.regCoeff A (hessian w x)
    with ha_def
  have hsym : ∀ x ∈ S, (a x).IsSymm := fun x hx =>
    MongeAmpere.regCoeff_isSymm hAθ (hHθ x (hSV hx)) hθ
  have hell : ∀ x ∈ S, ∀ ξ : E, θs * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j :=
    fun x hx ξ => (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      (MongeAmpere.regCoeff_elliptic hAθ (hHθ x (hSV hx)) hθ ξ).1
  have ha : ∀ i j, MongeAmpere.CAlphaBound S (fun x => a x i j) β θs⁻¹ :=
    fun i j x hx y hy => by
      refine ⟨(MongeAmpere.abs_regCoeff_le hAθ (hHθ x (hSV hx)) hθ i j).trans hθinv, ?_⟩
      calc |a x i j - a y i j|
          ≤ θ⁻¹ * θ⁻¹ * (‖A - A‖ + ‖hessian w x - hessian w y‖) :=
            MongeAmpere.abs_regCoeff_sub_le hAθ (hHθ x (hSV hx)) hAθ (hHθ y (hSV hy)) hθ i j
        _ ≤ θ⁻¹ * θ⁻¹ * (c₀⁻¹ * dist x y ^ β) := by
            rw [sub_self, norm_zero, zero_add, MongeAmpere.norm_hessian_sub]
            exact mul_le_mul_of_nonneg_left (hwB.2.2 x (hSV hx) y (hSV hy)).2.2.2
              (by positivity)
        _ = (θ ^ 2 * c₀)⁻¹ * dist x y ^ β := by ring
        _ ≤ θs⁻¹ * dist x y ^ β := mul_le_mul_of_nonneg_right
            (inv_anti₀ hθs (min_le_right _ _)) (Real.rpow_nonneg dist_nonneg _)
  have hb : ∀ i, MongeAmpere.CAlphaBound S (fun x => (fun _ => (0 : E)) x i) β θs⁻¹ :=
    fun i x _ y _ => by
      simp only [PiLp.zero_apply, abs_zero, sub_self]
      exact ⟨inv_nonneg.2 hθs.le, mul_nonneg (inv_nonneg.2 hθs.le)
        (Real.rpow_nonneg dist_nonneg _)⟩
  -- `u` is continuous up to the face and vanishes there
  have hcont : ContinuousOn u (ball (0 : E) r ∩ {x | 0 ≤ inner ℝ x e}) := by
    intro x hx
    rcases (show (0 : ℝ) ≤ ⟪x, e⟫ from hx.2).lt_or_eq with hpos | hzero
    · have hxV : x ∈ V := hSV ⟨hx.1, hpos⟩
      have hca : ContinuousAt u₀ x :=
        (hwB.2.1.continuousOn.sub (continuous_quadP A).continuousOn).continuousAt
          (hVo.mem_nhds hxV)
      have hev : u₀ =ᶠ[𝓝 x] u := eventuallyEq_of_mem (hVo.mem_nhds hxV) (hEq V fun y hy => hy.2)
      exact (hca.congr hev).continuousWithinAt
    · have hux : u x = 0 := if_neg (by rw [← hzero]; exact lt_irrefl 0)
      rw [ContinuousWithinAt, hux]
      have hbound : ∀ y ∈ ball (0 : E) r ∩ {x | 0 ≤ inner ℝ x e}, ‖u y‖ ≤ K * ε * ⟪y, e⟫ :=
        fun y hy => by
          rw [Real.norm_eq_abs]
          by_cases hp : 0 < ⟪y, e⟫
          · rw [huu₀ y hp]; exact hbd y (hSV ⟨hy.1, hp⟩)
          · rw [show u y = 0 from if_neg hp, abs_zero]
            exact mul_nonneg (mul_nonneg hK hε.le) hy.2
      refine squeeze_zero_norm' (eventually_nhdsWithin_of_forall hbound) ?_
      have h1 : Tendsto (fun y : E => K * ε * ⟪y, e⟫) (𝓝 x) (𝓝 (K * ε * ⟪x, e⟫)) :=
        (continuous_const.mul (continuous_id.inner continuous_const)).tendsto x
      rw [← hzero, mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
  have hface : ∀ x ∈ ball (0 : E) r, inner ℝ x e = (0 : ℝ) → u x = 0 := fun x _ hx =>
    if_neg (by rw [hx]; exact lt_irrefl 0)
  -- the linearized equation `∑ a_ij ∂_ij u = 0`
  have hlin : ∀ x ∈ S, MongeAmpere.linOp a (fun _ => 0) u x = (fun _ => (0 : ℝ)) x := by
    intro x hx
    have hxV := hSV hx
    have hD : fderiv ℝ (fderiv ℝ u) x = fderiv ℝ (fderiv ℝ u₀) x :=
      fderiv2_congr hSo (hEq S fun y hy => hy.2).symm hx
    rw [MongeAmpere.linOp]
    simp only [hD, hD2 x hxV, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    exact (MongeAmpere.regCoeff_sum_mul_eq hAθ (hHθ x hxV) hθ).trans
      (by rw [hdet x hxV, hQ.det_eq, sub_self])
  have hf : MongeAmpere.CAlphaBound S (fun _ => (0 : ℝ)) β 0 := fun x _ y _ => by simp
  have hM : ∀ x ∈ S, |u x| ≤ K * ε * r := fun x hx => by
    rw [huu₀ x hx.2]
    refine (hbd x (hSV hx)).trans ?_
    have h1 : ⟪x, e⟫ ≤ r := (real_inner_le_norm x e).trans
      (by rw [he, mul_one]; exact (mem_ball_zero_iff.1 hx.1).le)
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hK hε.le)
  have hq : ∃ C', MongeAmpere.HasC2AlphaBound S u β C' :=
    ⟨c₀⁻¹ + ‖A‖, MongeAmpere.hasC2AlphaBound_congr (MongeAmpere.hasC2AlphaBound_sub
      (MongeAmpere.hasC2AlphaBound_mono_set hwB hSo hSV) (hasC2AlphaBound_quadP hQ.symm hSo hS1))
      (hEq S fun y hy => hy.2)⟩
  -- Schauder: `‖u‖_{C^{2,β}(B⁺_{ρr})} ≤ C ε`
  have hR' := hR 0 (inner_zero_left _) r hr hr1 a (fun _ => 0) u (fun _ => 0) (K * ε * r) 0
    hsym hell ha hb hq hcont hface hlin hf hM
  have hu₀' : MongeAmpere.HasC2AlphaBound (ball (0 : E) r₃ ∩ {x | 0 < ⟪x, e⟫}) u₀ β
      (C₄ * ε) := by
    have h1 := MongeAmpere.hasC2AlphaBound_mono_set hR' (isOpen_halfBall e r₃)
      (fun x hx => ⟨ball_subset_ball (min_le_left _ _) hx.1, hx.2⟩)
    have h2 := MongeAmpere.hasC2AlphaBound_congr h1
      (hEq (ball (0 : E) r₃ ∩ {x | 0 < ⟪x, e⟫}) fun y hy => hy.2).symm
    exact MongeAmpere.hasC2AlphaBound_mono_const h2 (le_of_eq (by rw [hC₄]; ring))
  have hbd₃ : ∀ x ∈ ball (0 : E) r₃ ∩ {x | 0 < ⟪x, e⟫}, |u₀ x| ≤ K * ε * ⟪x, e⟫ :=
    fun x hx => hbd x ⟨ball_subset_ball hr₃c hx.1, hx.2⟩
  -- Taylor at the face point `0`
  obtain ⟨G₀, F₀, hG, hF, hsymm, hFt, hfc, htay⟩ :=
    exists_face_taylor he hr₃ hβ0 (mul_nonneg hC₄0 hε.le) hu₀' hbd₃
  refine ⟨G₀ e, dualJ.comp F₀, fun v z => ?_, fun x hx => ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [inner_dualJ_comp, real_inner_comm, inner_dualJ_comp]; exact hsymm v z
  · rw [quadP_def, inner_dualJ_comp, (hfc x hx).2, zero_div]
  · -- `det(A + B) = lim det D²w(t_k e) = 1`
    have hyV : ∀ k : ℕ, (r₃ / ((k + 2 : ℕ) : ℝ)) • e ∈ V := fun k => by
      obtain ⟨h1, h2, h3, h4⟩ := faceSeq_facts he hr₃ k
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right, h3]; exact h2.trans_le hr₃c
      · show 0 < ⟪_, e⟫
        rw [h4]; exact h1
    have hk : ∀ k : ℕ,
        (A + dualJ.comp (fderiv ℝ (fderiv ℝ u₀) ((r₃ / ((k + 2 : ℕ) : ℝ)) • e))).det = 1 :=
      fun k => by
        have h1 := dualJ_comp_fderiv2_sub_quadP hQ.symm
          (hwB.2.1.contDiffAt (hVo.mem_nhds (hyV k)))
        calc (A + dualJ.comp (fderiv ℝ (fderiv ℝ u₀) ((r₃ / ((k + 2 : ℕ) : ℝ)) • e))).det
            = (A + (hessian w ((r₃ / ((k + 2 : ℕ) : ℝ)) • e) - A)).det := by rw [← h1]
          _ = 1 := by rw [add_sub_cancel]; exact hdet _ (hyV k)
    have h1 : Tendsto
        (fun k : ℕ => dualJ.comp (fderiv ℝ (fderiv ℝ u₀) ((r₃ / ((k + 2 : ℕ) : ℝ)) • e)))
        atTop (𝓝 (dualJ.comp F₀)) :=
      ((continuous_const (y := (dualJ : StrongDual ℝ E →L[ℝ] E))).clm_comp
        continuous_id).tendsto F₀ |>.comp hFt
    have hdc : Continuous fun M : E →L[ℝ] E => M.det :=
      MongeAmpere.differentiable_det.continuous
    have h2 := (hdc.tendsto _).comp ((tendsto_const_nhds (x := A)).add h1)
    have h3 : ((fun M : E →L[ℝ] E => M.det) ∘ fun k : ℕ =>
        A + dualJ.comp (fderiv ℝ (fderiv ℝ u₀) ((r₃ / ((k + 2 : ℕ) : ℝ)) • e))) =
        fun _ => 1 := funext hk
    rw [h3] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  · calc |G₀ e| ≤ ‖G₀‖ * ‖e‖ := by rw [← Real.norm_eq_abs]; exact G₀.le_opNorm e
      _ ≤ C₄ * ε := by rw [he, mul_one]; exact hG
      _ ≤ _ := hC₃
  · rw [norm_dualJ_comp]; exact hF.trans hC₃
  · have hqB : quadP (dualJ.comp F₀) x = F₀ x x / 2 := by rw [quadP_def, inner_dualJ_comp]
    have hGx : G₀ x = G₀ e * ⟪x, e⟫ := by
      have hz : ⟪x - ⟪x, e⟫ • e, e⟫ = 0 := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]; ring
      have := (hfc _ hz).1
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
      rw [this]; ring
    calc |w x - quadP A x - G₀ e * ⟪x, e⟫ - quadP (dualJ.comp F₀) x|
        = |u₀ x - G₀ x - F₀ x x / 2| := by rw [hqB, hGx]
      _ ≤ C₄ * ε * ‖x‖ ^ (2 + β) := htay x hx
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₃ (Real.rpow_nonneg (norm_nonneg _) _)

end MongeAmpere.BoundaryPointwise

end
