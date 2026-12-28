/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Viscosity.Alexandrov.RelativeSubdifferential
public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
import MongeAmpere.Viscosity.Alexandrov.SmoothDirichletBall
import MongeAmpere.Viscosity.VariableDensity
import MongeAmpere.Viscosity.ClassicalComparison
import MongeAmpere.Viscosity.Alexandrov.MeasureSemicontinuity
import MongeAmpere.AlexandrovMeasure.SubgradientImage
import MongeAmpere.AlexandrovMeasure.SmoothDensity
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Order.LiminfLimsup

/-!
# Lemma 3(b), (c) on balls

Step 1 of Lemma 3(b) (`w2p:lem3:b1`) and Step 1 of Lemma 3(c) (`w2p:lem3:c1`): for `u` convex on `U`
with `det D²u ≤ Lam` (resp. `≥ lam`) in the viscosity sense and an open ball `B` with `cl B ⊆ U`,
`|∂u(B)| ≤ Lam |B|` (resp. `≥ lam |B|`).

The proof is the source's: smooth boundary data `g_k` close to `u` on `∂B` (the Weierstrass
theorem, `ext:weierstrass`, here the Stone–Weierstrass theorem for the algebra of smooth
functions), solutions `w_k` of `det D²w_k = Lam` on `B` with `w_k = g_k` on `∂B` ((F7) on balls,
`w2p:lem:3#apply-cns-balls`, consumed through the hypothesis `hF7`, the public statement of
`MongeAmpere.existsUnique_smooth_dirichlet` verbatim), the comparison Lemma 4A for `w_k ≤ u` and for
the Cauchy estimate (with Lemma A(c)), Lemma E for the limit `w_∞`, the density formula
`srp:bounded-density` for `|∂w_k(B)|` and Lemma R.

## Main results

* `exists_contDiff_near_of_continuousOn`: smooth uniform approximation on a compact set.
* `volume_subgradientImage_ball_le`: `w2p:lem3:b1`.
* `le_volume_subgradientImage_ball`: `w2p:lem3:c1`.
-/

public section

namespace MongeAmpere

open Set Filter Topology Metric MeasureTheory
open scoped InnerProductSpace ENNReal ContDiff

variable {n : ℕ}

/-! ### Smooth approximation (`ext:weierstrass`) -/

/-- The subalgebra of smooth functions in `C(ℝⁿ, ℝ)`. -/
private noncomputable def smoothSubalgebra (n : ℕ) :
    Subalgebra ℝ C(EuclideanSpace ℝ (Fin n), ℝ) where
  carrier := {f | ContDiff ℝ ∞ (f : EuclideanSpace ℝ (Fin n) → ℝ)}
  mul_mem' {a b} ha hb := by
    change ContDiff ℝ ∞ (fun x => a x * b x)
    exact ha.mul hb
  add_mem' {a b} ha hb := by
    change ContDiff ℝ ∞ (fun x => a x + b x)
    exact ha.add hb
  algebraMap_mem' r := by
    change ContDiff ℝ ∞ (fun _ => r)
    exact contDiff_const

private theorem smoothSubalgebra_separatesPoints : (smoothSubalgebra n).SeparatesPoints := by
  intro x y hxy
  let g : C(EuclideanSpace ℝ (Fin n), ℝ) := ⟨fun z => ⟪x - y, z⟫_ℝ, by fun_prop⟩
  refine ⟨_, ⟨g, ?_, rfl⟩, ?_⟩
  · change ContDiff ℝ ∞ (fun z => ⟪x - y, z⟫_ℝ)
    exact contDiff_const.inner ℝ contDiff_id
  · intro h
    have h1 : ⟪x - y, x - y⟫_ℝ = 0 := by
      have := congrArg id h
      simp only [g, ContinuousMap.coe_mk, id] at this
      rw [inner_sub_right, this, sub_self]
    exact hxy (sub_eq_zero.1 (inner_self_eq_zero.1 h1))

/-- **Weierstrass approximation** (`ext:weierstrass`), smooth form: a function continuous on a
compact set `S ⊆ ℝⁿ` is uniformly approximated on `S` by smooth functions on `ℝⁿ`. -/
theorem exists_contDiff_near_of_continuousOn {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsCompact S) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContinuousOn f S) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ S, |g x - f x| < ε := by
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hS.isClosed
    (⟨S.domRestrict f, hf.domRestrict⟩ : C(S, ℝ))
  obtain ⟨g, hg, hgF⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
    smoothSubalgebra_separatesPoints F hS hε
  refine ⟨g, hg, fun x hx => ?_⟩
  have h1 : F x = f x := congrArg (fun φ : C(S, ℝ) => φ ⟨x, hx⟩) hF
  have := hgF x hx
  rwa [h1, Real.norm_eq_abs] at this

/-! ### Comparison of two smooth solutions on a ball -/

private theorem gradient_sub_const' (w : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ) :
    gradient (fun y => w y - C) = gradient w := by
  funext x
  simp only [gradient, fderiv_sub_const]

private theorem gradient_add_const' (w : EuclideanSpace ℝ (Fin n) → ℝ) (C : ℝ) :
    gradient (fun y => w y + C) = gradient w := by
  funext x
  simp only [gradient, fderiv_add_const]

/-- Lemma 4A (a), (b) together with Lemma A(c): two smooth convex solutions of `det D²w = Λ`
on a ball whose boundary values differ by at most `C` differ by at most `C` in the ball. -/
private theorem abs_sub_le_of_dirichlet [NeZero n] {x₀ : EuclideanSpace ℝ (Fin n)} {r Λ C : ℝ}
    (hr : 0 < r) (hΛ : 0 < Λ) {w w' : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ ∞ w (closedBall x₀ r)) (hwc : ConvexOn ℝ (closedBall x₀ r) w)
    (hwd : ∀ x ∈ ball x₀ r, (fderiv ℝ (gradient w) x).det = Λ)
    (hw' : ContDiffOn ℝ ∞ w' (closedBall x₀ r)) (hwc' : ConvexOn ℝ (closedBall x₀ r) w')
    (hwd' : ∀ x ∈ ball x₀ r, (fderiv ℝ (gradient w') x).det = Λ)
    (hbd : ∀ x ∈ sphere x₀ r, |w x - w' x| ≤ C) :
    ∀ x ∈ closedBall x₀ r, |w x - w' x| ≤ C := by
  intro x hx
  by_cases hxs : x ∈ sphere x₀ r
  · exact hbd x hxs
  have hxb : x ∈ ball x₀ r := by
    rw [mem_closedBall] at hx
    rw [mem_sphere] at hxs
    exact mem_ball.2 (lt_of_le_of_ne hx hxs)
  have hcl : closure (ball x₀ r) = closedBall x₀ r := closure_ball x₀ hr.ne'
  have hfr : frontier (ball x₀ r) = sphere x₀ r := frontier_ball x₀ hr.ne'
  have hb2 : ContDiffOn ℝ 2 w (ball x₀ r) :=
    (hw.mono ball_subset_closedBall).of_le (by simp)
  have hb2' : ContDiffOn ℝ 2 w' (ball x₀ r) :=
    (hw'.mono ball_subset_closedBall).of_le (by simp)
  have hcb : ConvexOn ℝ (ball x₀ r) w := hwc.subset ball_subset_closedBall (convex_ball _ _)
  have hcb' : ConvexOn ℝ (ball x₀ r) w' := hwc'.subset ball_subset_closedBall (convex_ball _ _)
  have hLE : DetHessianLE (ball x₀ r) w Λ :=
    (detHessianLEFun_const_iff).1 (detHessianLEFun_of_contDiffOn isOpen_ball hb2
      (fun y hy => (hwd y hy).le))
  have hGE : DetHessianGE (ball x₀ r) w Λ :=
    (detHessianGEFun_const_iff).1 (detHessianGEFun_of_contDiffOn isOpen_ball hb2 hcb
      (fun y hy => (hwd y hy).ge))
  have hcont : ContinuousOn w (closure (ball x₀ r)) := hcl ▸ hw.continuousOn
  have hcont' : ContinuousOn w' (closure (ball x₀ r)) := hcl ▸ hw'.continuousOn
  have h1 := le_of_detHessianLE_of_le_det (q := fun y => w' y - C) isOpen_ball isBounded_ball
    hcont (hcont'.sub continuousOn_const) (hb2'.sub contDiffOn_const)
    ⟨convex_ball _ _, fun x hx y hy a b ha hb hab => by
      have := hcb'.2 hx hy ha hb hab
      simp only [smul_eq_mul] at this ⊢
      rw [show a * (w' x - C) + b * (w' y - C) = a * w' x + b * w' y - C by
        linear_combination (-C) * hab]
      linarith⟩ hΛ hLE
    (fun y hy => by rw [gradient_sub_const', hwd' y hy])
    (fun y hy => by rw [hfr] at hy; have := abs_le.1 (hbd y hy); linarith) x hxb
  have h2 := le_of_detHessianGE_of_det_le (q := fun y => w' y + C) isOpen_ball isBounded_ball
    hcont (hcont'.add continuousOn_const) (hb2'.add contDiffOn_const) hΛ hGE
    (fun y hy => by rw [gradient_add_const', hwd' y hy])
    (fun y hy => by rw [hfr] at hy; have := abs_le.1 (hbd y hy); linarith) x hxb
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The limit of the smooth solutions -/

/-- The common construction of Step 1 of Lemma 3(b) and (c): solutions `w_k` on a ball of
`det D²w_k = Λ` with smooth boundary data `g_k` forming a uniform Cauchy sequence on the sphere
converge uniformly on the closed ball to a continuous convex `w_∞`. -/
theorem exists_tendstoUniformlyOn_dirichlet [NeZero n]
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    (x₀ : EuclideanSpace ℝ (Fin n)) {r Λ : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    {g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ k, ContDiff ℝ ∞ (g k)) {c : ℕ → ℝ}
    (hgc : ∀ j k, ∀ x ∈ sphere x₀ r, |g k x - g j x| ≤ c j + c k) (hca : Antitone c)
    (hc : Tendsto c atTop (𝓝 0)) :
    ∃ (w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (wl : EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ k, ContDiffOn ℝ ∞ (w k) (closedBall x₀ r)) ∧
      (∀ k, ConvexOn ℝ (closedBall x₀ r) (w k)) ∧
      (∀ k, ∀ x ∈ ball x₀ r, (fderiv ℝ (gradient (w k)) x).det = Λ) ∧
      (∀ k, ∀ x ∈ sphere x₀ r, w k x = g k x) ∧
      (∀ k, ∀ x ∈ closedBall x₀ r, |w k x - wl x| ≤ c k) ∧
      TendstoUniformlyOn w wl atTop (closedBall x₀ r) ∧
      ContinuousOn wl (closedBall x₀ r) ∧ ConvexOn ℝ (closedBall x₀ r) wl := by
  choose w hw hwc hwd hwg using fun k => exists_smooth_dirichlet_ball hF7 x₀ hr hΛ (hg k)
  have hcauchy : ∀ j k, ∀ x ∈ closedBall x₀ r, |w k x - w j x| ≤ c j + c k := fun j k =>
    abs_sub_le_of_dirichlet hr hΛ (hw k) (hwc k) (hwd k) (hw j) (hwc j) (hwd j)
      fun x hx => by rw [hwg k x hx, hwg j x hx]; exact hgc j k x hx
  have hconv : ∀ x ∈ closedBall x₀ r, ∃ a, Tendsto (fun k => w k x) atTop (𝓝 a) := by
    intro x hx
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (fun N => 2 * c N) ?_ ?_)
    · intro k j N hk hj
      rw [Real.dist_eq]
      have := hcauchy j k x hx
      linarith [hca hk, hca hj]
    · simpa using hc.const_mul 2
  set wl : EuclideanSpace ℝ (Fin n) → ℝ := fun x => limUnder atTop (fun k => w k x) with hwl
  have hT : ∀ x ∈ closedBall x₀ r, Tendsto (fun k => w k x) atTop (𝓝 (wl x)) :=
    fun x hx => tendsto_nhds_limUnder (hconv x hx)
  have hbound : ∀ k, ∀ x ∈ closedBall x₀ r, |w k x - wl x| ≤ c k := by
    intro k x hx
    refine le_of_tendsto_of_tendsto' (((hT x hx).const_sub (w k x)).abs)
      (by simpa using (hc.const_add (c k))) fun j => ?_
    have := hcauchy j k x hx
    linarith
  have hU : TendstoUniformlyOn w wl atTop (closedBall x₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hc.eventually (gt_mem_nhds hε)] with k hk x hx
    rw [Real.dist_eq, abs_sub_comm]
    exact (hbound k x hx).trans_lt hk
  refine ⟨w, wl, hw, hwc, hwd, hwg, hbound, hU,
    hU.continuousOn (Eventually.of_forall fun k => (hw k).continuousOn).frequently,
    convex_closedBall _ _,
    fun x hx y hy a b ha hb hab => ?_⟩
  have hxy : a • x + b • y ∈ closedBall x₀ r := convex_closedBall x₀ r hx hy ha hb hab
  exact le_of_tendsto_of_tendsto' (hT _ hxy) (((hT x hx).const_smul a).add ((hT y hy).const_smul b))
    fun k => (hwc k).2 hx hy ha hb hab

/-! ### Boundary data -/

private theorem exists_boundary_data {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContinuousOn u (sphere x₀ r)) (σ : ℝ) :
    ∃ g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ, (∀ k, ContDiff ℝ ∞ (g k)) ∧
      ∀ k, ∀ x ∈ sphere x₀ r,
        |g k x - (u x + σ * (3 / 2) * (1 / ((k : ℝ) + 1)))| < 1 / 2 * (1 / ((k : ℝ) + 1)) := by
  have := fun k : ℕ => exists_contDiff_near_of_continuousOn (isCompact_sphere x₀ r)
    (hu.add (continuousOn_const (c := σ * (3 / 2) * (1 / ((k : ℝ) + 1)))))
    (ε := 1 / 2 * (1 / ((k : ℝ) + 1))) (by positivity)
  choose g hg hgu using this
  exact ⟨g, hg, hgu⟩

private theorem antitone_inv_succ : Antitone fun k : ℕ => 2 * (1 / ((k : ℝ) + 1)) := by
  intro a b hab
  have : (a : ℝ) ≤ b := by exact_mod_cast hab
  change 2 * (1 / ((b : ℝ) + 1)) ≤ 2 * (1 / ((a : ℝ) + 1))
  gcongr

private theorem tendsto_inv_succ : Tendsto (fun k : ℕ => 2 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)

private theorem volume_subgradientImage_dirichlet [NeZero n] {x₀ : EuclideanSpace ℝ (Fin n)}
    {r Λ : ℝ} (hr : 0 < r) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : ContDiffOn ℝ ∞ w (closedBall x₀ r)) (hwc : ConvexOn ℝ (closedBall x₀ r) w)
    (hwd : ∀ x ∈ ball x₀ r, (fderiv ℝ (gradient w) x).det = Λ) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : MeasurableSet K) (hKB : K ⊆ ball x₀ r) :
    volume (subgradientImage (ball x₀ r) w K) = ENNReal.ofReal Λ * volume K := by
  have hdens := MongeAmpere.Proofs.isAlexandrovMeasure_withDensity_det_fderiv_gradient
    isOpen_ball ⟨x₀, mem_ball_self hr⟩ (hwc.subset ball_subset_closedBall (convex_ball _ _))
    ((hw.mono ball_subset_closedBall).of_le (by simp)) K hK
  rw [← hdens, withDensity_apply _ hK, Measure.restrict_restrict hK, inter_eq_left.2 hKB,
    ← setLIntegral_const]
  refine setLIntegral_congr_fun hK fun x hx => ?_
  change ENNReal.ofReal (fderiv ℝ (gradient w) x).det = _
  rw [hwd x (hKB hx)]

/-! ### Step 1 of Lemma 3(b) and of Lemma 3(c) -/

/-- **Lemma 3(b), Step 1** (`w2p:lem3:b1`): let `u` be convex on the open set `U` with
`det D²u ≤ Lam` in `U` in the viscosity sense, `Lam > 0`, and let `B` be an open ball with
`cl B ⊆ U`. Then `|∂u(B)| ≤ Lam |B|`. -/
theorem volume_subgradientImage_ball_le [NeZero n]
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {Lam : ℝ}
    (hUo : IsOpen U) (hu : ConvexOn ℝ U u) (hLam : 0 < Lam) (hLE : DetHessianLE U u Lam)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hB : closedBall x₀ r ⊆ U) :
    volume (subgradientImage U u (ball x₀ r)) ≤ ENNReal.ofReal Lam * volume (ball x₀ r) := by
  have hBU : ball x₀ r ⊆ U := ball_subset_closedBall.trans hB
  have hucb : ContinuousOn u (closedBall x₀ r) := (hu.continuousOn hUo).mono hB
  obtain ⟨g, hg, hgu⟩ := exists_boundary_data (hucb.mono sphere_subset_closedBall) (-1)
  have he0 : ∀ k : ℕ, 0 < (1 / ((k : ℝ) + 1)) := fun k => by positivity
  have hgu' : ∀ k : ℕ, ∀ x ∈ sphere x₀ r,
      u x - 2 * (1 / ((k : ℝ) + 1)) ≤ g k x ∧ g k x ≤ u x - (1 / ((k : ℝ) + 1)) := by
    intro k x hx
    have := abs_lt.1 (hgu k x hx)
    constructor <;> linarith [this.1, this.2]
  obtain ⟨w, wl, hw, hwc, hwd, hwg, hbound, hT, hwlc, hwlconv⟩ :=
    exists_tendstoUniformlyOn_dirichlet hF7 x₀ hr hLam hg (c := fun k => 2 * (1 / ((k : ℝ) + 1)))
      (fun j k x hx => by
        have h1 := hgu' k x hx
        have h2 := hgu' j x hx
        exact abs_le.2 ⟨by linarith [he0 j, he0 k], by linarith [he0 j, he0 k]⟩)
      antitone_inv_succ tendsto_inv_succ
  have hcl : closure (ball x₀ r) = closedBall x₀ r := closure_ball x₀ hr.ne'
  have hfr : frontier (ball x₀ r) = sphere x₀ r := frontier_ball x₀ hr.ne'
  -- Lemma 4A(a): `w_k ≤ u` in `B`
  have hLEB : DetHessianLE (ball x₀ r) u Lam := fun x hx φ hφ hc hmin =>
    hLE x (hBU hx) φ hφ hc ((hmin.isLocalMin (isOpen_ball.mem_nhds hx)).isLocalMinOn U)
  have hwu : ∀ k, ∀ x ∈ ball x₀ r, w k x ≤ u x := fun k =>
    le_of_detHessianLE_of_le_det isOpen_ball isBounded_ball (hcl ▸ hucb)
      (hcl ▸ (hw k).continuousOn)
      (((hw k).mono ball_subset_closedBall).of_le (by simp))
      ((hwc k).subset ball_subset_closedBall (convex_ball _ _)) hLam hLEB
      (fun x hx => (hwd k x hx).ge)
      (fun x hx => by rw [hfr] at hx; rw [hwg k x hx]; linarith [(hgu' k x hx).2, he0 k])
  -- the limit `w_∞`
  have hwlu : ∀ x ∈ ball x₀ r, wl x ≤ u x := by
    intro x hx
    have hlim := tendsto_inv_succ.const_add (u x)
    rw [add_zero] at hlim
    refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    have := abs_le.1 (hbound k x (ball_subset_closedBall hx))
    linarith [hwu k x hx]
  have hwls : ∀ x ∈ sphere x₀ r, wl x = u x := by
    intro x hx
    have h : ∀ k : ℕ, |wl x - u x| ≤ 2 * (2 * (1 / ((k : ℝ) + 1))) := by
      intro k
      have h1 := abs_le.1 (hbound k x (sphere_subset_closedBall hx))
      have h2 := hgu' k x hx
      rw [hwg k x hx] at h1
      exact abs_le.2 ⟨by linarith [he0 k], by linarith [he0 k]⟩
    have h0 : |wl x - u x| ≤ 0 :=
      ge_of_tendsto' (by simpa using tendsto_inv_succ.const_mul (2 : ℝ)) h
    linarith [abs_nonneg (wl x - u x), abs_le.1 h0]
  -- Lemma E: `∂u(B) ⊆ ∂w_∞(B)`
  have hE : subgradientImage (ball x₀ r) u (ball x₀ r) ⊆
      subgradientImage (ball x₀ r) wl (ball x₀ r) :=
    subgradientImage_self_subset_of_le isOpen_ball isBounded_ball (hcl ▸ hwlc) (hcl ▸ hucb)
      hwlu (fun x hx => by rw [hfr] at hx; exact hwls x hx)
  rw [← subgradientImage_self_eq_of_isOpen hu isOpen_ball hBU]
  -- Lemma R(a) and the density formula
  have hR := volume_subgradientImage_le_liminf (U := ball x₀ r) (uk := w) (u := wl) isOpen_ball
    (hwlconv.subset ball_subset_closedBall (convex_ball _ _))
    (fun k => (hwc k).subset ball_subset_closedBall (convex_ball _ _))
    (fun K hK _ => hT.mono (hK.trans ball_subset_closedBall)) isOpen_ball subset_rfl
  have hdens : (fun k => volume (subgradientImage (ball x₀ r) (w k) (ball x₀ r))) =
      fun _ => ENNReal.ofReal Lam * volume (ball x₀ r) := funext fun k =>
    volume_subgradientImage_dirichlet hr (hw k) (hwc k) (hwd k) measurableSet_ball subset_rfl
  rw [hdens, liminf_const] at hR
  exact (measure_mono hE).trans hR

/-- **Lemma 3(c), Step 1** (`w2p:lem3:c1`): let `u` be convex on the open set `U` with
`det D²u ≥ lam` in `U` in the viscosity sense, `lam > 0`, and let `B` be an open ball with
`cl B ⊆ U`. Then `|∂u(B)| ≥ lam |B|`. -/
theorem le_volume_subgradientImage_ball [NeZero n]
    (hF7 : ∀ {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))},
      MongeAmpere.IsSmoothUniformlyConvexDomain U → ∀ {Λ : ℝ}, 0 < Λ →
      ∀ {g : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ ∞ g →
      ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
        ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
        (∀ x ∈ frontier U, w x = g x) ∧
        ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
          ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
          (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U))
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ}
    (hUo : IsOpen U) (hu : ConvexOn ℝ U u) (hlam : 0 < lam) (hGE : DetHessianGE U u lam)
    {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r) (hB : closedBall x₀ r ⊆ U) :
    ENNReal.ofReal lam * volume (ball x₀ r) ≤ volume (subgradientImage U u (ball x₀ r)) := by
  have hBU : ball x₀ r ⊆ U := ball_subset_closedBall.trans hB
  have hucb : ContinuousOn u (closedBall x₀ r) := (hu.continuousOn hUo).mono hB
  obtain ⟨g, hg, hgu⟩ := exists_boundary_data (hucb.mono sphere_subset_closedBall) 1
  have he0 : ∀ k : ℕ, 0 < (1 / ((k : ℝ) + 1)) := fun k => by positivity
  have hgu' : ∀ k : ℕ, ∀ x ∈ sphere x₀ r,
      u x + (1 / ((k : ℝ) + 1)) ≤ g k x ∧ g k x ≤ u x + 2 * (1 / ((k : ℝ) + 1)) := by
    intro k x hx
    have := abs_lt.1 (hgu k x hx)
    constructor <;> linarith [this.1, this.2]
  obtain ⟨w, wl, hw, hwc, hwd, hwg, hbound, hT, hwlc, hwlconv⟩ :=
    exists_tendstoUniformlyOn_dirichlet hF7 x₀ hr hlam hg (c := fun k => 2 * (1 / ((k : ℝ) + 1)))
      (fun j k x hx => by
        have h1 := hgu' k x hx
        have h2 := hgu' j x hx
        exact abs_le.2 ⟨by linarith [he0 j, he0 k], by linarith [he0 j, he0 k]⟩)
      antitone_inv_succ tendsto_inv_succ
  have hcl : closure (ball x₀ r) = closedBall x₀ r := closure_ball x₀ hr.ne'
  have hfr : frontier (ball x₀ r) = sphere x₀ r := frontier_ball x₀ hr.ne'
  -- Lemma 4A(b): `u ≤ w_k` in `B`
  have hGEB : DetHessianGE (ball x₀ r) u lam := fun x hx φ hφ hmax =>
    hGE x (hBU hx) φ hφ ((hmax.isLocalMax (isOpen_ball.mem_nhds hx)).isLocalMaxOn U)
  have hwu : ∀ k, ∀ x ∈ ball x₀ r, u x ≤ w k x := fun k =>
    le_of_detHessianGE_of_det_le isOpen_ball isBounded_ball (hcl ▸ hucb)
      (hcl ▸ (hw k).continuousOn)
      (((hw k).mono ball_subset_closedBall).of_le (by simp)) hlam hGEB
      (fun x hx => (hwd k x hx).le)
      (fun x hx => by rw [hfr] at hx; rw [hwg k x hx]; linarith [(hgu' k x hx).1, he0 k])
  have hwlu : ∀ x ∈ ball x₀ r, u x ≤ wl x := by
    intro x hx
    have hlim := tendsto_inv_succ.const_add (wl x)
    rw [add_zero] at hlim
    refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    have := abs_le.1 (hbound k x (ball_subset_closedBall hx))
    linarith [hwu k x hx]
  have hwls : ∀ x ∈ sphere x₀ r, u x = wl x := by
    intro x hx
    have h : ∀ k : ℕ, |wl x - u x| ≤ 2 * (2 * (1 / ((k : ℝ) + 1))) := by
      intro k
      have h1 := abs_le.1 (hbound k x (sphere_subset_closedBall hx))
      have h2 := hgu' k x hx
      rw [hwg k x hx] at h1
      exact abs_le.2 ⟨by linarith [he0 k], by linarith [he0 k]⟩
    have h0 : |wl x - u x| ≤ 0 :=
      ge_of_tendsto' (by simpa using tendsto_inv_succ.const_mul (2 : ℝ)) h
    linarith [abs_nonneg (wl x - u x), abs_le.1 h0]
  -- Lemma E: `∂w_∞(B) ⊆ ∂u(B)`
  have hE : subgradientImage (ball x₀ r) wl (ball x₀ r) ⊆
      subgradientImage (ball x₀ r) u (ball x₀ r) :=
    subgradientImage_self_subset_of_le isOpen_ball isBounded_ball (hcl ▸ hucb) (hcl ▸ hwlc)
      hwlu (fun x hx => by rw [hfr] at hx; exact hwls x hx)
  rw [← subgradientImage_self_eq_of_isOpen hu isOpen_ball hBU]
  -- Lemma R(b) on compact `K ⊆ B`, with the density formula
  have hK : ∀ K, IsCompact K → K ⊆ ball x₀ r →
      ENNReal.ofReal lam * volume K ≤ volume (subgradientImage (ball x₀ r) u (ball x₀ r)) := by
    intro K hKc hKB
    have hR := limsup_volume_subgradientImage_le (U := ball x₀ r) (uk := w) (u := wl) isOpen_ball
      (hwlconv.subset ball_subset_closedBall (convex_ball _ _))
      (fun k => (hwc k).subset ball_subset_closedBall (convex_ball _ _))
      (fun K hK _ => hT.mono (hK.trans ball_subset_closedBall)) hKc hKB
    have hdens : (fun k => volume (subgradientImage (ball x₀ r) (w k) K)) =
        fun _ => ENNReal.ofReal lam * volume K := funext fun k =>
      volume_subgradientImage_dirichlet hr (hw k) (hwc k) (hwd k) hKc.measurableSet hKB
    rw [hdens, limsup_const] at hR
    exact hR.trans ((measure_mono (subgradientImage_mono hKB)).trans (measure_mono hE))
  -- exhaust `B` by closed balls
  set Km : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m => closedBall x₀ (r - 1 / ((m : ℝ) + 1))
  have hKm : Monotone Km := by
    intro a b hab
    refine closedBall_subset_closedBall ?_
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    have : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := by gcongr
    linarith
  have hKmB : ∀ m, Km m ⊆ ball x₀ r := fun m =>
    closedBall_subset_ball (by have : 0 < 1 / ((m : ℝ) + 1) := by positivity
                               linarith)
  have hU : (⋃ m, Km m) = ball x₀ r := by
    refine Subset.antisymm (iUnion_subset hKmB) fun x hx => ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball.1 hx))
    exact mem_iUnion.2 ⟨m, mem_closedBall.2 (by linarith)⟩
  conv_lhs => rw [← hU, hKm.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun m => hK (Km m) (isCompact_closedBall _ _) (hKmB m)

end MongeAmpere

end
