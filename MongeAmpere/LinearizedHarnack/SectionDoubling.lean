/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.LinearizedHarnack.NormalizedDoubling
public import MongeAmpere.Section.SectionNormalization
public import MongeAmpere.Section.InclusionOfSections

/-!
# The doubling estimate for sections

[Le] (N. Q. Le, arXiv:1603.04763) Lemma 4.2 (= [CG] Thm 2), for supersolutions of the
linearized operator `L_u v = ∑ᵢⱼ (cof D²u)ᵀᵢⱼ ∂ᵢⱼv` on an arbitrary compactly contained section.
Standing setting: `Ω` open convex, `u` convex `C²` on `Ω`, `λ ≤ det D²u ≤ Λ`,
`S(x₀, t) = mongeAmpereSection Ω u x₀ t` bounded with `closure S(x₀, t) ⊆ Ω`, and
`v ∈ C²(S(x₀, t))`, `v ≥ 0`, `L_u v ≤ 0` in `S(x₀, t)`. All results are conditional on the
proved inputs `exists_abs_pow_le_volume_subdifferentialImage` (`h28`),
`exists_volume_section_bounds` (`h46`), `existsUnique_dirichlet_isMongeAmpereMeasure` (`h213`),
`contactSet_eq_singleton_or_exposedPoints_eq_empty` (`h410`),
`exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure` (`hcaf`), stated verbatim as premises (same
text as `LinearizedHarnack/AuxiliarySolution.lean` and `Section/OverlappingSections.lean`); for
`0 < α < β < 1` the constants depend only on `d, λ, Λ, α, β`.

* `exists_doubling` ([Le] Lemma 4.2): `c ∈ (0, 1]` with `v ≥ 1` on `S(x₀, αt)` ⇒ `v ≥ c` on
  `S(x₀, βt)`;
* `exists_doubling_lt` (the form used in [Le] Prop 5.1): `M₂ > 1` with `v > M₂` on `S(x₀, αt)` ⇒
  `v > 1` on `S(x₀, βt)`, and (second conjunct, contrapositive) `v(z) ≤ 1` at some `z ∈ S(x₀, βt)` ⇒
  `v(y) ≤ M₂` at some `y ∈ S(x₀, αt)`.

[Le]'s statement is the case `t = 4`, `β = 1/4`, `α ∈ (0, 1/32)` (its `S_α`, `S₁` inside the
normalized `S₄`). **Proof**: John-normalize `S(x₀, t)`
(`SectionGeometry.exists_isJohnNormalization_section`), `G = Φ⁻¹(S(x₀, t))`, `B₁ ⊆ G ⊆ B_d`,
`w = Ŵ + 1` (so `{w < r} = Φ⁻¹(S(x₀, rt))`, `w(Φ⁻¹x₀) = 0`), `λ' ≤ det D²w ≤ Λ'`
(`SectionGeometry.exists_det_hessian_normalizedFn_bounds`), the depth `c₁(1 - s)^d` of `{w < s}`,
`s = (1 + β)/2` (`SectionGeometry.exists_depth_section`, [Le]'s `dist(S₃, ∂S₄) ≥ c₁`), `|Dw| ≤ 2/δ`
on `G_{δ/2}` (`SectionGeometry.norm_fderiv_normalizedFn_mul_infDist_le`, [Le] Lemma 2.6),
`L_w (v ∘ Φ) = κ (L_u v) ∘ Φ`, `κ > 0` (`SectionGeometry.sum_adjugate_hessianMatrix_normalizedFn`),
then `exists_doubling_normalized` (`LinearizedHarnack/NormalizedDoubling.lean`).
-/

public section

open Matrix Set Metric Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace MongeAmpere.LinearizedHarnack

open MongeAmpere.Compat MongeAmpere.SectionGeometry

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- `D²(f + a) = D²f`. -/
theorem hessianMatrix_add_const (f : E → ℝ) (a : ℝ) (x : E) :
    hessianMatrix (fun z => f z + a) x = hessianMatrix f x := by
  have h : fderiv ℝ (fun z => f z + a) = fderiv ℝ f := funext fun z => fderiv_add_const a
  unfold hessianMatrix; rw [h]

/-- `D²(k v)(x) = k D²v(x)` where `v` is `C²` at `x`. -/
theorem hessianMatrix_const_mul' {v : E → ℝ} {x : E} (hv : ContDiffAt ℝ 2 v x) (k : ℝ) :
    hessianMatrix (fun y => k * v y) x = k • hessianMatrix v x := by
  have h := hessianMatrix_lineComb hv hv k 0
  simp only [zero_mul, add_zero, zero_smul] at h
  exact h

set_option linter.unusedVariables false in
/-- **Doubling estimate** ([Le] Lemma 4.2, `b = c = f = 0`), conditional on
`exists_abs_pow_le_volume_subdifferentialImage`
(`h28`), `exists_volume_section_bounds` (`h46`), `existsUnique_dirichlet_isMongeAmpereMeasure`
(`h213`), `contactSet_eq_singleton_or_exposedPoints_eq_empty` (`h410`),
`exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure` (`hcaf`), all verbatim: for `0 < α < β < 1`
there is
`c ∈ (0, 1]`, depending only on `d, λ, Λ, α, β`, such that for every compactly contained bounded
section `S(x₀, t)` and every `v ∈ C²(S(x₀, t))`, `v ≥ 0`, `L_u v ≤ 0` in `S(x₀, t)`:
`v ≥ 1` on `S(x₀, αt)` implies `v ≥ c` on `S(x₀, βt)`. -/
theorem exists_doubling
    (h28 : ∀ {d : ℕ}, 1 ≤ d →
      ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
        ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → (∀ x ∈ frontier Ω, u x = 0) →
        ∀ x ∈ Ω, ENNReal.ofReal (|u x| ^ d) ≤
          ENNReal.ofReal (C * Metric.diam Ω ^ (d - 1) * Metric.infDist x (frontier Ω)) *
            volume (subdifferentialImage Ω u Ω))
    (h46 : ∀ {d : ℕ} {lam Λ : ℝ}, 0 < lam → lam ≤ Λ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ)
          (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
          IsOpen G → Convex ℝ G → ConvexOn ℝ G V → ContDiffOn ℝ 2 V G →
          (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
          x ∈ G → 0 < t → Bornology.IsBounded (mongeAmpereSection G V x t) →
          closure (mongeAmpereSection G V x t) ⊆ G →
          c * t ^ ((d : ℝ) / 2) ≤ (volume (mongeAmpereSection G V x t)).toReal ∧
            (volume (mongeAmpereSection G V x t)).toReal ≤ C * t ^ ((d : ℝ) / 2))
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
    (hd : 1 ≤ d) {lam Λ α β : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hα : 0 < α)
    (hαβ : α < β) (hβ1 : β < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ (Ω : Set E) (u v : E → ℝ) (x₀ : E) (t : ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        x₀ ∈ Ω → 0 < t → Bornology.IsBounded (mongeAmpereSection Ω u x₀ t) →
        closure (mongeAmpereSection Ω u x₀ t) ⊆ Ω →
        ContDiffOn ℝ 2 v (mongeAmpereSection Ω u x₀ t) →
        (∀ y ∈ mongeAmpereSection Ω u x₀ t, 0 ≤ v y) →
        (∀ y ∈ mongeAmpereSection Ω u x₀ t,
          ∑ i, ∑ j, (hessianMatrix u y).adjugateᵀ i j * hessianMatrix v y i j ≤ 0) →
        (∀ y ∈ mongeAmpereSection Ω u x₀ (α * t), 1 ≤ v y) →
        ∀ y ∈ mongeAmpereSection Ω u x₀ (β * t), c ≤ v y := by
  have hd0 : 0 < d := hd
  set s := (1 + β) / 2 with hs
  have hβs : β < s := by rw [hs]; linarith
  have hs1 : s < 1 := by rw [hs]; linarith
  obtain ⟨lam', Λ', hlam', hlam'Λ', hW⟩ :=
    exists_det_hessian_normalizedFn_bounds h46 hd0 hlam hlamΛ
  obtain ⟨c₁, hc₁, hdepth⟩ := exists_depth_section h28 h46 hd hlam hlamΛ
  set δ := c₁ * (1 - s) ^ d with hδdef
  have hδ : 0 < δ := mul_pos hc₁ (pow_pos (by linarith) d)
  have hR : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨c, hc0, hc1, hmain⟩ := exists_doubling_normalized h28 h213 h410 hcaf hd
    (R := d) (δ := δ) (M := 2 / δ) hR hδ (by positivity) hlam' hlam'Λ' hα hαβ hβs hs1.le
  refine ⟨c, hc0, hc1, fun Ω u v x₀ t hΩo hΩc hu hu2 hdet hx₀ ht hSb hScl hv2 hv0 hLv hv1 => ?_⟩
  have huc : ContinuousOn u Ω := hu2.continuousOn
  have hdiff : ∀ y ∈ Ω, DifferentiableAt ℝ u y := fun y hy =>
    (hu2.contDiffAt (hΩo.mem_nhds hy)).differentiableAt (by norm_num)
  obtain ⟨cJ, A, hJ⟩ := exists_isJohnNormalization_section hd0 hΩo hu huc hx₀ ht hSb
  have hA := hJ.det_ne_zero
  have hAs := hJ.isSymm
  set S := mongeAmpereSection Ω u x₀ t with hSdef
  set G := johnMap cJ A ⁻¹' S with hGdef
  set W := normalizedFn u x₀ t cJ A with hWdef
  set w : E → ℝ := fun z => W z + 1 with hwdef
  have hGo : IsOpen G := isOpen_preimage_section hΩo huc x₀ t cJ A
  have hGc : Convex ℝ G := convex_preimage_section hu x₀ t cJ A
  have hGΩ : G ⊆ johnMap cJ A ⁻¹' Ω := preimage_mono (mongeAmpereSection_subset _ _ _ _)
  have hwc : ConvexOn ℝ G w :=
    ((convexOn_normalizedFn hu x₀ ht cJ A).subset hGΩ hGc).add_const 1
  have hw2 : ContDiffOn ℝ 2 w G :=
    ((contDiffOn_normalizedFn hu2 x₀ t cJ A).mono hGΩ).add contDiffOn_const
  have hwH : ∀ z, hessianMatrix w z = hessianMatrix W z := fun z => hessianMatrix_add_const W 1 z
  have hwdet : ∀ z ∈ G, lam' ≤ (hessianMatrix w z).det ∧ (hessianMatrix w z).det ≤ Λ' :=
    fun z hz => by
      rw [hwH]; exact hW Ω u x₀ t cJ A hΩo hΩc hu hu2 hdet hx₀ ht hSb hScl hJ z hz
  -- the gradient bound on `G_{δ/2}`
  have hDw : ∀ z, δ / 2 ≤ infDist z Gᶜ → ‖fderiv ℝ w z‖ ≤ 2 / δ := by
    intro z hz
    have hzG : z ∈ G := mem_of_le_infDist_compl (half_pos hδ) hz
    have hfd : fderiv ℝ w z = fderiv ℝ W z := fderiv_add_const 1
    have h1 := norm_fderiv_normalizedFn_mul_infDist_le hu hx₀ (hdiff x₀ hx₀) ht hzG
      (hdiff _ (hGΩ hzG))
    rw [hfd, le_div_iff₀ hδ]
    have h2 : ‖fderiv ℝ W z‖ * (δ / 2) ≤ ‖fderiv ℝ W z‖ * infDist z Gᶜ :=
      mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    linarith
  -- the centre
  set z₀ := johnCenter cJ A x₀ with hz₀def
  have hz₀ : z₀ ∈ G := johnCenter_mem_preimage_section hx₀ ht cJ hA
  have hwz₀ : w z₀ ≤ 0 := by
    simp only [hwdef, hWdef, hz₀def, normalizedFn_johnCenter u x₀ ht cJ hA]; norm_num
  -- levels: `w z < r` and `Φ z ∈ Ω` give `z ∈ Φ⁻¹(S(x₀, r t))`
  have hlev : ∀ z ∈ G, ∀ r : ℝ, w z < r → z ∈ johnMap cJ A ⁻¹' mongeAmpereSection Ω u x₀ (r * t) :=
    fun z hz r hr => mem_preimage_section_of_normalizedFn_lt ht (hGΩ hz) (by
      simp only [hwdef] at hr; linarith)
  have hdep : ∀ z ∈ G, w z < s → δ ≤ infDist z Gᶜ := fun z hz hzs =>
    ((hdepth Ω u x₀ t cJ A hΩo hΩc hu hu2 hdet hx₀ ht hSb hScl hJ).2 s
      (by linarith) hs1.le z (hlev z hz s hzs))
  -- the transported supersolution `vt = v ∘ Φ`
  set vt : E → ℝ := fun z => v (johnMap cJ A z) with hvt
  have hvt2 : ContDiffOn ℝ 2 vt G := contDiffOn_comp_johnMap hv2 cJ A
  have hvt0 : ∀ z ∈ G, 0 ≤ vt z := fun z hz => hv0 _ hz
  have hLvt : ∀ z ∈ G, w z < s →
      ∑ i, ∑ j, (hessianMatrix w z).adjugateᵀ i j * hessianMatrix vt z i j ≤ 0 := by
    intro z hz _
    rw [hwH, hvt, sum_adjugate_hessianMatrix_normalizedFn hΩo hu2 x₀ t cJ hAs hA (hGΩ hz) v]
    exact mul_nonpos_of_nonneg_of_nonpos (covarianceFactor_pos ht hA).le (hLv _ hz)
  have hvt1 : ∀ z ∈ G, w z < α → 1 ≤ vt z := fun z hz hzα => hv1 _ (hlev z hz α hzα)
  have hcon := hmain G w vt z₀ hGo hGc hJ.2.1 hJ.2.2 hwc hw2 hwdet hDw hz₀ hwz₀ hdep hvt2 hvt0
    hLvt hvt1
  -- back to `S(x₀, βt)`
  intro y hy
  set z := johnCenter cJ A y with hzdef
  have hΦz : johnMap cJ A z = y := johnMap_johnCenter cJ hA y
  have hzβ : z ∈ johnMap cJ A ⁻¹' mongeAmpereSection Ω u x₀ (β * t) := by
    rw [mem_preimage, hΦz]; exact hy
  have hzG : z ∈ G := by
    rw [hGdef, mem_preimage, hΦz]
    exact mongeAmpereSection_mono (by nlinarith) hy
  have hwz : w z < β := by
    have := normalizedFn_lt_of_mem_section ht hzβ
    simp only [hwdef, hWdef]; linarith
  have := hcon z hzG hwz
  simpa only [hvt, hΦz] using this


set_option linter.unusedVariables false in
/-- **Doubling estimate, the forms used in [Le] Prop 5.1**, conditional on the same five inputs
(verbatim): for `0 < α < β < 1` there is `M₂ > 1`, depending only on `d, λ, Λ, α, β`, such that
in the setting of `exists_doubling`: `v > M₂` on `S(x₀, αt)` implies `v > 1` on
`S(x₀, βt)`; equivalently, `v(z) ≤ 1` at some `z ∈ S(x₀, βt)` implies `v(y) ≤ M₂` at some
`y ∈ S(x₀, αt)`. -/
theorem exists_doubling_lt
    (h28 : ∀ {d : ℕ}, 1 ≤ d →
      ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
        ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → (∀ x ∈ frontier Ω, u x = 0) →
        ∀ x ∈ Ω, ENNReal.ofReal (|u x| ^ d) ≤
          ENNReal.ofReal (C * Metric.diam Ω ^ (d - 1) * Metric.infDist x (frontier Ω)) *
            volume (subdifferentialImage Ω u Ω))
    (h46 : ∀ {d : ℕ} {lam Λ : ℝ}, 0 < lam → lam ≤ Λ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ)
          (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
          IsOpen G → Convex ℝ G → ConvexOn ℝ G V → ContDiffOn ℝ 2 V G →
          (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
          x ∈ G → 0 < t → Bornology.IsBounded (mongeAmpereSection G V x t) →
          closure (mongeAmpereSection G V x t) ⊆ G →
          c * t ^ ((d : ℝ) / 2) ≤ (volume (mongeAmpereSection G V x t)).toReal ∧
            (volume (mongeAmpereSection G V x t)).toReal ≤ C * t ^ ((d : ℝ) / 2))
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
    (hd : 1 ≤ d) {lam Λ α β : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hα : 0 < α)
    (hαβ : α < β) (hβ1 : β < 1) :
    ∃ M₂ : ℝ, 1 < M₂ ∧
      ∀ (Ω : Set E) (u v : E → ℝ) (x₀ : E) (t : ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        x₀ ∈ Ω → 0 < t → Bornology.IsBounded (mongeAmpereSection Ω u x₀ t) →
        closure (mongeAmpereSection Ω u x₀ t) ⊆ Ω →
        ContDiffOn ℝ 2 v (mongeAmpereSection Ω u x₀ t) →
        (∀ y ∈ mongeAmpereSection Ω u x₀ t, 0 ≤ v y) →
        (∀ y ∈ mongeAmpereSection Ω u x₀ t,
          ∑ i, ∑ j, (hessianMatrix u y).adjugateᵀ i j * hessianMatrix v y i j ≤ 0) →
        ((∀ y ∈ mongeAmpereSection Ω u x₀ (α * t), M₂ < v y) →
          ∀ y ∈ mongeAmpereSection Ω u x₀ (β * t), 1 < v y) ∧
        ((∃ z ∈ mongeAmpereSection Ω u x₀ (β * t), v z ≤ 1) →
          ∃ y ∈ mongeAmpereSection Ω u x₀ (α * t), v y ≤ M₂) := by
  obtain ⟨c, hc0, hc1, hmain⟩ :=
    exists_doubling h28 h46 h213 h410 hcaf hd hlam hlamΛ hα hαβ hβ1
  have hM₂ : 1 < 2 / c := by rw [lt_div_iff₀ hc0]; linarith
  refine ⟨2 / c, hM₂, fun Ω u v x₀ t hΩo hΩc hu hu2 hdet hx₀ ht hSb hScl hv2 hv0 hLv => ?_⟩
  have hSo : IsOpen (mongeAmpereSection Ω u x₀ t) :=
    isOpen_mongeAmpereSection hΩo hu2.continuousOn x₀ t
  have hfwd : (∀ y ∈ mongeAmpereSection Ω u x₀ (α * t), 2 / c < v y) →
      ∀ y ∈ mongeAmpereSection Ω u x₀ (β * t), 1 < v y := by
    intro hv1 y hy
    have hk : 0 < c / 2 := half_pos hc0
    have h := hmain Ω u (fun y => c / 2 * v y) x₀ t hΩo hΩc hu hu2 hdet hx₀ ht hSb hScl
      (contDiffOn_const.mul hv2) (fun y hy => mul_nonneg hk.le (hv0 y hy)) (fun y hy => ?_)
      (fun y hy => ?_) y hy
    · -- `c/2 · v ≥ c` gives `v ≥ 2`
      have : c * 2 ≤ c * v y := by nlinarith
      nlinarith
    · rw [hessianMatrix_const_mul' (hv2.contDiffAt (hSo.mem_nhds hy))]
      have h0 := hLv y hy
      have he : ∑ i, ∑ j, (hessianMatrix u y).adjugateᵀ i j * ((c / 2) • hessianMatrix v y) i j =
          c / 2 * ∑ i, ∑ j, (hessianMatrix u y).adjugateᵀ i j * hessianMatrix v y i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul]
        ring
      rw [he]
      exact mul_nonpos_of_nonneg_of_nonpos hk.le h0
    · have h1 := hv1 y hy
      have : c / 2 * (2 / c) = 1 := by field_simp
      nlinarith
  refine ⟨hfwd, fun ⟨z, hz, hvz⟩ => ?_⟩
  by_contra hcon
  push Not at hcon
  exact absurd hvz (not_le.2 (hfwd (fun y hy => hcon y hy) z hz))

end MongeAmpere.LinearizedHarnack

end
