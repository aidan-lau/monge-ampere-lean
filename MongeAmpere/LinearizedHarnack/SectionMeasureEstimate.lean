/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.LinearizedHarnack.SlidingParaboloids
public import MongeAmpere.Section.SectionInclusion

/-!
# The measure estimate for sections

[Le] (N. Q. Le, arXiv:1603.04763) Lemma 3.1 with `b = c = f = 0` (so `ε₁` is not needed) and
`A = cof D²u` (so `λ̃ = Λ̃ = 1`). Standing setting: `Ω` open convex, `u` convex and `C²` on `Ω`,
`λ ≤ det D²u ≤ Λ`; `S(y, t) = mongeAmpereSection Ω u y t`. The results are conditional on the
proved inputs `exists_abs_pow_le_volume_subdifferentialImage` (`h28`),
`exists_volume_section_bounds` (`h46`) and `exists_section_half_subset_homothety_image` (`h338`),
stated verbatim as premises (same text as `Section/OverlappingSections.lean`); constants depend only
on `d, λ, Λ`.

* `exists_measure_estimate_le_two`: universal `α₁ ∈ (0, 1/8]`, `δ₁ ∈ (0, 1)`, `M₁ = 6` such that,
  for every section `S(x₀, t)` bounded with closure in an open `U ⊆ Ω`, every `v ∈ C²(U)` with
  `v ≥ 0` on `closure S(x₀, t)` and `tr(cof D²u · D²v) ≤ 0` in `S(x₀, t)`, if `v ≤ 2` at some point
  of `S(x₀, α₁t)` then `|{v > M₁} ∩ S(x₀, t)| ≤ (1 - δ₁)|S(x₀, t)|`;
* `exists_measure_estimate` ([Le] Lemma 3.1): the same with `v ≤ 1` at a point of `S(x₀, α₁t)`.

**Scale.** [Le] states the lemma for a normalized section `S(0, 4t₀) ⋐ Ω`
(`B₁ ⊆ S(0, 4t₀) ⊆ B_n`), with `v` on `S(0, 4t₀)`, and reduces to `t₀ = 1`. The proof uses only
the inclusion property, the engulfing property and the volume estimate, which are affine
invariant and hold for every compactly contained section, so here it is stated directly for any
`S(x₀, t)` with `closure S(x₀, t) ⊆ U ⊆ Ω` (no normalization, no `S(x₀, 4t)`), with opening
`a = 8 / (σ t)`. The transport `cg5#rescale` is therefore not needed for this node.

**Proof** ([Le] p. 10–11). Vertices `V = S(x₀, α₁t)`; for `y ∈ V` slide
`P_y = v + a(u - u(y) - Du(y)(· - y))`. Inclusion (`exists_closure_section_subset`, `r = 1/8`):
`closure S(y, σt) ⊆ S(x₀, t)`, so `u - ℓ_y ≥ σt` on `∂S(x₀, t)` and `P_y ≥ 8` there ((3.11)).
Engulfing at `x₀` with height `α₁t`: `x₁ ∈ S(y, θα₁t)`, so `P_y(x₁) < 2 + aθα₁t ≤ 6` ((3.12),
`α₁ ≤ σ/(2θ)`). The abstract estimate `ofReal_mul_volume_le_of_slide`
(`LinearizedHarnack/SlidingParaboloids.lean`) gives `λ|S(x₀, α₁t)| ≤ Λ|{v ≤ 6} ∩ S(x₀, t)|`, and the
volume estimate (`h46`) concludes with `δ₁ = min (1/2) (λ c α₁^{d/2} / (Λ C))`.

**Deviations from [Le].** Hypothesis `v(x₁) ≤ 1` at a point instead of `inf_{S_{α₁}} v ≤ 1`
(`exists_measure_estimate_le_two` takes `v(x₁) ≤ 2`, which `inf ≤ 1` provides); supersolution `≤ 0`
for the operator form `∑ᵢⱼ (cof D²u)ᵀᵢⱼ (D²v)ᵢⱼ`; `v ∈ C²` instead of `W^{2,n}_loc`; `v ≥ 0` is used
only on `closure S(x₀, t)`.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal Matrix

namespace MongeAmpere.LinearizedHarnack

open MongeAmpere.Compat MongeAmpere.SectionGeometry

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- **Volume bookkeeping** (no premises): if `S` is open of finite measure, `v` is continuous on
`S` and `δ|S| ≤ |{v ≤ M} ∩ S|` with `0 ≤ δ ≤ 1`, then `|{v > M} ∩ S| ≤ (1 - δ)|S|`. -/
theorem volume_lt_le_of_le_volume_le {S : Set E} {v : E → ℝ} {M δ : ℝ} (hSo : IsOpen S)
    (hvc : ContinuousOn v S) (hSfin : volume S ≠ ∞) (hδ1 : δ ≤ 1)
    (hB : δ * (volume S).toReal ≤ (volume {x | x ∈ S ∧ v x ≤ M}).toReal) :
    volume {x | x ∈ S ∧ M < v x} ≤ ENNReal.ofReal (1 - δ) * volume S := by
  set B := {x | x ∈ S ∧ v x ≤ M} with hBdef
  set G := {x | x ∈ S ∧ M < v x} with hGdef
  have hGo : IsOpen G := hvc.isOpen_inter_preimage hSo isOpen_Ioi
  have hdisj : Disjoint B G :=
    Set.disjoint_left.2 fun x hxB hxG => absurd hxB.2 (not_le.2 hxG.2)
  have hunion : B ∪ G = S := by
    ext x
    constructor
    · rintro (hx | hx)
      exacts [hx.1, hx.1]
    · intro hx
      rcases le_or_gt (v x) M with h | h
      exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]
  have hadd : volume S = volume B + volume G := by
    rw [← hunion, measure_union hdisj hGo.measurableSet]
  have hBfin : volume B ≠ ∞ := ne_top_of_le_ne_top hSfin (measure_mono fun x hx => hx.1)
  have hGfin : volume G ≠ ∞ := ne_top_of_le_ne_top hSfin (measure_mono fun x hx => hx.1)
  have hreal : (volume S).toReal = (volume B).toReal + (volume G).toReal := by
    rw [hadd, ENNReal.toReal_add hBfin hGfin]
  have hg : (volume G).toReal ≤ (1 - δ) * (volume S).toReal := by nlinarith
  calc volume G = ENNReal.ofReal (volume G).toReal := (ENNReal.ofReal_toReal hGfin).symm
    _ ≤ ENNReal.ofReal ((1 - δ) * (volume S).toReal) := ENNReal.ofReal_le_ofReal hg
    _ = ENNReal.ofReal (1 - δ) * volume S := by
      rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_toReal hSfin]

/-- **Measure estimate** ([Le] Lemma 3.1, `b = c = f = 0`, with `v ≤ 2` at a point), conditional
on `exists_abs_pow_le_volume_subdifferentialImage` (`h28`), `exists_volume_section_bounds` (`h46`),
`exists_section_half_subset_homothety_image` (`h338`),
verbatim: there are `α₁ ∈ (0, 1/8]`, `δ₁ ∈ (0, 1)` and `M₁ > 1`, depending only on `d, λ, Λ`,
such that for every section `S(x₀, t)` (`t > 0`) bounded with closure in an open `U ⊆ Ω`, and
every `v ∈ C²(U)` with `v ≥ 0` on `closure S(x₀, t)` and `∑ᵢⱼ (cof D²u)ᵀᵢⱼ (D²v)ᵢⱼ ≤ 0` in
`S(x₀, t)`: if `v(x₁) ≤ 2` for some `x₁ ∈ S(x₀, α₁t)`, then
`|{y ∈ S(x₀, t) : v(y) > M₁}| ≤ (1 - δ₁)|S(x₀, t)|`. -/
theorem exists_measure_estimate_le_two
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
    (h338 : ∀ {d : ℕ} {lam Λ D : ℝ}, 0 < lam → lam ≤ Λ →
      ∃ δ t_g : ℝ, δ ∈ Ioo 0 1 ∧ t_g ∈ Ioc 0 1 ∧
        ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ),
          IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
          ConvexOn ℝ G V → ContDiffOn ℝ 2 V G → ContinuousOn V (closure G) →
          (∀ y ∈ frontier G, V y = 0) →
          (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ t : ℝ, 0 < t → t ≤ t_g →
            closure (mongeAmpereSection G V x t) ⊆ G ∧
              mongeAmpereSection G V x (t / 2) ⊆
                AffineMap.homothety x (1 - δ) '' mongeAmpereSection G V x t)
    (hd : 1 ≤ d) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ α₁ δ₁ M₁ : ℝ, 0 < α₁ ∧ α₁ ≤ 1 / 8 ∧ 0 < δ₁ ∧ δ₁ < 1 ∧ 1 < M₁ ∧
      ∀ (Ω U : Set E) (u v : E → ℝ) (x₀ : E) (t : ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        x₀ ∈ Ω → 0 < t → Bornology.IsBounded (mongeAmpereSection Ω u x₀ t) →
        IsOpen U → U ⊆ Ω → closure (mongeAmpereSection Ω u x₀ t) ⊆ U →
        ContDiffOn ℝ 2 v U →
        (∀ y ∈ closure (mongeAmpereSection Ω u x₀ t), 0 ≤ v y) →
        (∀ y ∈ mongeAmpereSection Ω u x₀ t,
          ∑ i, ∑ j, (hessianMatrix u y).adjugateᵀ i j * hessianMatrix v y i j ≤ 0) →
        (∃ x₁ ∈ mongeAmpereSection Ω u x₀ (α₁ * t), v x₁ ≤ 2) →
        volume {y | y ∈ mongeAmpereSection Ω u x₀ t ∧ M₁ < v y} ≤
          ENNReal.ofReal (1 - δ₁) * volume (mongeAmpereSection Ω u x₀ t) := by
  obtain ⟨σ, hσ, hincl⟩ := exists_closure_section_subset h28 h46 h338 hd hlam hlamΛ
    (r := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨θ, hθ, hEng⟩ := exists_engulfing h28 h46 hd hlam hlamΛ
  obtain ⟨c, C, hc, hC, hvol⟩ := h46 (d := d) hlam hlamΛ
  have hΛ : 0 < Λ := hlam.trans_le hlamΛ
  have hθ0 : 0 < θ := by linarith
  set α₁ : ℝ := min (1 / 8) (σ / (2 * θ)) with hα₁
  have hα₁0 : 0 < α₁ := lt_min (by norm_num) (by positivity)
  have hα₁8 : α₁ ≤ 1 / 8 := min_le_left _ _
  have hα₁σ : α₁ ≤ σ / (2 * θ) := min_le_right _ _
  set p : ℝ := (d : ℝ) / 2 with hp
  set K : ℝ := lam * c * α₁ ^ p / (Λ * C) with hKdef
  have hK0 : 0 < K := by positivity
  set δ₁ : ℝ := min (1 / 2) K with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min (by norm_num) hK0
  have hδ₁1 : δ₁ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨α₁, δ₁, 6, hα₁0, hα₁8, hδ₁0, hδ₁1, by norm_num,
    fun Ω U u v x₀ t hΩo hΩc hu hu2 hdet hx₀ ht hSb hUo hUΩ hSU hv2 hv0 hsuper hx₁ => ?_⟩
  obtain ⟨x₁, hx₁V, hvx₁⟩ := hx₁
  set S := mongeAmpereSection Ω u x₀ t with hS
  set V := mongeAmpereSection Ω u x₀ (α₁ * t) with hV
  have hScl : closure S ⊆ Ω := hSU.trans hUΩ
  have huc : ContinuousOn u Ω := hu2.continuousOn
  have hSo : IsOpen S := isOpen_mongeAmpereSection hΩo huc x₀ t
  have hVo : IsOpen V := isOpen_mongeAmpereSection hΩo huc x₀ (α₁ * t)
  have hα₁t : 0 < α₁ * t := mul_pos hα₁0 ht
  have hVS : V ⊆ S := mongeAmpereSection_mono (by nlinarith)
  have hV8 : V ⊆ mongeAmpereSection Ω u x₀ (1 / 8 * t) := mongeAmpereSection_mono (by nlinarith)
  have h2S : mongeAmpereSection Ω u x₀ (2 * (α₁ * t)) ⊆ S := mongeAmpereSection_mono (by nlinarith)
  have hEng' := hEng Ω u hΩo hΩc hu hu2 hdet
  -- the opening `a = 8 / (σ t)`
  set a : ℝ := 8 / (σ * t) with ha
  have ha0 : 0 < a := by positivity
  have haσ : a * (σ * t) = 8 := by rw [ha]; field_simp
  have haθ : a * (θ * (α₁ * t)) ≤ 4 := by
    have h2θ := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * θ)).1 hα₁σ
    have heq : a * (θ * (α₁ * t)) = 8 * (θ * α₁) / σ := by rw [ha]; field_simp
    rw [heq, div_le_iff₀ hσ]
    nlinarith
  -- (3.12): `P_y(x₁) < 6` for every vertex `y` (engulfing)
  have hx₁lt : ∀ y ∈ V, slideFun u v a y x₁ < 6 := by
    intro y hy
    have hx₁y : x₁ ∈ mongeAmpereSection Ω u y (θ * (α₁ * t)) :=
      hEng' x₀ (α₁ * t) hx₀ hα₁t (hSb.subset h2S) ((closure_mono h2S).trans hScl) y hy hx₁V
    have h1 : a * (u x₁ - (u y + fderiv ℝ u y (x₁ - y))) < a * (θ * (α₁ * t)) :=
      mul_lt_mul_of_pos_left (by linarith [hx₁y.2]) ha0
    simp only [slideFun]
    linarith
  -- (3.11): `P_y ≥ 8` on `∂S(x₀, t)` (inclusion)
  have hsep : ∀ y ∈ V, ∀ z ∈ frontier S, slideFun u v a y x₁ < slideFun u v a y z := by
    intro y hy z hz
    have hzcl : z ∈ closure S := frontier_subset_closure hz
    have hzS : z ∉ S := by
      rw [hSo.frontier_eq] at hz
      exact hz.2
    have hzΩ : z ∈ Ω := hScl hzcl
    obtain ⟨-, hcly⟩ := hincl Ω u x₀ t hΩo hΩc hu hu2 hdet hx₀ ht hSb hScl y (hV8 hy)
    have hzy : z ∉ mongeAmpereSection Ω u y (σ * t) := fun h => hzS (hcly (subset_closure h))
    have hgap : σ * t ≤ u z - (u y + fderiv ℝ u y (z - y)) := by
      by_contra h
      exact hzy ⟨hzΩ, by linarith⟩
    have h1 : a * (σ * t) ≤ a * (u z - (u y + fderiv ℝ u y (z - y))) :=
      mul_le_mul_of_nonneg_left hgap ha0.le
    have h2 := hx₁lt y hy
    have hvz := hv0 z hzcl
    simp only [slideFun] at h2 ⊢
    linarith
  -- the abstract estimate: `λ |V| ≤ Λ |{v ≤ 6} ∩ S|`
  have hcore := ofReal_mul_volume_le_of_slide hΩo hΩc hu hu2 hlam hdet hUo hUΩ hv2 hSo hSb hSU
    hsuper ha0 hVS hVo.measurableSet (hVS hx₁V) hsep (fun y hy => (hx₁lt y hy).le)
  -- volumes
  have hVb : Bornology.IsBounded V := hSb.subset hVS
  have hVcl : closure V ⊆ Ω := (closure_mono hVS).trans hScl
  obtain ⟨hVlow, -⟩ := hvol Ω u x₀ (α₁ * t) hΩo hΩc hu hu2 hdet hx₀ hα₁t hVb hVcl
  obtain ⟨-, hSup⟩ := hvol Ω u x₀ t hΩo hΩc hu hu2 hdet hx₀ ht hSb hScl
  have hSfin : volume S ≠ ∞ := hSb.measure_lt_top.ne
  have hBfin : volume {x | x ∈ S ∧ v x ≤ 6} ≠ ∞ :=
    ne_top_of_le_ne_top hSfin (measure_mono fun x hx => hx.1)
  have hcoreR : lam * (volume V).toReal ≤ Λ * (volume {x | x ∈ S ∧ v x ≤ 6}).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin) hcore
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le,
      ENNReal.toReal_ofReal hΛ.le] at h
  have hmul : (α₁ * t) ^ p = α₁ ^ p * t ^ p := Real.mul_rpow hα₁0.le ht.le
  have hKeq : Λ * C * K = lam * c * α₁ ^ p := by rw [hKdef]; field_simp
  have hB : δ₁ * (volume S).toReal ≤ (volume {x | x ∈ S ∧ v x ≤ 6}).toReal := by
    calc δ₁ * (volume S).toReal ≤ K * (volume S).toReal :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) ENNReal.toReal_nonneg
      _ ≤ K * (C * t ^ p) := mul_le_mul_of_nonneg_left hSup hK0.le
      _ ≤ (volume {x | x ∈ S ∧ v x ≤ 6}).toReal := by
        have h1 : Λ * (K * (C * t ^ p)) = lam * (c * (α₁ * t) ^ p) := by
          rw [hmul]
          linear_combination t ^ p * hKeq
        have h2 : lam * (c * (α₁ * t) ^ p) ≤ Λ * (volume {x | x ∈ S ∧ v x ≤ 6}).toReal :=
          (mul_le_mul_of_nonneg_left hVlow hlam.le).trans hcoreR
        refine le_of_mul_le_mul_left ?_ hΛ
        rw [h1]
        exact h2
  exact volume_lt_le_of_le_volume_le hSo (hv2.continuousOn.mono (subset_closure.trans hSU)) hSfin
    hδ₁1.le hB

/-- **Measure estimate** ([Le] Lemma 3.1, `b = c = f = 0`), conditional on
`exists_abs_pow_le_volume_subdifferentialImage`
(`h28`), `exists_volume_section_bounds` (`h46`), `exists_section_half_subset_homothety_image`
(`h338`), verbatim: there are
`α₁ ∈ (0, 1/8]`, `δ₁ ∈ (0, 1)` and `M₁ > 1`, depending only on `d, λ, Λ`, such that for every
section `S(x₀, t)` (`t > 0`) bounded with closure in an open `U ⊆ Ω`, and every `v ∈ C²(U)` with
`v ≥ 0` on `closure S(x₀, t)` and `∑ᵢⱼ (cof D²u)ᵀᵢⱼ (D²v)ᵢⱼ ≤ 0` in `S(x₀, t)`: if `v(x₁) ≤ 1`
for some `x₁ ∈ S(x₀, α₁t)`, then `|{y ∈ S(x₀, t) : v(y) > M₁}| ≤ (1 - δ₁)|S(x₀, t)|`. -/
theorem exists_measure_estimate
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
    (h338 : ∀ {d : ℕ} {lam Λ D : ℝ}, 0 < lam → lam ≤ Λ →
      ∃ δ t_g : ℝ, δ ∈ Ioo 0 1 ∧ t_g ∈ Ioc 0 1 ∧
        ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ),
          IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
          ConvexOn ℝ G V → ContDiffOn ℝ 2 V G → ContinuousOn V (closure G) →
          (∀ y ∈ frontier G, V y = 0) →
          (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ t : ℝ, 0 < t → t ≤ t_g →
            closure (mongeAmpereSection G V x t) ⊆ G ∧
              mongeAmpereSection G V x (t / 2) ⊆
                AffineMap.homothety x (1 - δ) '' mongeAmpereSection G V x t)
    (hd : 1 ≤ d) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ α₁ δ₁ M₁ : ℝ, 0 < α₁ ∧ α₁ ≤ 1 / 8 ∧ 0 < δ₁ ∧ δ₁ < 1 ∧ 1 < M₁ ∧
      ∀ (Ω U : Set E) (u v : E → ℝ) (x₀ : E) (t : ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        x₀ ∈ Ω → 0 < t → Bornology.IsBounded (mongeAmpereSection Ω u x₀ t) →
        IsOpen U → U ⊆ Ω → closure (mongeAmpereSection Ω u x₀ t) ⊆ U →
        ContDiffOn ℝ 2 v U →
        (∀ y ∈ closure (mongeAmpereSection Ω u x₀ t), 0 ≤ v y) →
        (∀ y ∈ mongeAmpereSection Ω u x₀ t,
          ∑ i, ∑ j, (hessianMatrix u y).adjugateᵀ i j * hessianMatrix v y i j ≤ 0) →
        (∃ x₁ ∈ mongeAmpereSection Ω u x₀ (α₁ * t), v x₁ ≤ 1) →
        volume {y | y ∈ mongeAmpereSection Ω u x₀ t ∧ M₁ < v y} ≤
          ENNReal.ofReal (1 - δ₁) * volume (mongeAmpereSection Ω u x₀ t) := by
  obtain ⟨α₁, δ₁, M₁, h1, h2, h3, h4, h5, hmain⟩ :=
    exists_measure_estimate_le_two h28 h46 h338 hd hlam hlamΛ
  refine ⟨α₁, δ₁, M₁, h1, h2, h3, h4, h5,
    fun Ω U u v x₀ t hΩo hΩc hu hu2 hdet hx₀ ht hSb hUo hUΩ hSU hv2 hv0 hsuper hx₁ => ?_⟩
  obtain ⟨x₁, hx₁V, hvx₁⟩ := hx₁
  exact hmain Ω U u v x₀ t hΩo hΩc hu hu2 hdet hx₀ ht hSb hUo hUΩ hSU hv2 hv0 hsuper
    ⟨x₁, hx₁V, by linarith⟩

end MongeAmpere.LinearizedHarnack

end
