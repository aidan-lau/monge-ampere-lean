/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.LinearizedHarnack.HessianBadSet
public import MongeAmpere.Section.ConvexGradientBound
public import MongeAmpere.Convex.SupportingAffineMap
public import MongeAmpere.Convex.StraszewiczHilbert
public import MongeAmpere.Defs.SubdifferentialImage

/-!
# The auxiliary function `h_ε` of the doubling estimate

The auxiliary function ([Le] = N. Q. Le, arXiv:1603.04763, (4.24)–(4.27)), in hypothesis form: a
normalized domain `B₁ ⊆ G ⊆ B_R` (the section `S₄`), a depth `δ > 0`, a convex `u ∈ C²(G)` with
`|Du| ≤ M` on `G_{δ/2} = {δ/2 ≤ dist(·, Gᶜ)}`, a density level `κ > 0` ([Le]: `κ = 2ⁿΛ`), and
`0 < ε ≤ 1`. With the bad set `H_ε = {x ∈ G_δ : ε tr D²u(x) ≥ 1}` and the smoothed density `φ_ε`
(`LinearizedHarnack/HessianBadSet.lean`), `h_ε` is the convex solution of `det D²h_ε = κ φ_ε` in
`G`, `h_ε = 0` on `∂G`.

Main result, **conditional** on four proved inputs stated verbatim as premises:
`exists_abs_pow_le_volume_subdifferentialImage` (`h28`),
`existsUnique_dirichlet_isMongeAmpereMeasure` (`h213`),
`contactSet_eq_singleton_or_exposedPoints_eq_empty` (`h410`),
`exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure` (`hcaf`):

* `exists_auxiliary_solution`: there is `C₁ = C₁(d, R, δ, M, κ) > 0` such that for all such data
  there is `h` convex, strictly convex, `C²` on `G`, continuous on `Ḡ`, `0` on `∂G`, with
  `κε ≤ det D²h ≤ κ` on `G`, `det D²h = κ` on `H_ε`, `-C₁ ε^{1/d} ≤ h ≤ 0` on `G` and
  `|Dh| ≤ C₁ ε^{1/d} / δ` on `G_δ`.

Unconditional helpers: `nonpos_of_convexOn_of_continuousOn_closure` (a convex function on an
open bounded convex `G`, continuous on `Ḡ` and `0` on `∂G`, is `≤ 0`),
`neg_of_le_volume_subdifferentialImage` (and `< 0` if its Monge–Ampère measure is bounded below
by `c |·|`, `c > 0`), and
`strictConvexOn_of_contact_dichotomy` (strict convexity from the dichotomy of
`contactSet_eq_singleton_or_exposedPoints_eq_empty`, adapted from
`MongeAmpere/InteriorC2Alpha/HigherRegularity/DetOneInteriorSmooth.lean`
`strictConvexOn_of_isMongeAmpereMeasure_volume`, with general determinant bounds and convexity on
`G` only).

Deviation from [Le]: `H_ε` is defined with `tr D²u` instead of `‖D²u‖` (see
`LinearizedHarnack/HessianBadSet.lean`); `|Dh_ε|` is bounded on `G_δ` (which contains `S₂ ⊆ S₃` in
the application), not on `S₂`.
-/

public section

open MeasureTheory Set Metric Filter
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace

namespace MongeAmpere.LinearizedHarnack

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Sign of zero-boundary convex functions -/

/-- A convex function on a bounded open convex `G`, continuous on `Ḡ` and `0` on `∂G`, is
`≤ 0` in `G`. (Convexity on `G` only; the boundary values enter by continuity.) -/
theorem nonpos_of_convexOn_of_continuousOn_closure (hd : 1 ≤ d) {G : Set E} (hGo : IsOpen G)
    (hGb : Bornology.IsBounded G) (hGc : Convex ℝ G) {h : E → ℝ} (hh : ConvexOn ℝ G h)
    (hcont : ContinuousOn h (closure G)) (h0 : ∀ x ∈ frontier G, h x = 0) :
    ∀ y ∈ G, h y ≤ 0 := by
  intro y hy
  have := nontrivial_euclideanSpace hd
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨a, ha, hpa⟩ := exists_pos_add_smul_mem_frontier hGo hGb hy hv
  obtain ⟨b, hb, hpb⟩ := exists_pos_add_smul_mem_frontier hGo hGb hy (neg_ne_zero.2 hv)
  set p := y + a • v
  set q := y + b • -v
  have hab : 0 < a + b := by linarith
  set α := b / (a + b)
  set β := a / (a + b)
  have hαβ : α + β = 1 := by simp only [α, β]; rw [← add_div, add_comm b a, div_self hab.ne']
  have hα : 0 ≤ α := by positivity
  have hβ : 0 ≤ β := by positivity
  -- points of the open segments `(y, p)` and `(y, q)` lie in `G`
  have hseg : ∀ z ∈ frontier G, ∀ t ∈ Ioo (0 : ℝ) 1, (1 - t) • y + t • z ∈ G := by
    intro z hz t ht
    have := hGc.combo_interior_closure_mem_interior (by rwa [hGo.interior_eq])
      (frontier_subset_closure hz) (by linarith [ht.2] : (0 : ℝ) < 1 - t) ht.1.le (by ring)
    rwa [hGo.interior_eq] at this
  have hcomb : ∀ t : ℝ, α • ((1 - t) • y + t • p) + β • ((1 - t) • y + t • q) = y := by
    intro t
    calc _ = (α + β) • y + (t * (α * a - β * b)) • v := by simp only [p, q]; module
      _ = y := by
          rw [hαβ, show α * a - β * b = 0 by simp only [α, β]; field_simp; ring]
          simp
  -- the limit `t → 1⁻`
  have hlim : ∀ z ∈ frontier G,
      Tendsto (fun t : ℝ => h ((1 - t) • y + t • z)) (𝓝[<] 1) (𝓝 (h z)) := by
    intro z hz
    have hc : Tendsto (fun t : ℝ => (1 - t) • y + t • z) (𝓝[<] 1) (𝓝[closure G] z) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hcont' : Continuous fun t : ℝ => (1 - t) • y + t • z := by fun_prop
        have := hcont'.tendsto 1
        simp only [sub_self, zero_smul, one_smul, zero_add] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
        exact subset_closure (hseg z hz t ht)
    exact (hcont z (frontier_subset_closure hz)).tendsto.comp hc
  have hL : Tendsto (fun t : ℝ => α * h ((1 - t) • y + t • p) + β * h ((1 - t) • y + t • q))
      (𝓝[<] 1) (𝓝 (α * h p + β * h q)) :=
    ((hlim p hpa).const_mul α).add ((hlim q hpb).const_mul β)
  rw [h0 p hpa, h0 q hpb, mul_zero, mul_zero, add_zero] at hL
  refine ge_of_tendsto hL ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
  have := hh.2 (hseg p hpa t ht) (hseg q hpb t ht) hα hβ hαβ
  rwa [hcomb, smul_eq_mul, smul_eq_mul] at this

/-- A convex function `≤ 0` on an open `G` whose Monge–Ampère measure is bounded below by
`c |·|`, `c > 0`, is `< 0` in `G`. -/
theorem neg_of_le_volume_subdifferentialImage (hd : 1 ≤ d) {G : Set E} (hGo : IsOpen G)
    {h : E → ℝ} (hh : ConvexOn ℝ G h) (hle : ∀ y ∈ G, h y ≤ 0) {c : ℝ} (hc : 0 < c)
    (hMA : ∀ A ⊆ G, MeasurableSet A →
      ENNReal.ofReal c * volume A ≤ volume (subdifferentialImage G h A)) :
    ∀ y ∈ G, h y < 0 := by
  intro y hy
  refine lt_of_le_of_ne (hle y hy) fun hy0 => ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hGo y hy
  have hzero : ∀ x ∈ ball y r, h x = 0 := by
    intro x hx
    have hx' : (2 : ℝ) • y - x ∈ ball y r := by
      rw [mem_ball, dist_eq_norm, show (2 : ℝ) • y - x - y = y - x by module, ← dist_eq_norm,
        dist_comm]
      exact hx
    have h1 := hh.2 (hball hx) (hball hx')
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • y - x) = y := by module
    rw [hm, hy0, smul_eq_mul, smul_eq_mul] at h1
    have := hle _ (hball hx)
    have := hle _ (hball hx')
    linarith
  have hsub : subdifferentialImage G h (ball y (r / 2)) ⊆ {0} := by
    intro p hp
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.1 hp
    by_contra hp0
    have hpn : 0 < ‖p‖ := norm_pos_iff.2 (by simpa using hp0)
    set t := r / (2 * (‖p‖ + 1)) with ht_def
    have ht : 0 < t := by positivity
    have hx2 : x ∈ ball y r := ball_subset_ball (by linarith) hx
    have hz : x + t • p ∈ ball y r := by
      rw [mem_ball] at hx ⊢
      have htp : t * ‖p‖ ≤ r / 2 := by
        rw [ht_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg p]
      calc dist (x + t • p) y ≤ dist (x + t • p) x + dist x y := dist_triangle _ _ _
        _ < r / 2 + r / 2 := by
          refine add_lt_add_of_le_of_lt ?_ hx
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
          exact htp
        _ = r := by ring
    have hpx' : h x + ⟪p, x + t • p - x⟫ ≤ h (x + t • p) := hpx (x + t • p) (hball hz)
    rw [hzero x hx2, hzero _ hz, add_sub_cancel_left, inner_smul_right,
      real_inner_self_eq_norm_sq] at hpx'
    have := mul_pos ht (pow_pos hpn 2)
    linarith
  have hvol := hMA (ball y (r / 2)) ((ball_subset_ball (by linarith)).trans hball)
    measurableSet_ball
  have := nontrivial_euclideanSpace hd
  have h0 : volume (subdifferentialImage G h (ball y (r / 2))) = 0 :=
    measure_mono_null hsub (measure_singleton 0)
  rw [h0] at hvol
  have hpos := measure_ball_pos volume y (by positivity : 0 < r / 2)
  have : ENNReal.ofReal c * volume (ball y (r / 2)) ≠ 0 :=
    mul_ne_zero (by simpa using hc) hpos.ne'
  exact this (le_antisymm hvol (by simp))

/-! ### Strict convexity from Caffarelli's localization -/

/-- **Strict convexity** of a negative zero-boundary convex function whose contact sets obey the
dichotomy of `contactSet_eq_singleton_or_exposedPoints_eq_empty` (`hdich`: every contact set of a
supporting affine function at a
point of `G` is a singleton or has no exposed points). Adapted from
`strictConvexOn_of_isMongeAmpereMeasure_volume`
(`MongeAmpere/InteriorC2Alpha/HigherRegularity/DetOneInteriorSmooth.lean`): a non-singleton
contact set `C` has no exposed points, so the exposed points of the compact convex `C̄` lie on
`∂G` where `h = 0`; by Straszewicz `ℓ = 0` on `C̄`, contradicting `h < 0`. -/
theorem strictConvexOn_of_contact_dichotomy {G : Set E} (hGo : IsOpen G)
    (hGb : Bornology.IsBounded G) (hGc : Convex ℝ G) {Z : E → ℝ} (hZG : ConvexOn ℝ G Z)
    (hZcont : ContinuousOn Z (closure G)) (hZ0 : ∀ x ∈ frontier G, Z x = 0)
    (hneg : ∀ y ∈ G, Z y < 0)
    (hdich : ∀ x₀ ∈ G, ∀ ℓ : E →ᵃ[ℝ] ℝ, (∀ y ∈ G, ℓ y ≤ Z y) → ℓ x₀ = Z x₀ →
      (∃ z, {y | y ∈ G ∧ Z y = ℓ y} = {z}) ∨
        Set.exposedPoints ℝ {y | y ∈ G ∧ Z y = ℓ y} = ∅) :
    StrictConvexOn ℝ G Z := by
  refine ⟨hGc, fun x hx y hy hxy a b ha hb hab => ?_⟩
  have hm : a • x + b • y ∈ G := hGc hx hy ha.le hb.le hab
  by_contra hlt'
  have hlt := not_lt.1 hlt'
  simp only [smul_eq_mul] at hlt
  obtain ⟨ℓ, hℓle, hℓm⟩ := ConvexOn.exists_affineMap_le_eq hGo hZG (hZcont.mono subset_closure) hm
  have hcomb : ℓ (a • x + b • y) = a * ℓ x + b * ℓ y := by
    rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  have h1 := hℓle x hx
  have h2 := hℓle y hy
  have t1 : 0 ≤ a * (Z x - ℓ x) := mul_nonneg ha.le (sub_nonneg.2 h1)
  have t2 : 0 ≤ b * (Z y - ℓ y) := mul_nonneg hb.le (sub_nonneg.2 h2)
  have e1 : a * (Z x - ℓ x) + b * (Z y - ℓ y) = (a * Z x + b * Z y) - ℓ (a • x + b • y) := by
    rw [hcomb]; ring
  have hs : a * (Z x - ℓ x) + b * (Z y - ℓ y) ≤ 0 := by rw [e1, hℓm]; linarith
  have hxC : Z x = ℓ x := by
    have := (mul_eq_zero.1 (show a * (Z x - ℓ x) = 0 by linarith)).resolve_left ha.ne'
    linarith
  have hyC : Z y = ℓ y := by
    have := (mul_eq_zero.1 (show b * (Z y - ℓ y) = 0 by linarith)).resolve_left hb.ne'
    linarith
  rcases hdich _ hm ℓ hℓle hℓm with ⟨z, hz⟩ | hexp
  · have hxz : x ∈ {w | w ∈ G ∧ Z w = ℓ w} := ⟨hx, hxC⟩
    have hyz : y ∈ {w | w ∈ G ∧ Z w = ℓ w} := ⟨hy, hyC⟩
    rw [hz, mem_singleton_iff] at hxz hyz
    exact hxy (hxz.trans hyz.symm)
  set C : Set E := {w | w ∈ G ∧ Z w = ℓ w} with hC
  have hCG : C ⊆ G := fun w hw => hw.1
  have hCconv : Convex ℝ C := by
    intro p hp q hq s t hs ht hst
    refine ⟨hGc hp.1 hq.1 hs ht hst, le_antisymm ?_ (hℓle _ (hGc hp.1 hq.1 hs ht hst))⟩
    calc Z (s • p + t • q) ≤ s • Z p + t • Z q := hZG.2 hp.1 hq.1 hs ht hst
      _ = ℓ (s • p + t • q) := by rw [hp.2, hq.2, Convex.combo_affine_apply hst]
  have hKc : IsCompact (closure C) := (hGb.subset hCG).isCompact_closure
  have hKconv : Convex ℝ (closure C) := hCconv.closure
  have hKsub : closure C ⊆ closure G := closure_mono hCG
  have hℓc : Continuous ℓ := ℓ.continuous_of_finiteDimensional
  have hKeq : ∀ w ∈ closure C, Z w = ℓ w := by
    have hclosed : IsClosed (closure G ∩ (fun w => Z w - ℓ w) ⁻¹' {0}) :=
      (hZcont.sub hℓc.continuousOn).preimage_isClosed_of_isClosed isClosed_closure
        isClosed_singleton
    have hsub : closure C ⊆ closure G ∩ (fun w => Z w - ℓ w) ⁻¹' {0} :=
      closure_minimal (fun w hw => ⟨subset_closure hw.1, by simp [hw.2]⟩) hclosed
    intro w hw
    have := (hsub hw).2
    simp only [mem_preimage, mem_singleton_iff, sub_eq_zero] at this
    exact this
  have hexpG : ∀ e ∈ (closure C).exposedPoints ℝ, e ∈ frontier G := by
    intro e he
    have heK : e ∈ closure C := he.1
    rw [hGo.frontier_eq]
    refine ⟨hKsub heK, fun heG => ?_⟩
    have heC : e ∈ C := ⟨heG, hKeq e heK⟩
    have : e ∈ C.exposedPoints ℝ := by
      obtain ⟨-, l, hl⟩ := he
      exact ⟨heC, l, fun w hw => hl w (subset_closure hw)⟩
    rw [hexp] at this
    exact this
  have hℓ0 : ∀ w ∈ closure C, ℓ w = 0 := by
    have hzc : IsClosed {w : E | ℓ w = 0} := isClosed_eq hℓc continuous_const
    have hconv0 : Convex ℝ {w : E | ℓ w = 0} := by
      intro p hp q hq s t hs ht hst
      simp only [mem_ofPred_eq] at hp hq ⊢
      rw [Convex.combo_affine_apply hst, hp, hq]
      simp
    intro w hw
    rw [← closure_convexHull_exposedPoints hKc hKconv] at hw
    refine closure_minimal (convexHull_min (fun e he => ?_) hconv0) hzc hw
    change ℓ e = 0
    rw [← hKeq e he.1, hZ0 e (hexpG e he)]
  exact (hneg _ hm).ne (hℓm.symm.trans (hℓ0 _ (subset_closure ⟨hm, hℓm.symm⟩)))

/-! ### `C²` solutions of the Dirichlet problem with a Hölder density -/

set_option linter.unusedVariables false in
/-- **`C²` zero-boundary solution with a `C^{0,1/2}` density**, conditional on
`existsUnique_dirichlet_isMongeAmpereMeasure` (`h213`),
`contactSet_eq_singleton_or_exposedPoints_eq_empty` (`h410`) and
`exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure`
(`hcaf`), all verbatim: on a normalized `B₁ ⊆ G ⊆ B_R`, for `λ ≤ F ≤ Λ` with
`‖F‖_{C^{0,1/2}(G)} ≤ K`, the Aleksandrov solution `h` of `det D²h = F`, `h = 0` on `∂G`, is
strictly convex, negative, `C²` on `G` and solves `det D²h = F` pointwise. -/
theorem exists_contDiffOn_dirichlet_of_holder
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
    (hd : 1 ≤ d) {R : ℝ} {G : Set E} (hGo : IsOpen G) (hGc : Convex ℝ G)
    (hB1 : ball (0 : E) 1 ⊆ G) (hGR : G ⊆ ball 0 R) {F : E → ℝ} {lam Λ : ℝ} (hlam : 0 < lam)
    (hlamΛ : lam ≤ Λ) (hF : ∀ x ∈ G, lam ≤ F x ∧ F x ≤ Λ) {K : ℝ≥0}
    (hFH : HolderNormLE 0 (1 / 2) G F K) :
    ∃ h : E → ℝ, ConvexOn ℝ G h ∧ StrictConvexOn ℝ G h ∧ ContDiffOn ℝ 2 h G ∧
      ContinuousOn h (closure G) ∧ (∀ x ∈ frontier G, h x = 0) ∧ (∀ x ∈ G, h x < 0) ∧
      (∀ x ∈ G, (hessianMatrix h x).det = F x) ∧
      IsMongeAmpereMeasure G h (volume.withDensity fun x => ENNReal.ofReal (F x)) := by
  have hGb : Bornology.IsBounded G := isBounded_ball.subset hGR
  have hFc : ContinuousOn F G := (Compat.holderNormLE_zero_iff.1 hFH).1
  set μ : Measure E := volume.withDensity fun x => ENNReal.ofReal (F x) with hμ
  -- the density bounds on measurable subsets
  have hμA : ∀ A ⊆ G, MeasurableSet A →
      ENNReal.ofReal lam * volume A ≤ μ A ∧ μ A ≤ ENNReal.ofReal Λ * volume A := by
    intro A hAG hA
    rw [hμ, withDensity_apply _ hA]
    constructor
    · calc ENNReal.ofReal lam * volume A = ∫⁻ _ in A, ENNReal.ofReal lam :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in A, ENNReal.ofReal (F x) :=
            setLIntegral_mono' hA fun x hx => ENNReal.ofReal_le_ofReal (hF x (hAG hx)).1
    · calc ∫⁻ x in A, ENNReal.ofReal (F x) ≤ ∫⁻ _ in A, ENNReal.ofReal Λ :=
            setLIntegral_mono' hA fun x hx => ENNReal.ofReal_le_ofReal (hF x (hAG hx)).2
        _ = ENNReal.ofReal Λ * volume A := setLIntegral_const _ _
  have hμG : μ G < ⊤ :=
    (hμA G subset_rfl hGo.measurableSet).2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hGb.measure_lt_top)
  -- existence (`existsUnique_dirichlet_isMongeAmpereMeasure`, `ℓ = 0`)
  obtain ⟨⟨h, hconv, hcont, hMA, hbd⟩, -⟩ := h213 hd hGo hGb hGc μ hμG 0
  have hbd0 : ∀ x ∈ frontier G, h x = 0 := fun x hx => by simpa using hbd x hx
  have hMAb : ∀ A ⊆ G, MeasurableSet A →
      ENNReal.ofReal lam * volume A ≤ volume (subdifferentialImage G h A) ∧
        volume (subdifferentialImage G h A) ≤ ENNReal.ofReal Λ * volume A := by
    intro A hAG hA
    rw [hMA A hAG hA]
    exact hμA A hAG hA
  -- sign
  have hle := nonpos_of_convexOn_of_continuousOn_closure hd hGo hGb hGc hconv hcont hbd0
  have hneg := neg_of_le_volume_subdifferentialImage hd hGo hconv hle hlam
    fun A hAG hA => (hMAb A hAG hA).1
  -- strict convexity (`contactSet_eq_singleton_or_exposedPoints_eq_empty`)
  have hstrict : StrictConvexOn ℝ G h :=
    strictConvexOn_of_contact_dichotomy hGo hGb hGc hconv hcont hbd0 hneg
      fun x₀ hx₀ ℓ hℓle hℓeq => h410 hGo hGb hGc hlam hlamΛ hconv hMAb hx₀ ℓ hℓle hℓeq
  -- interior `C²` regularity (`exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure`, only the
  -- `ContDiffOn` conclusion)
  have hγ : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 := by
    constructor
    · norm_num
    · rw [one_div]; exact inv_lt_one_of_one_lt₀ (by norm_num)
  obtain ⟨C, hC⟩ := hcaf (d := d) (D := R) (K := K) hlam hlamΛ hγ one_pos
  have hC2 : ContDiffOn ℝ 2 h G :=
    (hC G h F hGo hGc hB1 hGR hstrict hcont hbd0 hF hFH hMA).1
  -- pointwise equation
  have hdet : ∀ x ∈ G, (hessianMatrix h x).det = F x :=
    (isMongeAmpereMeasure_withDensity_iff hGo hGc hconv hC2 hFc
      fun x hx => hlam.le.trans (hF x hx).1).1 hMA
  exact ⟨h, hconv, hstrict, hC2, hcont, hbd0, hneg, hdet, hMA⟩

/-! ### The auxiliary function `h_ε` -/

/-- `|h|^d ≤ K ⇒ |h| ≤ K^{1/d}`, in the form used for the bound on `h_ε`. -/
theorem abs_le_rpow_of_pow_le {x K : ℝ} {n : ℕ} (hn : n ≠ 0) (h : |x| ^ n ≤ K) :
    |x| ≤ K ^ ((1 : ℝ) / n) := by
  have hK : 0 ≤ K := (pow_nonneg (abs_nonneg x) n).trans h
  calc |x| = (|x| ^ n) ^ ((1 : ℝ) / n) := by
        rw [one_div, Real.pow_rpow_inv_natCast (abs_nonneg x) hn]
    _ ≤ K ^ ((1 : ℝ) / n) := Real.rpow_le_rpow (by positivity) h (by positivity)

set_option linter.unusedVariables false in
/-- **The auxiliary function `h_ε` of [Le] (4.24)–(4.27)** (`cg5#aux`), conditional on
`exists_abs_pow_le_volume_subdifferentialImage` (`h28`),
`existsUnique_dirichlet_isMongeAmpereMeasure` (`h213`),
`contactSet_eq_singleton_or_exposedPoints_eq_empty` (`h410`) and
`exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure` (`hcaf`), all verbatim. Hypothesis form: `B₁
⊆ G ⊆ B_R` open convex
(the normalized `S₄`), `u` convex `C²` on `G` with `|Du| ≤ M` on `G_{δ/2}`, density level
`κ > 0` ([Le]: `κ = 2ⁿΛ`). There is `C₁ = C₁(d, R, δ, M, κ) > 0` such that for `0 < ε ≤ 1` there
is `h` convex, strictly convex, `C²` on `G`, continuous on `Ḡ`, `h = 0` on `∂G`, with
`κε ≤ det D²h ≤ κ` in `G`, `det D²h = κ` on the bad set `H_ε = {x ∈ G_δ : ε tr D²u(x) ≥ 1}`,
`-C₁ ε^{1/d} ≤ h < 0` in `G` and `|Dh| ≤ C₁ ε^{1/d} / δ` on `G_δ`. -/
theorem exists_auxiliary_solution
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
    (hd : 1 ≤ d) {R δ M κ : ℝ} (hR : 0 < R) (hδ : 0 < δ) (hM : 0 ≤ M) (hκ : 0 < κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (G : Set E) (u : E → ℝ), IsOpen G → Convex ℝ G →
      ball (0 : E) 1 ⊆ G → G ⊆ ball 0 R → ConvexOn ℝ G u → ContDiffOn ℝ 2 u G →
      (∀ x, δ / 2 ≤ infDist x Gᶜ → ‖fderiv ℝ u x‖ ≤ M) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ h : E → ℝ, ConvexOn ℝ G h ∧ StrictConvexOn ℝ G h ∧ ContDiffOn ℝ 2 h G ∧
        ContinuousOn h (closure G) ∧ (∀ x ∈ frontier G, h x = 0) ∧
        (∀ x ∈ G, κ * ε ≤ (hessianMatrix h x).det ∧ (hessianMatrix h x).det ≤ κ) ∧
        (∀ x, δ ≤ infDist x Gᶜ → 1 ≤ ε * (hessianMatrix u x).trace →
          (hessianMatrix h x).det = κ) ∧
        (∀ x ∈ G, -(C₁ * ε ^ ((1 : ℝ) / d)) ≤ h x ∧ h x < 0) ∧
        (∀ x, δ ≤ infDist x Gᶜ → ‖fderiv ℝ h x‖ ≤ C₁ * ε ^ ((1 : ℝ) / d) / δ) := by
  obtain ⟨C_B, hCB0, hCB⟩ := exists_volume_badSet_le (d := d) (R := R) hδ hM
  obtain ⟨Cg, hCg⟩ := h28 hd
  set V := volume.real (ball (0 : E) R) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  set Cgeo := max Cg 0 * (2 * R) ^ (d - 1) * (2 * R) with hCgeo
  have hCgeo0 : 0 ≤ Cgeo := by positivity
  set K₀ := Cgeo * (κ * (V + C_B + 1)) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hdn : d ≠ 0 := by omega
  refine ⟨K₀ ^ ((1 : ℝ) / d) + 1, by positivity,
    fun G u hGo hGc hB1 hGR hu hu2 hDu ε hε hε1 => ?_⟩
  have hGb : Bornology.IsBounded G := isBounded_ball.subset hGR
  -- the bad set and the density
  set H := {x : E | δ ≤ infDist x Gᶜ ∧ 1 ≤ ε * (hessianMatrix u x).trace} with hH
  have hHc : IsCompact H := isCompact_badSet hGo hGb hu2 hδ ε
  have hHvol : volume.real H ≤ C_B * ε := hCB G u hGo hGR hu hu2 hDu ε hε
  obtain ⟨φ, -, hφb, hφH, ⟨U, hUG, hUc, hUvol, hφU⟩, hφH12⟩ :=
    exists_smooth_density hGb hδ hHc (fun x hx => hx.1) hε hε1
  obtain ⟨K, hK⟩ := hφH12 κ hκ.le
  have hF : ∀ x ∈ G, κ * ε ≤ κ * φ x ∧ κ * φ x ≤ κ := fun x _ =>
    ⟨mul_le_mul_of_nonneg_left (hφb x).1 hκ.le,
      (mul_le_mul_of_nonneg_left (hφb x).2 hκ.le).trans (by rw [mul_one])⟩
  obtain ⟨h, hconv, hstrict, hC2, hcont, hbd0, hneg, hdet, hMA⟩ :=
    exists_contDiffOn_dirichlet_of_holder h213 h410 hcaf hd hGo hGc hB1 hGR
      (mul_pos hκ hε) (by nlinarith) hF hK
  -- the Monge–Ampère mass `|∂h(G)| ≤ κ (V + C_B + 1) ε`
  have hUfin : volume U < ⊤ := (hGb.subset hUG).measure_lt_top
  have hmass : volume (subdifferentialImage G h G) ≤ ENNReal.ofReal (κ * (V + C_B + 1) * ε) := by
    rw [hMA G subset_rfl hGo.measurableSet, withDensity_apply _ hGo.measurableSet]
    have hpt : ∀ x, ENNReal.ofReal (κ * φ x) ≤
        ENNReal.ofReal (κ * ε) + U.indicator (fun _ => ENNReal.ofReal κ) x := by
      intro x
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, ← ENNReal.ofReal_add (by positivity) hκ.le]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [(hφb x).2, mul_pos hκ hε]
      · rw [indicator_of_notMem hx, add_zero, hφU x hx]
    calc ∫⁻ x in G, ENNReal.ofReal (κ * φ x)
        ≤ ∫⁻ x in G, (ENNReal.ofReal (κ * ε) + U.indicator (fun _ => ENNReal.ofReal κ) x) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (κ * ε) * volume G +
            ∫⁻ x in G, U.indicator (fun _ => ENNReal.ofReal κ) x := by
          rw [lintegral_add_left measurable_const, setLIntegral_const]
      _ ≤ ENNReal.ofReal (κ * ε) * ENNReal.ofReal V + ENNReal.ofReal κ * volume U := by
          gcongr
          · rw [hV, ofReal_measureReal measure_ball_lt_top.ne]
            exact measure_mono hGR
          · refine (setLIntegral_le_lintegral _ _).trans ?_
            rw [lintegral_indicator_const hUc.measurableSet]
      _ ≤ ENNReal.ofReal (κ * ε) * ENNReal.ofReal V +
            ENNReal.ofReal κ * ENNReal.ofReal (C_B * ε + ε) := by
          gcongr
          rw [← ofReal_measureReal hUfin.ne]
          exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (κ * (V + C_B + 1) * ε) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hκ.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  -- `|h| ≤ K₀^{1/d} ε^{1/d}`
  have hbound : ∀ x ∈ G, |h x| ≤ K₀ ^ ((1 : ℝ) / d) * ε ^ ((1 : ℝ) / d) := by
    intro x hx
    have h1 := hCg G h hGo hGb hGc hconv hcont hbd0 x hx
    have hdiam : diam G ≤ 2 * R := (diam_mono hGR isBounded_ball).trans (diam_ball hR.le)
    have hdist : infDist x (frontier G) ≤ 2 * R := by
      have := nontrivial_euclideanSpace hd
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      obtain ⟨a, -, hpa⟩ := exists_pos_add_smul_mem_frontier hGo hGb hx hv
      refine (infDist_le_dist_of_mem hpa).trans ?_
      have hp : x + a • v ∈ closedBall (0 : E) R :=
        (closure_mono hGR).trans closure_ball_subset_closedBall (frontier_subset_closure hpa)
      have hx' : x ∈ closedBall (0 : E) R := ball_subset_closedBall (hGR hx)
      rw [mem_closedBall_zero_iff] at hp hx'
      rw [dist_eq_norm]
      linarith [norm_sub_le x (x + a • v)]
    have hgeo : Cg * diam G ^ (d - 1) * infDist x (frontier G) ≤ Cgeo := by
      have hd0 : 0 ≤ infDist x (frontier G) := infDist_nonneg
      have hD1 : diam G ^ (d - 1) ≤ (2 * R) ^ (d - 1) := pow_le_pow_left₀ diam_nonneg hdiam _
      calc Cg * diam G ^ (d - 1) * infDist x (frontier G)
          ≤ max Cg 0 * diam G ^ (d - 1) * infDist x (frontier G) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg diam_nonneg _)) hd0
        _ ≤ Cgeo :=
            mul_le_mul (mul_le_mul_of_nonneg_left hD1 (le_max_right _ _)) hdist hd0
              (by positivity)
    have h2 : ENNReal.ofReal (|h x| ^ d) ≤ ENNReal.ofReal (K₀ * ε) := by
      refine h1.trans ?_
      calc ENNReal.ofReal (Cg * diam G ^ (d - 1) * infDist x (frontier G)) *
            volume (subdifferentialImage G h G)
          ≤ ENNReal.ofReal Cgeo * ENNReal.ofReal (κ * (V + C_B + 1) * ε) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hgeo) hmass
        _ = ENNReal.ofReal (K₀ * ε) := by
            rw [← ENNReal.ofReal_mul hCgeo0, hK₀]
            congr 1
            ring
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    calc |h x| ≤ (K₀ * ε) ^ ((1 : ℝ) / d) := abs_le_rpow_of_pow_le hdn h3
      _ = K₀ ^ ((1 : ℝ) / d) * ε ^ ((1 : ℝ) / d) := Real.mul_rpow hK₀0 hε.le
  have hεd : 0 ≤ ε ^ ((1 : ℝ) / d) := by positivity
  have hlow : ∀ x ∈ G, -((K₀ ^ ((1 : ℝ) / d) + 1) * ε ^ ((1 : ℝ) / d)) ≤ h x := by
    intro x hx
    have := neg_abs_le (h x)
    have := hbound x hx
    nlinarith
  refine ⟨h, hconv, hstrict, hC2, hcont, hbd0, fun x hx => ?_, fun x hxδ hx1 => ?_,
    fun x hx => ⟨hlow x hx, hneg x hx⟩, fun x hxδ => ?_⟩
  · rw [hdet x hx]; exact hF x hx
  · have hxG : x ∈ G := mem_of_le_infDist_compl hδ hxδ
    rw [hdet x hxG, hφH x ⟨hxδ, hx1⟩, mul_one]
  · -- gradient bound ([Le] Lemma 2.6)
    have hxG : x ∈ G := mem_of_le_infDist_compl hδ hxδ
    have hdiff : DifferentiableAt ℝ h x :=
      (hC2.differentiableOn (by norm_num)).differentiableAt (hGo.mem_nhds hxG)
    have hg := SectionGeometry.norm_fderiv_mul_infDist_le_of_convexOn hconv hxG hdiff (M := 0)
      fun z hz => (hneg z hz).le
    have hl := hlow x hxG
    rw [le_div_iff₀ hδ]
    calc ‖fderiv ℝ h x‖ * δ ≤ ‖fderiv ℝ h x‖ * infDist x Gᶜ :=
          mul_le_mul_of_nonneg_left hxδ (norm_nonneg _)
      _ ≤ 0 - h x := hg
      _ ≤ _ := by linarith

end MongeAmpere.LinearizedHarnack

end
