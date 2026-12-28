/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.InteriorC2Alpha.NearParaboloidClass
public import MongeAmpere.Section.NearUnitDensity.ShapeAtMinimum
public import MongeAmpere.Statements.InteriorW2p.DetHessianGEFun
public import MongeAmpere.Statements.InteriorW2p.DetHessianLEFun
import MongeAmpere.Basic.Hessian
import MongeAmpere.Viscosity.Basic
import MongeAmpere.Viscosity.ConstantBounds
import MongeAmpere.Viscosity.VariableDensity
import MongeAmpere.Viscosity.ClassicalSolution
import MongeAmpere.W2p.ContactSet.ModelComparison
import MongeAmpere.InteriorC2Alpha.RescaledNearParaboloid
import MongeAmpere.InteriorC2Alpha.FirstNormalization
import MongeAmpere.W2p.SectionLocalization

/-!
# Theorem 2, Step 2: the second normalization

Step 2 (`w2p:thm2:step2`) of the proof of Theorem 2 (`w2p:thm:2`): let `(Ω̃, ũ)` satisfy `(H_ε)`
with minimum point `y₀`, solve `det D²ũ = f̃` with `|f̃ - 1| ≤ ε`, let `M̃ = D²w_{Ω̃}(y₀)` (so
`4cI ≤ M̃ ≤ C₁I`, Lemma 7(i)) and `S = M̃^{-1/2}`. With `u₀(y) = μ⁻¹[ũ(y₀ + μ^{1/2} S y) - ũ(y₀)]`
and `Ω₀ = {u₀ < 1}`, Lemma 7(ii) gives `B_{√(2(1-σ))} ⊆ Ω₀ ⊆ B_{√(2(1+σ))}`; Lemma 4A then gives
`|u₀ - P| ≤ σ + 2ε` and `(Ω₀, u₀) ∈ 𝒩(δ, 1/2)`.

Route: the source compares `1 + w_{Ω₀}` with `P` by Lemma 4A and then `u₀ - 1` with `w_{Ω₀}` by
Lemma 4(d). Here Lemma 4A is applied directly to `u₀` and the two paraboloids
`(1 ± ε)^{1/n}(P - 1 ∓ σ) + 1`, which gives the same bound without the model solution of `Ω₀`.
-/

public section

namespace MongeAmpere

open Set Metric Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

private theorem det_refl_one :
    ((ContinuousLinearEquiv.refl ℝ (E n) : (E n) ≃L[ℝ] (E n)) : (E n) →L[ℝ] (E n)).det = 1 :=
  LinearMap.det_id

/-- Translation of (S1): `z ↦ u(y₀ + z)` solves `det D² ≥ f(y₀ + ·)` on `U - y₀`. -/
theorem detHessianGEFun_translate {U : Set (E n)} {u f : (E n) → ℝ}
    (h : MongeAmpere.DetHessianGEFun U u f) (y₀ : E n) :
    MongeAmpere.DetHessianGEFun ((fun x => (ContinuousLinearEquiv.refl ℝ (E n)) x + -y₀) '' U)
      (fun z => u (y₀ + z)) (fun z => f (y₀ + z)) := by
  have key := detHessianGEFun_affine_image h (ContinuousLinearEquiv.refl ℝ (E n)) (-y₀) 0 0
    one_pos
  rw [det_refl_one] at key
  convert key using 2 with z z <;> simp [add_comm]

/-- Translation of (S2): `z ↦ u(y₀ + z)` solves `det D² ≤ f(y₀ + ·)` on `U - y₀`. -/
theorem detHessianLEFun_translate {U : Set (E n)} {u f : (E n) → ℝ}
    (h : MongeAmpere.DetHessianLEFun U u f) (y₀ : E n) :
    MongeAmpere.DetHessianLEFun ((fun x => (ContinuousLinearEquiv.refl ℝ (E n)) x + -y₀) '' U)
      (fun z => u (y₀ + z)) (fun z => f (y₀ + z)) := by
  have key := detHessianLEFun_affine_image h (ContinuousLinearEquiv.refl ℝ (E n)) (-y₀) 0 0
    one_pos
  rw [det_refl_one] at key
  convert key using 2 with z z <;> simp [add_comm]

/-- The rescaled function `u₀(y) = μ⁻¹[ũ(y₀ + μ^{1/2} S y) - a]` solves
`det D²u₀ ⋚ f̃(y₀ + μ^{1/2} S y)` where `ũ` solves `det D²ũ ⋚ f̃` (Lemma A(b), with `S M S = I`,
`det M = 1`). -/
theorem thm2_visc {μ a : ℝ} {U V : Set (E n)} {u f : (E n) → ℝ} {y₀ : E n}
    {M S : (E n) →L[ℝ] (E n)} (hμ0 : 0 < μ) (hdetM : M.det = 1)
    (hS : ∀ v w, ⟪S v, w⟫_ℝ = ⟪v, S w⟫_ℝ) (hSMS : S * M * S = 1) (hVo : IsOpen V)
    (hV : ∀ y ∈ V, y₀ + Real.sqrt μ • S y ∈ U) (hge : MongeAmpere.DetHessianGEFun U u f)
    (hle : MongeAmpere.DetHessianLEFun U u f) :
    MongeAmpere.DetHessianGEFun V (fun y => μ⁻¹ * (u (y₀ + Real.sqrt μ • S y) - a))
        (fun y => f (y₀ + Real.sqrt μ • S y)) ∧
      MongeAmpere.DetHessianLEFun V (fun y => μ⁻¹ * (u (y₀ + Real.sqrt μ • S y) - a))
        (fun y => f (y₀ + Real.sqrt μ • S y)) := by
  have key := lemTprime_visc (u := fun z => u (y₀ + z)) (a := a) (b := 0) hμ0 hdetM hS hSMS hVo
    (Ω := (fun x => (ContinuousLinearEquiv.refl ℝ (E n)) x + -y₀) '' U)
    (fun y hy => ⟨y₀ + Real.sqrt μ • S y, hV y hy, by simp⟩)
  have e : (fun y => μ⁻¹ * ((fun z => u (y₀ + z)) (Real.sqrt μ • S y) - a -
      Real.sqrt μ * ⟪(0 : E n), S y⟫_ℝ)) = fun y => μ⁻¹ * (u (y₀ + Real.sqrt μ • S y) - a) := by
    funext y; simp
  rw [e] at key
  exact ⟨key.1 _ (detHessianGEFun_translate hge y₀), key.2 _ (detHessianLEFun_translate hle y₀)⟩

/-- Convexity is preserved by `y ↦ c (u(y₀ + L y) - a)` (`c ≥ 0`, `L` linear). -/
theorem convexOn_comp_affine' {U : Set (E n)} {u : (E n) → ℝ} (hu : ConvexOn ℝ U u) (y₀ : E n)
    (L : (E n) →L[ℝ] (E n)) {c : ℝ} (hc : 0 ≤ c) (a : ℝ) :
    ConvexOn ℝ {y | y₀ + L y ∈ U} (fun y => c * (u (y₀ + L y) - a)) := by
  have hT : ∀ (y z : E n) (s t : ℝ), s + t = 1 → y₀ + L (s • y + t • z) =
      s • (y₀ + L y) + t • (y₀ + L z) := fun y z s t hst => by
    have hs : s = 1 - t := by linarith
    simp only [map_add, map_smul, hs]
    module
  refine ⟨fun y hy z hz s t hs ht hst => ?_, fun y hy z hz s t hs ht hst => ?_⟩
  · change y₀ + L (s • y + t • z) ∈ U
    rw [hT y z s t hst]
    exact hu.1 hy hz hs ht hst
  · have h1 := hu.2 hy hz hs ht hst
    simp only [smul_eq_mul] at h1 ⊢
    rw [hT y z s t hst]
    have ha : a = s * a + t * a := by rw [← add_mul, hst, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 hc]

/-- **Theorem 2, Step 2** (`w2p:thm2:step2`). Let `C_P` satisfy the conclusion of Lemma M, let
`(Ω̃, ũ)` satisfy `(H_ε)` with minimum point `y₀ ∈ Ω̃` over `closure Ω̃`, `ũ` a viscosity solution
of `det D²ũ = f̃` in `Ω̃` with `|f̃ - 1| ≤ ε` there; let `0 < μ ≤ μ₇`,
`θ = C₇(μ^{1/2} + (ε/μ)^{1/2}) ≤ σ ≤ 1/64` and `σ + 2ε ≤ δ ≤ 1/4`. Then there are a symmetric
`S` (`S = M̃^{-1/2}`, `M̃ = D²w_{Ω̃}(y₀)`, with `4cI ≤ M̃ ≤ C₁I`) with
`|S y| ≤ |y| / (2c^{1/2})` and `|y| ≤ C₁^{1/2} |S y|`, and an open `Ω₀` with
`y₀ + μ^{1/2} S y ∈ Ω̃` for `y ∈ Ω₀`, such that `u₀(y) = μ⁻¹[ũ(y₀ + μ^{1/2} S y) - ũ(y₀)]`
satisfies `(Ω₀, u₀) ∈ 𝒩(δ, 1/2)` and solves `det D²u₀ = f̃(y₀ + μ^{1/2} S ·)` in `Ω₀`.
Graph dependencies: `w2p:thm2:step1`, `w2p:lem:7.i`, `w2p:lem:7.ii`, `w2p:lem:A.b`,
`w2p:lem:4A`, `w2p:def:N`, `w2p:lem:A.d`. -/
theorem second_normalization (hn : 2 ≤ n) {CP : ℝ → ℝ} (hCP : IsModelFamily CP n) {Ω : Set (E n)}
    {u f : (E n) → ℝ} {ε μ σ δ : ℝ} (hH : NearUnitSolution Ω u ε) {y₀ : E n} (hy₀ : y₀ ∈ Ω)
    (hmin : ∀ y ∈ closure Ω, u y₀ ≤ u y) (hge : MongeAmpere.DetHessianGEFun Ω u f)
    (hle : MongeAmpere.DetHessianLEFun Ω u f) (hf : ∀ y ∈ Ω, |f y - 1| ≤ ε) (hμ : 0 < μ)
    (hμ₇ : μ ≤ lem7μ CP n) (hθ : lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ)) ≤ σ)
    (hσ : σ ≤ 1 / 64) (hδ : σ + 2 * ε ≤ δ) (hδ4 : δ ≤ 1 / 4) :
    ∃ (S : (E n) →L[ℝ] (E n)) (Ω₀ : Set (E n)), (∀ v w, ⟪S v, w⟫_ℝ = ⟪v, S w⟫_ℝ) ∧
      (∀ y, ‖S y‖ ≤ ‖y‖ / (2 * Real.sqrt (sectC CP n))) ∧
      (∀ y, ‖y‖ ≤ Real.sqrt (sectC₁ CP n) * ‖S y‖) ∧
      (∀ y ∈ Ω₀, y₀ + Real.sqrt μ • S y ∈ Ω) ∧
      IsNearParaboloid δ (1 / 2) Ω₀ (fun y => μ⁻¹ * (u (y₀ + Real.sqrt μ • S y) - u y₀)) ∧
      MongeAmpere.DetHessianGEFun Ω₀ (fun y => μ⁻¹ * (u (y₀ + Real.sqrt μ • S y) - u y₀))
        (fun y => f (y₀ + Real.sqrt μ • S y)) ∧
      MongeAmpere.DetHessianLEFun Ω₀ (fun y => μ⁻¹ * (u (y₀ + Real.sqrt μ • S y) - u y₀))
        (fun y => f (y₀ + Real.sqrt μ • S y)) := by
  have : NeZero n := ⟨by omega⟩
  have hε0 := hH.eps_pos
  have hε2 := hH.eps_le
  have hc0 := hCP.c_pos
  have hC₁ := hCP.one_le_C₁
  obtain ⟨⟨w, hw⟩, -⟩ := hCP.2 Ω hH.isOpen hH.convex hH.ball_subset hH.subset_ball
  set M := fderiv ℝ (gradient w) y₀ with hMdef
  obtain ⟨hdetM, hMb, -⟩ := model_hessian_at_minimum_bounds hn hCP hH hw hy₀ hmin
  rw [← hMdef] at hdetM hMb
  have hMs : ∀ v v', ⟪M v, v'⟫_ℝ = ⟪v, M v'⟫_ℝ := fun v v' =>
    hessian_inner_symm (hw.2.1.contDiffAt (hH.isOpen.mem_nhds hy₀) |>.of_le (by norm_num)) v v'
  obtain ⟨S, hS, -, hSMS⟩ := exists_invSqrt hMs fun v hv => by
    have := (hMb v).1
    have : 0 < ‖v‖ := norm_pos_iff.2 hv
    nlinarith [mul_pos hc0 (pow_pos this 2)]
  obtain ⟨-, -, hMS⟩ := lemTprime_SMS hS hSMS
  set θ := lem7C CP n * (Real.sqrt μ + Real.sqrt (ε / μ)) with hθdef
  have hθ0 : 0 ≤ θ := by
    have : 0 ≤ lem7C CP n := le_trans (by positivity) hCP.sq_le_lem7C
    positivity
  obtain ⟨hin7, hout7, hcl7, hball7⟩ := section_ellipsoid_inclusions hn hCP hH hw hy₀ hmin hμ hμ₇
    (by linarith)
  have hgrad : gradient u y₀ = 0 := (hH.min_point hn hy₀ hmin).1
  -- the rescaling
  set r := Real.sqrt μ with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hμ
  have hrr : r * r = μ := Real.mul_self_sqrt hμ.le
  set Φ : (E n) → (E n) := fun y => y₀ + r • S y with hΦ
  have hΦc : Continuous Φ := by fun_prop
  set u₀ : (E n) → ℝ := fun y => μ⁻¹ * (u (y₀ + r • S y) - u y₀) with hu₀
  set D : Set (E n) := {y | y₀ + (r • S) y ∈ Ω} with hD
  have hDo : IsOpen D := hH.isOpen.preimage (by fun_prop)
  have hQ : ∀ y, 1 / 2 * ⟪M (Φ y - y₀), Φ y - y₀⟫_ℝ = μ * (‖y‖ ^ 2 / 2) := fun y => by
    simp only [hΦ, add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right,
      hMS, ← hrr]
    ring
  have hsec : ∀ y, Φ y ∈ sectionAt Ω u y₀ μ ↔ y ∈ D ∧ u₀ y < 1 := fun y => by
    simp only [sectionAt, hgrad, inner_zero_left, add_zero, mem_ofPred_eq, hD, hu₀, hΦ]
    rw [inv_mul_lt_iff₀ hμ]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
  set Ω₀ : Set (E n) := sectionOf D u₀ 0 1 with hΩ₀
  have hmemΩ₀ : ∀ y, y ∈ Ω₀ ↔ Φ y ∈ sectionAt Ω u y₀ μ := fun y => by
    rw [hsec]; simp [hΩ₀, sectionOf]
  -- the two inclusions of Lemma 7 (ii)
  have hin : ∀ y, ‖y‖ ^ 2 / 2 < 1 - θ → y ∈ Ω₀ := fun y hy => by
    obtain ⟨x, hx, hxe⟩ := hin7 (show 1 / 2 * ⟪M (Φ y - y₀), Φ y - y₀⟫_ℝ < (1 - θ) * μ by
      rw [hQ]; nlinarith)
    have : x = Φ y := by
      have := congrArg (· + y₀) hxe; simpa using this
    rw [hmemΩ₀, ← this]; exact hx
  have hout : ∀ y ∈ Ω₀, ‖y‖ ^ 2 / 2 < 1 + θ := fun y hy => by
    have := hout7 ⟨Φ y, (hmemΩ₀ y).1 hy, rfl⟩
    rw [mem_ofPred_eq, ← hMdef, ← hθdef, hQ] at this
    nlinarith
  -- convexity and continuity
  have hu₀cv : ConvexOn ℝ D u₀ := convexOn_comp_affine' hH.convexOn y₀ (r • S)
    (inv_pos.2 hμ).le (u y₀)
  have hucΩ : ContinuousOn u Ω := hH.cont.mono subset_closure
  have hclΩ₀ : closure Ω₀ ⊆ Φ ⁻¹' closure (sectionAt Ω u y₀ μ) :=
    closure_minimal (fun y hy => subset_closure ((hmemΩ₀ y).1 hy))
      (isClosed_closure.preimage hΦc)
  have hclD : closure Ω₀ ⊆ D := fun y hy => hball7 (hcl7 (hclΩ₀ hy))
  have hu₀c : ContinuousOn u₀ D := by
    refine continuousOn_const.mul ((hucΩ.comp hΦc.continuousOn fun y hy => hy).sub
      continuousOn_const)
  have hΩ₀o : IsOpen Ω₀ := isOpen_sectionOf hDo hu₀cv 0 1
  have hΩ₀D : Ω₀ ⊆ D := sep_subset _ _
  have hΩ₀c : Convex ℝ Ω₀ := by
    have := hu₀cv.convex_lt 1
    convert this using 1
    ext y; simp [hΩ₀, sectionOf]
  have hfr : ∀ y ∈ frontier Ω₀, u₀ y = 1 := fun y hy => by
    have := eq_of_mem_frontier_sectionOf hDo hu₀cv hclD hy
    simpa using this
  have hΩ₀b : Ω₀ ⊆ ball 0 2 := fun y hy => by
    have := hout y hy
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg y]
  -- the equation
  have hVΦ : ∀ y ∈ Ω₀, y₀ + Real.sqrt μ • S y ∈ Ω := fun y hy => by
    have := hΩ₀D hy
    simpa [hD] using this
  have key := thm2_visc (a := u y₀) hμ hdetM hS hSMS hΩ₀o hVΦ hge hle
  have hge₀ : MongeAmpere.DetHessianGEFun Ω₀ u₀ (fun y => f (y₀ + r • S y)) := key.1
  have hle₀ : MongeAmpere.DetHessianLEFun Ω₀ u₀ (fun y => f (y₀ + r • S y)) := key.2
  have hfb : ∀ y ∈ Ω₀, 1 - ε ≤ f (y₀ + r • S y) ∧ f (y₀ + r • S y) ≤ 1 + ε := fun y hy => by
    have := hf _ (hVΦ y hy)
    constructor <;> linarith [(abs_le.1 this).1, (abs_le.1 this).2]
  have hGE : DetHessianGE Ω₀ u₀ (1 - ε) := detHessianGE_of_detHessianGEFun hge₀ fun y hy =>
    (hfb y hy).1
  have hLE : DetHessianLE Ω₀ u₀ (1 + ε) := detHessianLE_of_detHessianLEFun hle₀ fun y hy =>
    (hfb y hy).2
  -- `|u₀ - P| ≤ σ + 2ε` by Lemma 4A with two paraboloids
  obtain ⟨hk1, hk2, hk3, hk4⟩ := rpow_one_div_bounds hε0.le (by linarith) (by omega : 1 ≤ n)
  have hu₀cl : ContinuousOn u₀ (closure Ω₀) := hu₀c.mono hclD
  have hbdry : ∀ y ∈ frontier Ω₀, 1 - σ ≤ ‖y‖ ^ 2 / 2 ∧ ‖y‖ ^ 2 / 2 ≤ 1 + σ := fun y hy => by
    constructor
    · by_contra hlt
      have := hin y (by push Not at hlt; linarith)
      exact hy.2 (by rw [hΩ₀o.interior_eq]; exact this)
    · have hcl : IsClosed {y : E n | ‖y‖ ^ 2 / 2 ≤ 1 + θ} :=
        isClosed_le (by fun_prop) continuous_const
      have := closure_minimal (fun z hz => (hout z hz).le) hcl (frontier_subset_closure hy)
      exact le_trans this (by linarith)
  set k := (1 + ε) ^ (1 / (n : ℝ)) with hk
  set k' := (1 - ε) ^ (1 / (n : ℝ)) with hk'
  have hkn : k ^ n = 1 + ε := by rw [hk, one_div]; exact thm2_rpow_inv_pow (by linarith) n
  have hkn' : k' ^ n = 1 - ε := by rw [hk', one_div]; exact thm2_rpow_inv_pow (by linarith) n
  obtain ⟨hq2, hqd, hqc⟩ := thm2_paraboloid_facts (n := n) (by linarith : 0 < k) 0
    (1 - k * (1 + σ))
  obtain ⟨hq2', hqd', -⟩ := thm2_paraboloid_facts (n := n) (by linarith : 0 < k') 0
    (1 - k' * (1 - σ))
  have hlow := le_of_detHessianLE_of_det_ge (Lam := 1 + ε)
      (by linarith) hΩ₀o (isBounded_ball.subset hΩ₀b) hu₀cl
    hLE hq2.continuous.continuousOn hq2.contDiffOn (hqc.subset (subset_univ _) hΩ₀c)
    (fun y _ => by rw [hqd, hkn]) (fun y hy => by
      rw [hfr y hy, sub_zero, inner_zero_left, add_zero]
      have := (hbdry y hy).2
      nlinarith)
  have hup := le_of_detHessianGE_of_le_det (lam := 1 - ε)
      (by linarith) hΩ₀o (isBounded_ball.subset hΩ₀b) hu₀cl
    hGE hq2'.continuous.continuousOn hq2'.contDiffOn (fun y _ => by rw [hqd', hkn'])
    (fun y hy => by
      rw [hfr y hy, sub_zero, inner_zero_left, add_zero]
      have := (hbdry y hy).1
      nlinarith)
  have hP : ∀ y ∈ Ω₀, |u₀ y - ‖y‖ ^ 2 / 2| ≤ δ := fun y hy => by
    have h1 := hlow y hy
    have h2 := hup y hy
    simp only [sub_zero, inner_zero_left, add_zero] at h1 h2
    have hy1 := hout y hy
    have hy0 : 0 ≤ ‖y‖ ^ 2 / 2 := by positivity
    rw [abs_le]
    constructor <;> nlinarith
  have hPcl : ∀ y ∈ closure Ω₀, |u₀ y - ‖y‖ ^ 2 / 2| ≤ δ := fun y hy => by
    rw [closure_eq_self_union_frontier] at hy
    rcases hy with hy' | hy'
    · exact hP y hy'
    · rw [hfr y hy']
      have := hbdry y hy'
      rw [abs_le]; constructor <;> linarith [hθ0]
  have h0 : (0 : E n) ∈ Ω₀ := hin 0 (by simp; linarith)
  have hδ0 : 0 < δ := by linarith [hθ0]
  have hGE' : DetHessianGE Ω₀ u₀ (1 - 1 / 2) := hGE.mono_const (by linarith)
  have hLE' : DetHessianLE Ω₀ u₀ (1 + 1 / 2) := hLE.mono_const (by linarith)
  have hN : IsNearParaboloid δ (1 / 2) Ω₀ u₀ :=
    ⟨hn, hδ0, hδ4, by norm_num, le_rfl, hΩ₀o, hΩ₀c, isBounded_ball.subset hΩ₀b, h0, hu₀cl,
      hu₀cv.subset hΩ₀D hΩ₀c, hfr, hGE', hLE', hPcl⟩
  refine ⟨S, Ω₀, hS, fun y => ?_, fun y => ?_, hVΦ, hN, hge₀, hle₀⟩
  · -- `4c |S y|² ≤ |y|²`
    have h1 := (hMb (S y)).1
    rw [hMS] at h1
    have hsc : 0 < Real.sqrt (sectC CP n) := Real.sqrt_pos.2 hc0
    rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt (sectC CP n) ^ 2 = sectC CP n := Real.sq_sqrt hc0.le
    have : (‖S y‖ * (2 * Real.sqrt (sectC CP n))) ^ 2 ≤ ‖y‖ ^ 2 := by
      rw [mul_pow, mul_pow, hsq]; linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 this
  · -- `|y|² ≤ C₁ |S y|²`
    have h1 := (hMb (S y)).2
    rw [hMS] at h1
    have hsq : Real.sqrt (sectC₁ CP n) ^ 2 = sectC₁ CP n := Real.sq_sqrt (by linarith)
    have : ‖y‖ ^ 2 ≤ (Real.sqrt (sectC₁ CP n) * ‖S y‖) ^ 2 := by rw [mul_pow, hsq]; exact h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this

end MongeAmpere

end
