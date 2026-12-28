/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Global.DeepInteriorEstimate
public import MongeAmpere.Boundary.Global.QuadraticForms
public import Mathlib.Analysis.Convex.Continuous

/-!
# Uniform `C^{2,α}` bounds near a quadratic (perturbative interior estimate)

Non-perturbative step of the perturbative interior estimate ([S] Rem 7.7; Caffarelli [C2]).
`exists_uniform_C2alpha`: if `u` is convex and `C²` in `B₁`, `det D²u = f`,
`|f - det A| ≤ ε`, `[f]_α ≤ ε` and `|u - ⟪A x, x⟫/2| ≤ ε` in `B₁`, with `A` symmetric,
`A ≥ 0`, `‖A‖ ≤ Λ`, `det A ≥ λ`, and `ε ≤ ε₁(λ, Λ, d, α)`, then `‖D²u‖ ≤ C₀` on `B_{3/4}` and
`‖D²u(x) - D²u(x')‖ ≤ C₀ ‖x - x'‖^α` for `x, x' ∈ B_{3/4}`, `‖x - x'‖ < r₀`, with `C₀, r₀`
depending only on `λ, Λ, d, α`.

Proof: the deep-interior estimate `exists_deep_interior_holder` (Caffarelli's interior
`C^{2,α}` estimate on sections) on `Ω = B_{7/8}` at depth `1/16`. Its hypotheses:
* `u` is bounded by `M = Λ'/2 + 1` on `B₁` (`Λ' = max Λ 1`), hence `32 M`-Lipschitz on
  `B_{15/16} ⊇ Ω̄` (`ConvexOn.lipschitzOnWith_of_abs_le`);
* separation: for `y` at depth `≥ 1/16` and `z ∈ ∂Ω`, with `m = (y + z)/2`, `h = (z - y)/2`,
  the tangent plane at `y` gives `Du(y)(z - y) ≤ 2 (u(m) - u(y))`, so
  `u(z) - u(y) - Du(y)(z - y) ≥ u(m + h) + u(m - h) - 2 u(m) ≥ ⟪A h, h⟫ - 4ε ≥ μ/1024 - 4ε`,
  `μ = λ / Λ'^{d-1}` the lower eigenvalue bound of `A` (`le_inner_of_det`);
* `λ/2 ≤ f` and `‖f‖_{C^{0,α}(Ω)} ≤ Λ'^d + 1` (`det A ≤ Λ'^d`, `det_le_pow`).
-/

public section

open Set Metric
open scoped NNReal RealInnerProductSpace

namespace MongeAmpere.GlobalRegularity

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- A symmetric `A ≥ 0` with `‖A‖ ≤ Λ` has `det A ≤ Λ^d` (each eigenvalue lies in `[0, Λ]`). -/
theorem det_le_pow {A : (E d) →L[ℝ] E d} (hAs : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫)
    (hpos : ∀ v, 0 ≤ ⟪A v, v⟫) {Λ : ℝ} (hAΛ : ‖A‖ ≤ Λ) : A.det ≤ Λ ^ d := by
  have hT : (A : (E d) →ₗ[ℝ] E d).IsSymmetric := fun v w => hAs v w
  have hn : Module.finrank ℝ (E d) = d := finrank_euclideanSpace_fin
  set b := hT.eigenvectorBasis hn with hbdef
  set μ := hT.eigenvalues hn with hμdef
  have hAb : ∀ i, A (b i) = μ i • b i := fun i => by
    have := hT.apply_eigenvectorBasis hn i
    rwa [RCLike.ofReal_real_eq_id, id] at this
  have hμ : ∀ i, μ i = ⟪A (b i), b i⟫ := fun i => by
    rw [hAb i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i]
    ring
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => (hμ i).symm ▸ hpos (b i)
  have hμΛ : ∀ i, μ i ≤ Λ := fun i => by
    rw [hμ i]
    refine (real_inner_le_norm _ _).trans ?_
    rw [b.orthonormal.1 i, mul_one]
    exact (A.le_opNorm (b i)).trans (by rw [b.orthonormal.1 i, mul_one]; exact hAΛ)
  have hprod : ∏ i, μ i ≤ Λ ^ d := by
    calc ∏ i, μ i ≤ ∏ _i : Fin d, Λ :=
          Finset.prod_le_prod₀ (fun i _ => hμ0 i) (fun i _ => hμΛ i)
      _ = Λ ^ d := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have := hT.det_eq_prod_eigenvalues hn
  rw [ContinuousLinearMap.det, this]
  simpa using hprod

/-- Second differences of `x ↦ ⟪A x, x⟫/2`. -/
theorem quad_add_add_sub (A : (E d) →L[ℝ] E d) (m h : E d) :
    ⟪A (m + h), m + h⟫ / 2 + ⟪A (m - h), m - h⟫ / 2 - 2 * (⟪A m, m⟫ / 2) = ⟪A h, h⟫ := by
  simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  ring

/-- `|⟪A x, x⟫| ≤ ‖A‖ ‖x‖²`. -/
theorem abs_inner_self_le {A : (E d) →L[ℝ] E d} {Λ : ℝ} (hA : ‖A‖ ≤ Λ) (x : E d) :
    |⟪A x, x⟫| ≤ Λ * ‖x‖ ^ 2 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc ‖A x‖ * ‖x‖ ≤ ‖A‖ * ‖x‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg _)
    _ ≤ Λ * ‖x‖ * ‖x‖ := by gcongr
    _ = Λ * ‖x‖ ^ 2 := by ring

/-- **Uniform `C^{2,α}` bounds near a quadratic** (non-perturbative step of [S] Rem 7.7). -/
theorem exists_uniform_C2alpha (hd : 2 ≤ d) {α : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {lam Λ : ℝ} (hlam : 0 < lam) :
    ∃ ε₁ C₀ r₀ : ℝ, 0 < ε₁ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧
      ∀ (ε : ℝ) (A : (E d) →L[ℝ] E d) (u f : (E d) → ℝ), 0 ≤ ε → ε ≤ ε₁ →
        (∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) → (∀ v, 0 ≤ ⟪A v, v⟫) → ‖A‖ ≤ Λ → lam ≤ A.det →
        ConvexOn ℝ (ball (0 : E d) 1) u → ContDiffOn ℝ 2 u (ball (0 : E d) 1) →
        (∀ x ∈ ball (0 : E d) 1, (hessianMatrix u x).det = f x) →
        (∀ x ∈ ball (0 : E d) 1, |f x - A.det| ≤ ε) →
        (∀ x ∈ ball (0 : E d) 1, ∀ x' ∈ ball (0 : E d) 1,
          |f x - f x'| ≤ ε * ‖x - x'‖ ^ (α : ℝ)) →
        (∀ x ∈ ball (0 : E d) 1, |u x - ⟪A x, x⟫ / 2| ≤ ε) →
        ∀ x ∈ ball (0 : E d) (3 / 4), ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C₀ ∧
          ∀ x' ∈ ball (0 : E d) (3 / 4), ‖x - x'‖ < r₀ →
            ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) x'‖ ≤
              C₀ * ‖x - x'‖ ^ (α : ℝ) := by
  set Λ' := max Λ 1 with hΛ'
  have hΛ'1 : 1 ≤ Λ' := le_max_right _ _
  have hΛ'0 : 0 < Λ' := by linarith
  set μ := lam / Λ' ^ (d - 1) with hμdef
  have hμ : 0 < μ := div_pos hlam (pow_pos hΛ'0 _)
  set M := Λ' / 2 + 1 with hMdef
  have hM : 0 < M := by positivity
  set L := 2 * M / (1 / 16) with hLdef
  have hL : 0 ≤ L := by positivity
  set κ := μ / 2048 with hκdef
  have hκ : 0 < κ := by positivity
  set K : ℝ≥0 := (Λ' ^ d + 1).toNNReal with hKdef
  have hKr : (K : ℝ) = Λ' ^ d + 1 := Real.coe_toNNReal _ (by positivity)
  set Ω : Set (E d) := ball 0 (7 / 8) with hΩdef
  have h0Ω : (0 : E d) ∈ Ω := mem_ball_self (by norm_num)
  obtain ⟨C, r₀, hr₀, hC, H⟩ := exists_deep_interior_holder hd hα (Ω := Ω) isOpen_ball
    (convex_ball _ _) isBounded_ball ⟨0, h0Ω⟩ (lam := lam / 2) (L := L) (half_pos hlam)
    (δ := 1 / 16) (by norm_num) hκ K
  refine ⟨min (min (lam / 2) 1) (μ / 8192), C, r₀, by positivity, hr₀, hC, ?_⟩
  intro ε A u f hε hεle hAs hApos hAn hAdet hconv hC2 hdet hfA hfH hclose
  have hε1 : ε ≤ lam / 2 := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ 1 := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε ≤ μ / 8192 := hεle.trans (min_le_right _ _)
  -- geometry of `Ω = B_{7/8}`
  have hd0 : 0 < d := by omega
  have hΩB : Ω ⊆ ball (0 : E d) 1 := ball_subset_ball (by norm_num)
  have hcl : closure Ω = closedBall (0 : E d) (7 / 8) := closure_ball _ (by norm_num)
  have hclB : closure Ω ⊆ ball (0 : E d) 1 := hcl ▸ closedBall_subset_ball (by norm_num)
  have hfr : frontier Ω = sphere (0 : E d) (7 / 8) := frontier_ball _ (by norm_num)
  have hfrne : (frontier Ω).Nonempty := by
    refine hfr ▸ ⟨EuclideanSpace.single (⟨0, hd0⟩ : Fin d) (7 / 8), ?_⟩
    rw [mem_sphere_zero_iff_norm]
    simp
  have hdepth : ∀ x ∈ ball (0 : E d) (3 / 4), x ∈ Ω ∧ 1 / 16 ≤ infDist x (frontier Ω) := by
    intro x hx
    rw [mem_ball_zero_iff] at hx
    refine ⟨mem_ball_zero_iff.2 (by linarith), (le_infDist hfrne).2 fun w hw => ?_⟩
    rw [hfr, mem_sphere_zero_iff_norm] at hw
    rw [dist_comm, dist_eq_norm]
    have := norm_sub_norm_le w x
    linarith
  have hconvcl : ConvexOn ℝ (closure Ω) u := hconv.subset hclB (hcl ▸ convex_closedBall _ _)
  -- bounds on `A` and `u`
  have hAΛ' : ‖A‖ ≤ Λ' := hAn.trans (le_max_left _ _)
  have hμA : ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪A v, v⟫ :=
    le_inner_of_det (by omega) hAs hApos hlam hAΛ' hAdet
  have hdetA : A.det ≤ Λ' ^ d := det_le_pow hAs hApos hAΛ'
  have hubd : ∀ x ∈ ball (0 : E d) 1, |u x| ≤ M := fun x hx => by
    have h1 := hclose x hx
    have h2 := abs_inner_self_le hAΛ' x
    have hx1 : ‖x‖ ^ 2 ≤ 1 := by
      have := mem_ball_zero_iff.1 hx
      nlinarith [norm_nonneg x]
    have h3 : Λ' * ‖x‖ ^ 2 ≤ Λ' := by nlinarith
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith
  -- Lipschitz bound on `Ω̄ ⊆ B_{15/16}`
  have hLip0 := hconv.lipschitzOnWith_of_abs_le (ε := 1 / 16) (M := M) (by norm_num)
    fun a ha => hubd a ha
  have hLip : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u y - u x| ≤ L * ‖y - x‖ := by
    intro x hx y hy
    have hsub : closure Ω ⊆ ball (0 : E d) (1 - 1 / 16) :=
      hcl ▸ closedBall_subset_ball (by norm_num)
    have := hLip0.dist_le_mul y (hsub hy) x (hsub hx)
    rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL] at this
  -- separation from the boundary
  have hsep : ∀ y ∈ Ω, 1 / 16 ≤ infDist y (frontier Ω) → ∀ z ∈ frontier Ω,
      u y + fderiv ℝ u y (z - y) + κ ≤ u z := by
    intro y hy hδ z hz
    have hzc : z ∈ closure Ω := frontier_subset_closure hz
    have hyz : 1 / 16 ≤ ‖z - y‖ := by
      have := hδ.trans (infDist_le_dist_of_mem hz)
      rwa [dist_comm, dist_eq_norm] at this
    set h : E d := (1 / 2 : ℝ) • (z - y) with hhdef
    set m : E d := y + h with hmdef
    have hmz : m + h = z := by simp only [hmdef, hhdef]; module
    have hmy : m - h = y := by simp only [hmdef]; abel
    have hmc : m ∈ closure Ω := by
      rw [hcl] at hzc ⊢
      have hyc : y ∈ closedBall (0 : E d) (7 / 8) := ball_subset_closedBall hy
      have : m = (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z := by simp only [hmdef, hhdef]; module
      rw [this]
      exact (convex_closedBall _ _) hyc hzc (by norm_num) (by norm_num) (by norm_num)
    have hdiff : DifferentiableAt ℝ u y :=
      (hC2.contDiffAt (isOpen_ball.mem_nhds (hΩB hy))).differentiableAt (by norm_num)
    have htan := le_of_convexOn_fderiv isOpen_ball hconvcl hy hdiff m hmc
    have hmy' : m - y = h := by simp only [hmdef]; abel
    rw [hmy', hhdef, map_smul, smul_eq_mul] at htan
    have hq := quad_add_add_sub A m h
    rw [hmz, hmy] at hq
    have hh : 1 / 32 ≤ ‖h‖ := by
      rw [hhdef, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    have hAh := hμA h
    have hh2 : 1 / 1024 ≤ ‖h‖ ^ 2 := by nlinarith
    have hμh : μ / 1024 ≤ μ * ‖h‖ ^ 2 := by nlinarith
    have cz := hclose z (hclB hzc)
    have cy := hclose y (hΩB hy)
    have cm := hclose m (hclB hmc)
    rw [abs_le] at cz cy cm
    rw [hκdef]
    linarith
  -- the Hölder norm of `f`
  have hfK : HolderNormLE 0 α Ω f K := by
    rw [Compat.holderNormLE_zero_iff]
    have hpow : (1 : ℝ) ≤ Λ' ^ d := one_le_pow₀ hΛ'1
    have hhol : HolderOnWith K α f Ω := Compat.holderOnWith_of_dist_le fun x hx x' hx' => by
      rw [Real.dist_eq, dist_eq_norm, hKr]
      refine (hfH x (hΩB hx) x' (hΩB hx')).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      linarith
    refine ⟨hhol.continuousOn hα.1, fun x hx => ?_, hhol⟩
    rw [Real.norm_eq_abs, hKr]
    have := hfA x (hΩB hx)
    have hdA0 : 0 < A.det := hlam.trans_le hAdet
    rw [abs_le] at this ⊢
    constructor <;> linarith
  intro x hx
  obtain ⟨hxΩ, hxδ⟩ := hdepth x hx
  obtain ⟨hb, hhol⟩ := H f u hconvcl (hC2.continuousOn.mono hclB) (hC2.mono hΩB)
    (fun x hx => hdet x (hΩB hx))
    (fun x hx => by have := hfA x (hΩB hx); rw [abs_le] at this; linarith) hfK hLip hsep
    x hxΩ hxδ
  refine ⟨hb, fun x' hx' hxx' => ?_⟩
  obtain ⟨hx'Ω, hx'δ⟩ := hdepth x' hx'
  exact hhol x' hx'Ω hx'δ hxx'

end MongeAmpere.GlobalRegularity

end
