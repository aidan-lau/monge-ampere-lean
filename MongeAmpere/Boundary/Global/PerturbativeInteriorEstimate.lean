/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import MongeAmpere.Boundary.Global.UniformBoundsNearQuadratic
public import MongeAmpere.Boundary.Global.LinearizedCoefficients
public import MongeAmpere.Boundary.Global.QuadraticRescaling
public import MongeAmpere.Elliptic.Schauder.Interior.SubdomainEstimate

/-!
# The perturbative interior `C^{2,α}` estimate ([S] Rem 7.7, Caffarelli [C2])

`interiorPerturbativeC2Alpha`: `InteriorPerturbativeC2Alpha d α` for `d ≥ 2`, `0 < α < 1`.

Proof.
1. **Normalization** (`interiorPerturbativeC2Alpha`): with `Y = y + t x`,
   `U(x) = t⁻² u(Y) - (κ + ⟪β, x⟫)`, where `t⁻² Q(Y) = κ + ⟪β, x⟫ + ⟪A x, x⟫/2`
   (`quad_rescale`), is convex and `C²` in `B₁` with `D²U(x) = D²u(Y)`
   (`fderiv_fderiv_rescale`), `det D²U = f(Y)`, and `|U - ⟪A ·, ·⟫/2| ≤ ε`.
2. **Uniform bounds** (`exists_uniform_C2alpha`): `‖D²U‖ ≤ C₀` and a local `α`-Hölder bound
   on `B_{3/4}`, from Caffarelli's interior estimate.
3. **Linearization** (`exists_normalized_perturb`): `D²U` and `A` are `θ`-elliptic with
   `θ = θ(λ, Λ, C₀, d)` (`le_inner_of_det`), so `w = U - ⟪A ·, ·⟫/2` solves
   `a_ij D_ij w = log f - log det A` with `a = pertCoeff A (D²U)` (`pertCoeff_sum_mul_eq_log`),
   uniformly elliptic, bounded and `α`-Hölder on `B_{3/4}` (`abs_pertCoeff_sub_le`).
4. **Schauder** (`InteriorSchauder.interior_schauder` on `B_{3/4} → B_{1/2}`):
   `‖w‖_{C^{2,α}(B_{1/2})} ≤ C (|w|₀ + ‖log f - log det A‖_{C^{0,α}}) ≤ C (1 + 2/λ) ε`, since
   `|w| ≤ ε` and `|log a - log b| ≤ |a - b| / (λ/2)` (`abs_log_sub_log_le`). As `D²w = D²U - A`
   (`fderiv_fderiv_sub_quad`), this is the claim at `t = 1`.
-/

public section

open Set Metric MongeAmpere
open scoped NNReal RealInnerProductSpace Matrix

namespace MongeAmpere.GlobalRegularity

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `|log a - log b| ≤ |a - b| / m` for `a, b ≥ m > 0`. -/
theorem abs_log_sub_log_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a - Real.log b| ≤ |a - b| / m := by
  have key : ∀ x y : ℝ, 0 < x → m ≤ y → Real.log x - Real.log y ≤ |x - y| / m := by
    intro x y hx hy
    have hy0 : 0 < y := hm.trans_le hy
    rw [← Real.log_div hx.ne' hy0.ne']
    calc Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy0)
      _ = (x - y) / y := by field_simp
      _ ≤ |x - y| / y := div_le_div_of_nonneg_right (le_abs_self _) hy0.le
      _ ≤ |x - y| / m := div_le_div_of_nonneg_left (abs_nonneg _) hm hy
  rw [abs_le]
  constructor
  · have := key b a (hm.trans_le hb) ha
    rw [abs_sub_comm] at this
    linarith
  · exact key a b (hm.trans_le ha) hb

/-- A symmetric operator with `c |v|² ≤ ⟪T v, v⟫` and `‖T‖ ≤ Λ` is `θ`-elliptic for
`θ ≤ min c Λ⁻¹`. -/
theorem isEllipticOp_of_bounds {T : (E d) →L[ℝ] E d} (hs : ∀ v w, ⟪T v, w⟫ = ⟪v, T w⟫)
    {c Λ θ : ℝ} (hlow : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪T v, v⟫) (hT : ‖T‖ ≤ Λ) (hθ : 0 < θ)
    (hΛ : 0 < Λ) (hθc : θ ≤ c) (hθΛ : θ ≤ Λ⁻¹) : IsEllipticOp θ T := by
  refine ⟨hs, fun v => ⟨(mul_le_mul_of_nonneg_right hθc (sq_nonneg _)).trans (hlow v), ?_⟩⟩
  have hΛθ : Λ ≤ θ⁻¹ := (le_inv_comm₀ hθ hΛ).1 hθΛ
  calc ⟪T v, v⟫ ≤ ‖T v‖ * ‖v‖ := real_inner_le_norm _ _
    _ ≤ ‖T‖ * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg _)
    _ ≤ θ⁻¹ * ‖v‖ * ‖v‖ := by gcongr; exact hT.trans hΛθ
    _ = θ⁻¹ * ‖v‖ ^ 2 := by ring

/-- `‖hessianCLM u x - hessianCLM u x'‖ = ‖D²u(x) - D²u(x')‖`. -/
theorem norm_hessianCLM_sub (u : (E d) → ℝ) (x x' : E d) :
    ‖hessianCLM u x - hessianCLM u x'‖ =
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) x'‖ := by
  rw [Compat.hessianCLM_eq_comp, Compat.hessianCLM_eq_comp,
    ← ContinuousLinearMap.comp_sub, LinearIsometry.norm_toContinuousLinearMap_comp]

/-- **The perturbative estimate at unit scale** (steps 2–4 of the proof). -/
theorem exists_normalized_perturb (hd : 2 ≤ d) {α : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {lam Λ : ℝ} (hlam : 0 < lam) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 ≤ C ∧
      ∀ (ε : ℝ) (A : (E d) →L[ℝ] E d) (u f : (E d) → ℝ), 0 ≤ ε → ε ≤ ε₀ →
        (∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) → (∀ v, 0 ≤ ⟪A v, v⟫) → ‖A‖ ≤ Λ → lam ≤ A.det →
        ConvexOn ℝ (ball (0 : E d) 1) u → ContDiffOn ℝ 2 u (ball (0 : E d) 1) →
        (∀ x ∈ ball (0 : E d) 1, (hessianMatrix u x).det = f x) →
        (∀ x ∈ ball (0 : E d) 1, |f x - A.det| ≤ ε) →
        (∀ x ∈ ball (0 : E d) 1, ∀ x' ∈ ball (0 : E d) 1,
          |f x - f x'| ≤ ε * ‖x - x'‖ ^ (α : ℝ)) →
        (∀ x ∈ ball (0 : E d) 1, |u x - ⟪A x, x⟫ / 2| ≤ ε) →
        ∀ x ∈ ball (0 : E d) (1 / 2), ‖fderiv ℝ (fderiv ℝ u) x - opForm A‖ ≤ C * ε ∧
          ∀ x' ∈ ball (0 : E d) (1 / 2),
            ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) x'‖ ≤
              C * ε * ‖x - x'‖ ^ (α : ℝ) := by
  obtain ⟨ε₁, C₀, r₀, hε₁, hr₀, hC₀, HU⟩ := exists_uniform_C2alpha (Λ := Λ) hd hα hlam
  set Λ' := max Λ 1 with hΛ'def
  have hΛ'0 : 0 < Λ' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set C₀' := max C₀ 1 with hC₀'def
  have hC₀'0 : 0 < C₀' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set μ := lam / Λ' ^ (d - 1) with hμdef
  have hμ : 0 < μ := div_pos hlam (pow_pos hΛ'0 _)
  set c₁ := lam / 2 / C₀' ^ (d - 1) with hc₁def
  have hc₁ : 0 < c₁ := div_pos (half_pos hlam) (pow_pos hC₀'0 _)
  set θ := min (min c₁ μ) (min C₀'⁻¹ Λ'⁻¹) with hθdef
  have hθ : 0 < θ := lt_min (lt_min hc₁ hμ) (lt_min (inv_pos.2 hC₀'0) (inv_pos.2 hΛ'0))
  have hθc₁ : θ ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hθμ : θ ≤ μ := (min_le_left _ _).trans (min_le_right _ _)
  have hθC : θ ≤ C₀'⁻¹ := (min_le_right _ _).trans (min_le_left _ _)
  have hθΛ : θ ≤ Λ'⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  set Kθ : ℝ := θ⁻¹ * θ⁻¹ * C₀ with hKθdef
  set Λg : ℝ≥0 := max θ⁻¹.toNNReal
    (max Kθ.toNNReal ((2 * θ⁻¹).toNNReal / r₀.toNNReal ^ (α : ℝ))) with hΛgdef
  obtain ⟨Cg, HG⟩ := InteriorSchauder.interior_schauder d α hα θ Λg (1 / 4) hθ (by norm_num)
  refine ⟨min ε₁ (lam / 2), Cg * (1 + 2 / lam), lt_min hε₁ (half_pos hlam), by positivity, ?_⟩
  intro ε A u f hε hεle hAs hApos hAn hAdet hconv hC2 hdet hfA hfH hclose
  have hεε₁ : ε ≤ ε₁ := hεle.trans (min_le_left _ _)
  have hU := HU ε A u f hε hεε₁ hAs hApos hAn hAdet hconv hC2 hdet hfA hfH hclose
  set Ω : Set (E d) := ball 0 (3 / 4) with hΩdef
  have hΩB : Ω ⊆ ball (0 : E d) 1 := ball_subset_ball (by norm_num)
  have hflow : ∀ x ∈ ball (0 : E d) 1, lam / 2 ≤ f x := fun x hx => by
    have h1 := hfA x hx
    have h2 : ε ≤ lam / 2 := hεle.trans (min_le_right _ _)
    rw [abs_le] at h1
    linarith
  -- ellipticity of `A` and of `D²u`
  have hAΛ' : ‖A‖ ≤ Λ' := hAn.trans (le_max_left _ _)
  have hAell : IsEllipticOp θ A := isEllipticOp_of_bounds hAs
    (le_inner_of_det (by omega) hAs hApos hlam hAΛ' hAdet) hAΛ' hθ hΛ'0 hθμ hθΛ
  have hHell : ∀ x ∈ Ω, IsEllipticOp θ (hessianCLM u x) := by
    intro x hx
    have hx1 := hΩB hx
    have hsym : ∀ v w, ⟪hessianCLM u x v, w⟫ = ⟪v, hessianCLM u x w⟫ := fun v w => by
      rw [inner_hessianCLM_apply, real_inner_comm, inner_hessianCLM_apply,
        fderiv_fderiv_comm_of_contDiffOn isOpen_ball hC2 hx1]
    have hpos : ∀ v, 0 ≤ ⟪hessianCLM u x v, v⟫ := fun v => by
      rw [inner_hessianCLM_apply]
      exact fderiv_fderiv_apply_self_nonneg isOpen_ball hconv hC2 hx1 v
    have hn : ‖hessianCLM u x‖ ≤ C₀' := by
      rw [Compat.norm_hessianCLM]
      exact (hU x hx).1.trans (le_max_left _ _)
    have hdetH : lam / 2 ≤ (hessianCLM u x).det := by
      rw [det_hessianCLM isOpen_ball hC2 hx1, hdet x hx1]
      exact hflow x hx1
    exact isEllipticOp_of_bounds hsym (le_inner_of_det (by omega) hsym hpos (half_pos hlam) hn
      hdetH) hn hθ hC₀'0 hθc₁ hθC
  -- the linearized equation
  set a : (E d) → Matrix (Fin d) (Fin d) ℝ := fun x => pertCoeff A (hessianCLM u x) with hadef
  set w : (E d) → ℝ := fun x => u x - ⟪A x, x⟫ / 2 with hwdef
  set g : (E d) → ℝ := fun x => Real.log (f x) - Real.log A.det with hgdef
  have hD2w : ∀ x ∈ ball (0 : E d) 1,
      fderiv ℝ (fderiv ℝ w) x = fderiv ℝ (fderiv ℝ u) x - opForm A :=
    fun x hx => fderiv_fderiv_sub_quad isOpen_ball hC2 hAs hx
  have hqC : ContDiff ℝ 2 (fun x : E d => ⟪A x, x⟫ / 2) :=
    (A.contDiff.inner ℝ contDiff_id).div_const 2
  have hwC2 : ContDiffOn ℝ 2 w Ω := (hC2.sub hqC.contDiffOn).mono hΩB
  have hwhol : HolderOnWith (max C₀.toNNReal ((2 * C₀).toNNReal / r₀.toNNReal ^ (α : ℝ))) α
      (iteratedFDeriv ℝ 2 w) Ω := by
    rw [Compat.holderOnWith_iteratedFDeriv_two_iff]
    refine Compat.holderOnWith_of_dist_lt (Real.toNNReal_pos.2 hr₀) ?_ ?_
    · intro x hx x' hx'
      rw [dist_eq_norm, hD2w x (hΩB hx), hD2w x' (hΩB hx'), sub_sub_sub_cancel_right,
        Real.coe_toNNReal _ (by positivity)]
      calc _ ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ + ‖fderiv ℝ (fderiv ℝ u) x'‖ := norm_sub_le _ _
        _ ≤ 2 * C₀ := by linarith [(hU x hx).1, (hU x' hx').1]
    · intro x hx x' hx' hlt
      rw [dist_eq_norm, Real.coe_toNNReal _ hr₀.le] at hlt
      rw [dist_eq_norm, hD2w x (hΩB hx), hD2w x' (hΩB hx'), sub_sub_sub_cancel_right,
        Real.coe_toNNReal _ hC₀, dist_eq_norm]
      exact (hU x hx).2 x' hx' hlt
  have hθΛg : θ⁻¹ ≤ (Λg : ℝ) :=
    (Real.le_coe_toNNReal θ⁻¹).trans (NNReal.coe_le_coe.2 (le_max_left _ _))
  have hbd : ∀ i j, ∀ x ∈ Ω, |a x i j| ≤ Λg := fun i j x hx =>
    (abs_pertCoeff_le hAell (hHell x hx) hθ i j).trans hθΛg
  have hahol : ∀ i j, HolderOnWith Λg α (fun x => a x i j) Ω := by
    intro i j
    have h := Compat.holderOnWith_of_dist_lt (f := fun x => a x i j) (s := Ω)
      (K := Kθ.toNNReal) (α := α) (M := (2 * θ⁻¹).toNNReal) (δ := r₀.toNNReal)
      (Real.toNNReal_pos.2 hr₀) ?_ ?_
    · exact h.mono_const (le_max_right _ _)
    · intro x hx x' hx'
      rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      have h1 := abs_pertCoeff_le hAell (hHell x hx) hθ i j
      have h2 := abs_pertCoeff_le hAell (hHell x' hx') hθ i j
      calc |a x i j - a x' i j| ≤ |a x i j| + |a x' i j| := abs_sub _ _
        _ ≤ 2 * θ⁻¹ := by linarith
    · intro x hx x' hx' hlt
      rw [dist_eq_norm, Real.coe_toNNReal _ hr₀.le] at hlt
      rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), dist_eq_norm]
      refine (abs_pertCoeff_sub_le hAell (hHell x hx) (hHell x' hx') hθ i j).trans ?_
      rw [norm_hessianCLM_sub, hKθdef, mul_assoc (θ⁻¹ * θ⁻¹)]
      exact mul_le_mul_of_nonneg_left ((hU x hx).2 x' hx' hlt) (by positivity)
  have hell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ, θ * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ) := by
    intro x hx ξ
    have h := (pertCoeff_elliptic hAell (hHell x hx) hθ (WithLp.toLp 2 ξ)).1
    have e1 : ‖(WithLp.toLp 2 ξ : E d)‖ ^ 2 = ξ ⬝ᵥ ξ := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    have e2 : ∑ i, ∑ j, pertCoeff A (hessianCLM u x) i j * (WithLp.toLp 2 ξ : E d) i *
        (WithLp.toLp 2 ξ : E d) j = ξ ⬝ᵥ (a x *ᵥ ξ) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e1, e2] at h
    exact h
  have heq : ∀ x ∈ Ω, ∑ i, ∑ j, a x i j * hessianMatrix w x i j = g x := by
    intro x hx
    have hx1 := hΩB hx
    have hh : ∀ i j, hessianMatrix w x i j =
        ⟪(hessianCLM u x - A) (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫ := by
      intro i j
      simp only [hessianMatrix]
      rw [hD2w x hx1, _root_.sub_apply, _root_.sub_apply, _root_.sub_apply, opForm_apply,
        inner_sub_left, inner_hessianCLM_apply]
    calc ∑ i, ∑ j, a x i j * hessianMatrix w x i j
        = ∑ i, ∑ j, pertCoeff A (hessianCLM u x) i j *
            ⟪(hessianCLM u x - A) (EuclideanSpace.single i 1), EuclideanSpace.single j 1⟫ := by
          simp only [hh, hadef]
      _ = Real.log (hessianCLM u x).det - Real.log A.det :=
          pertCoeff_sum_mul_eq_log hAell (hHell x hx) hθ
      _ = g x := by rw [det_hessianCLM isOpen_ball hC2 hx1, hdet x hx1]
  -- the data of the Schauder estimate
  set Mu : ℝ≥0 := ε.toNNReal with hMudef
  set Kf : ℝ≥0 := (2 / lam * ε).toNNReal with hKfdef
  have hMu : (Mu : ℝ) = ε := Real.coe_toNNReal _ hε
  have hKf : (Kf : ℝ) = 2 / lam * ε := Real.coe_toNNReal _ (by positivity)
  have hlog : ∀ x ∈ ball (0 : E d) 1, ∀ y ∈ ball (0 : E d) 1,
      |Real.log (f x) - Real.log (f y)| ≤ 2 / lam * |f x - f y| := fun x hx y hy => by
    refine (abs_log_sub_log_le (half_pos hlam) (hflow x hx) (hflow y hy)).trans_eq ?_
    field_simp
  have hdetA2 : lam / 2 ≤ A.det := by linarith
  have hwbd : ∀ x ∈ Ω, |w x| ≤ Mu := fun x hx => hMu ▸ hclose x (hΩB hx)
  have hgbd : ∀ x ∈ Ω, |g x| ≤ Kf := fun x hx => by
    rw [hKf]
    refine (abs_log_sub_log_le (half_pos hlam) (hflow x (hΩB hx)) hdetA2).trans ?_
    have := hfA x (hΩB hx)
    rw [div_le_iff₀ (half_pos hlam)]
    calc |f x - A.det| ≤ ε := this
      _ = 2 / lam * ε * (lam / 2) := by field_simp
  have hghol : HolderOnWith Kf α g Ω := Compat.holderOnWith_of_dist_le fun x hx x' hx' => by
    rw [Real.dist_eq, hKf, dist_eq_norm]
    have e : g x - g x' = Real.log (f x) - Real.log (f x') := by simp only [hgdef]; ring
    rw [e]
    refine (hlog x (hΩB hx) x' (hΩB hx')).trans ?_
    have := hfH x (hΩB hx) x' (hΩB hx')
    calc 2 / lam * |f x - f x'| ≤ 2 / lam * (ε * ‖x - x'‖ ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 / lam * ε * ‖x - x'‖ ^ (α : ℝ) := by ring
  have hball : ∀ x ∈ ball (0 : E d) (1 / 2), ball x (1 / 4) ⊆ Ω := fun x hx => by
    refine ball_subset_ball' ?_
    rw [mem_ball] at hx
    linarith
  have hGT := HG Ω (ball 0 (1 / 2)) a w g Mu Kf isOpen_ball hball hell hbd hahol hwC2
    (fun K hK _ => ⟨_, hwhol.mono hK⟩) hwbd hgbd hghol heq
  obtain ⟨-, hbd2, hhol2⟩ := hGT
  have hK : ((Cg * (Mu + Kf) : ℝ≥0) : ℝ) = Cg * (1 + 2 / lam) * ε := by
    push_cast
    rw [hMu, hKf]
    ring
  rw [Compat.holderOnWith_iteratedFDeriv_two_iff] at hhol2
  intro x hx
  have hx1 : x ∈ ball (0 : E d) 1 := ball_subset_ball (by norm_num) hx
  refine ⟨?_, fun x' hx' => ?_⟩
  · have := hbd2 2 le_rfl x hx
    rw [Compat.norm_iteratedFDeriv_two, hD2w x hx1, hK] at this
    exact this
  · have hx'1 : x' ∈ ball (0 : E d) 1 := ball_subset_ball (by norm_num) hx'
    have := hhol2.dist_le hx hx'
    rw [dist_eq_norm, hD2w x hx1, hD2w x' hx'1, sub_sub_sub_cancel_right, hK,
      dist_eq_norm] at this
    exact this

/-- **The perturbative interior `C^{2,α}` estimate** (Caffarelli [C2]; [S] Rem 7.7, p. 36), for
`d ≥ 2` and `0 < α < 1`: the premise `InteriorPerturbativeC2Alpha`. -/
theorem interiorPerturbativeC2Alpha (hd : 2 ≤ d) {α : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1) :
    InteriorPerturbativeC2Alpha d α := by
  intro lam Λ hlam
  obtain ⟨ε₀, C, hε₀, hC, H⟩ := exists_normalized_perturb (Λ := Λ) hd hα hlam
  refine ⟨ε₀, C, hε₀, hC, ?_⟩
  intro z y t ε c b A u f ht hε hεε₀ hAs hApos hAn hAdet hconv hC2 hdet hfA hfH hclose
  set κ : ℝ := (t ^ 2)⁻¹ * (c + ⟪b, y - z⟫ + ⟪A (y - z), y - z⟫ / 2) with hκdef
  set β : E d := t⁻¹ • (b + A (y - z)) with hβdef
  set U : (E d) → ℝ := fun x => (t ^ 2)⁻¹ * u (y + t • x) - (κ + ⟪β, x⟫) with hUdef
  set F : (E d) → ℝ := fun x => f (y + t • x) with hFdef
  have ht2 : 0 < t ^ 2 := by positivity
  have hmem : ∀ r, ∀ x ∈ ball (0 : E d) r, y + t • x ∈ ball y (t * r) := fun r x hx =>
    (add_smul_mem_ball_iff ht).2 hx
  have hmem1 : ∀ x ∈ ball (0 : E d) 1, y + t • x ∈ ball y t := fun x hx => by
    simpa using hmem 1 x hx
  have hD2 : ∀ x ∈ ball (0 : E d) 1,
      fderiv ℝ (fderiv ℝ U) x = fderiv ℝ (fderiv ℝ u) (y + t • x) := by
    intro x hx
    rw [hUdef, fderiv_fderiv_rescale isOpen_ball hC2 y t _ κ β (hmem1 x hx),
      inv_mul_cancel₀ ht2.ne', one_smul]
  have hUC2 : ContDiffOn ℝ 2 U (ball 0 1) := by
    have h1 : ContDiffOn ℝ 2 (fun x : E d => u (y + t • x)) (ball 0 1) :=
      hC2.comp (by fun_prop : ContDiff ℝ 2 (fun x : E d => y + t • x)).contDiffOn
        fun x hx => hmem1 x hx
    exact (contDiffOn_const.mul h1).sub
      (contDiffOn_const.add (contDiff_const.inner ℝ contDiff_id).contDiffOn)
  have hdetU : ∀ x ∈ ball (0 : E d) 1, (hessianMatrix U x).det = F x := by
    intro x hx
    have e : hessianMatrix U x = hessianMatrix u (y + t • x) := by
      unfold hessianMatrix
      rw [hD2 x hx]
    rw [e, hdet _ (hmem1 x hx)]
  have hfAU : ∀ x ∈ ball (0 : E d) 1, |F x - A.det| ≤ ε := fun x hx => hfA _ (hmem1 x hx)
  have hnorm : ∀ x x' : E d, ‖y + t • x - (y + t • x')‖ / t = ‖x - x'‖ := fun x x' => by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg ht.le,
      mul_div_cancel_left₀ _ ht.ne']
  have hfHU : ∀ x ∈ ball (0 : E d) 1, ∀ x' ∈ ball (0 : E d) 1,
      |F x - F x'| ≤ ε * ‖x - x'‖ ^ (α : ℝ) := fun x hx x' hx' => by
    have := hfH _ (hmem1 x hx) _ (hmem1 x' hx')
    rwa [hnorm] at this
  have hcloseU : ∀ x ∈ ball (0 : E d) 1, |U x - ⟪A x, x⟫ / 2| ≤ ε := fun x hx => by
    have hq := quad_rescale hAs ht.ne' c b z y x
    have e : U x - ⟪A x, x⟫ / 2 = (t ^ 2)⁻¹ * (u (y + t • x) -
        (c + ⟪b, y + t • x - z⟫ + ⟪A (y + t • x - z), y + t • x - z⟫ / 2)) := by
      rw [mul_sub, hq, hUdef]
      ring
    rw [e, abs_mul, abs_of_pos (inv_pos.2 ht2), inv_mul_le_iff₀ ht2, mul_comm]
    exact hclose _ (hmem1 x hx)
  have hconvU : ConvexOn ℝ (ball (0 : E d) 1) U :=
    convexOn_rescale ht hconv (inv_nonneg.2 ht2.le) κ β
  have hN := H ε A U F hε hεε₀ hAs hApos hAn hAdet hconvU hUC2 hdetU hfAU hfHU hcloseU
  -- back to the original variables
  have hback : ∀ X ∈ ball y (t / 2), t⁻¹ • (X - y) ∈ ball (0 : E d) (1 / 2) ∧
      y + t • (t⁻¹ • (X - y)) = X := fun X hX => by
    refine ⟨?_, by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]⟩
    rw [← add_smul_mem_ball_iff (y := y) ht, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
      add_sub_cancel]
    simpa [div_eq_mul_inv] using hX
  intro X hX
  obtain ⟨hx, hxX⟩ := hback X hX
  have hx1 : t⁻¹ • (X - y) ∈ ball (0 : E d) 1 := ball_subset_ball (by norm_num) hx
  obtain ⟨h1, h2⟩ := hN _ hx
  rw [hD2 _ hx1, hxX] at h1
  refine ⟨h1, fun X' hX' => ?_⟩
  obtain ⟨hx', hx'X'⟩ := hback X' hX'
  have hx'1 : t⁻¹ • (X' - y) ∈ ball (0 : E d) 1 := ball_subset_ball (by norm_num) hx'
  have := h2 _ hx'
  rw [hD2 _ hx1, hD2 _ hx'1, hxX, hx'X', ← hnorm, hxX, hx'X'] at this
  exact this

end MongeAmpere.GlobalRegularity

end
