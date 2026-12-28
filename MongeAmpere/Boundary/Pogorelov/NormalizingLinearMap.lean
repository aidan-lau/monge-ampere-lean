/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Pogorelov.HalfDomainSetting
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Module.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A determinant-one linear map normalizing quadratic face data

Source ([S] = O. Savin, JAMS 26 (2013), arXiv 1101.5436, Thm 6.4 for general quadratic data `p`).

`exists_normalizing_map`: let `|e| = 1` and `Q` be a symmetric operator with
`λ|x|² ≤ ⟪Qx, x⟫/2 ≤ Λ|x|²` on the plane `e^⊥`. There is a linear isomorphism `T` with
`det T = ±1`, `⟪T y, e⟫ = c ⟪y, e⟫` for some `c > 0` (so `T` maps the plane and the half-space
`{x_n > 0}` to themselves), `⟪Q T y, T y⟫/2 = |y'|²/2` on the plane, and `|T|, |T⁻¹| ≤ K(n, λ, Λ)`.

Construction: the symmetric operator `Q_μ = P Q P + μ e ⊗ e` (`P` the orthogonal projection on
`e^⊥`, `μ = 2Λ + 1`) has an orthonormal eigenbasis `b_i` (spectral theorem); since `μ` exceeds
the plane eigenvalues, exactly one `b_{i₀}` is `±e` and the others lie in the plane, with
eigenvalues in `[2λ, 2Λ]`. Then `T = Σ s_i b_i ⊗ b_i` with `s_i = μ_i^{-1/2}` (`i ≠ i₀`) and
`s_{i₀} = c = Π_{i ≠ i₀} μ_i^{1/2}`, so `det T = Π s_i = 1`.
-/

public section

open Set Finset
open scoped InnerProductSpace

namespace MongeAmpere.HalfDomainViscosity

open MongeAmpere.HalfDomainPogorelov

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The operator `Σ s_i b_i ⊗ b_i`, diagonal in the orthonormal basis `b`. -/
@[expose] noncomputable def diagOp (b : OrthonormalBasis (Fin n) ℝ E) (s : Fin n → ℝ) :
    E →L[ℝ] E :=
  ∑ i, s i • (innerSL ℝ (b i)).smulRight (b i)

theorem diagOp_apply (b : OrthonormalBasis (Fin n) ℝ E) (s : Fin n → ℝ) (y : E) :
    diagOp b s y = ∑ i, (s i * ⟪b i, y⟫_ℝ) • b i := by
  simp [diagOp, smul_smul]

theorem inner_basis_sum (b : OrthonormalBasis (Fin n) ℝ E) (a : Fin n → ℝ) (j : Fin n) :
    ⟪b j, ∑ i, a i • b i⟫_ℝ = a j := by
  rw [inner_sum]
  simp_rw [real_inner_smul_right, orthonormal_iff_ite.1 b.orthonormal j]
  simp

theorem inner_sum_sum (b : OrthonormalBasis (Fin n) ℝ E) (a c : Fin n → ℝ) :
    ⟪∑ i, a i • b i, ∑ i, c i • b i⟫_ℝ = ∑ i, a i * c i := by
  rw [sum_inner]
  simp_rw [real_inner_smul_left, inner_basis_sum]

theorem norm_sq_sum (b : OrthonormalBasis (Fin n) ℝ E) (a : Fin n → ℝ) :
    ‖∑ i, a i • b i‖ ^ 2 = ∑ i, a i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sum_sum]
  simp [sq]

theorem norm_sq_eq_sum (b : OrthonormalBasis (Fin n) ℝ E) (y : E) :
    ‖y‖ ^ 2 = ∑ i, ⟪b i, y⟫_ℝ ^ 2 := by
  conv_lhs => rw [← b.sum_repr' y]
  exact norm_sq_sum b _

theorem diagOp_comp (b : OrthonormalBasis (Fin n) ℝ E) (s t : Fin n → ℝ)
    (hst : ∀ i, t i * s i = 1) (y : E) : diagOp b t (diagOp b s y) = y := by
  rw [diagOp_apply, diagOp_apply]
  simp_rw [inner_basis_sum, ← mul_assoc, hst, one_mul]
  exact b.sum_repr' y

theorem norm_diagOp_le (b : OrthonormalBasis (Fin n) ℝ E) (s : Fin n → ℝ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ i, |s i| ≤ K) (y : E) : ‖diagOp b s y‖ ≤ K * ‖y‖ := by
  have h : ‖diagOp b s y‖ ^ 2 ≤ (K * ‖y‖) ^ 2 := by
    rw [diagOp_apply, norm_sq_sum, mul_pow, norm_sq_eq_sum b y, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hK i) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h

theorem det_diagOp (b : OrthonormalBasis (Fin n) ℝ E) (s : Fin n → ℝ) :
    (diagOp b s).det = ∏ i, s i := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
  have h : LinearMap.toMatrix b.toBasis b.toBasis (diagOp b s : E →ₗ[ℝ] E) =
      Matrix.diagonal s := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe]
    rw [diagOp_apply, inner_basis_sum, Matrix.diagonal_apply,
      orthonormal_iff_ite.1 b.orthonormal i j]
    split_ifs <;> simp
  rw [h, Matrix.det_diagonal]

/-- **Normalization of quadratic face data** (see the module docstring). -/
theorem exists_normalizing_map {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (e : E) (Q : E →L[ℝ] E), ‖e‖ = 1 → (∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) →
      (∀ x, ⟪x, e⟫_ℝ = 0 → lam * ‖x‖ ^ 2 ≤ ⟪Q x, x⟫_ℝ / 2) →
      (∀ x, ⟪x, e⟫_ℝ = 0 → ⟪Q x, x⟫_ℝ / 2 ≤ Lam * ‖x‖ ^ 2) →
      ∃ (T : E ≃L[ℝ] E) (c : ℝ), 0 < c ∧ (T : E →L[ℝ] E).det ^ 2 = 1 ∧
        (∀ y, ⟪T y, e⟫_ℝ = c * ⟪y, e⟫_ℝ) ∧
        (∀ y, ⟪y, e⟫_ℝ = 0 → ⟪Q (T y), T y⟫_ℝ / 2 = HalfDomainPogorelov.faceQuad e y) ∧
        (∀ y, ‖T y‖ ≤ K * ‖y‖) ∧ (∀ x, ‖T.symm x‖ ≤ K * ‖x‖) := by
  have hLam0 : 0 < Lam := lt_of_lt_of_le hlam hLam
  set ℓ : ℝ := (Real.sqrt (2 * Lam))⁻¹ with hℓdef
  set h : ℝ := (Real.sqrt (2 * lam))⁻¹ with hhdef
  have hℓ : 0 < ℓ := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  have hh : 0 < h := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  set K : ℝ := max (max h ℓ⁻¹) (max (ℓ⁻¹ ^ (n - 1)) (h ^ (n - 1))) + 1 with hKdef
  have hK1 : h ≤ K := by
    have := le_max_left h ℓ⁻¹
    have := le_max_left (max h ℓ⁻¹) (max (ℓ⁻¹ ^ (n - 1)) (h ^ (n - 1)))
    linarith
  have hK2 : ℓ⁻¹ ≤ K := by
    have := le_max_right h ℓ⁻¹
    have := le_max_left (max h ℓ⁻¹) (max (ℓ⁻¹ ^ (n - 1)) (h ^ (n - 1)))
    linarith
  have hK3 : ℓ⁻¹ ^ (n - 1) ≤ K := by
    have := le_max_left (ℓ⁻¹ ^ (n - 1)) (h ^ (n - 1))
    have := le_max_right (max h ℓ⁻¹) (max (ℓ⁻¹ ^ (n - 1)) (h ^ (n - 1)))
    linarith
  have hK4 : h ^ (n - 1) ≤ K := by
    have := le_max_right (ℓ⁻¹ ^ (n - 1)) (h ^ (n - 1))
    have := le_max_right (max h ℓ⁻¹) (max (ℓ⁻¹ ^ (n - 1)) (h ^ (n - 1)))
    linarith
  have hK1' : 1 ≤ K := by
    have := le_max_left h ℓ⁻¹
    have := le_max_left (max h ℓ⁻¹) (max (ℓ⁻¹ ^ (n - 1)) (h ^ (n - 1)))
    rw [hKdef]
    linarith
  refine ⟨K, hK1', ?_⟩
  intro e Q he hQs hlow hup
  set μ : ℝ := 2 * Lam + 1 with hμ
  set Pm : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (innerSL ℝ e).smulRight e with hPmdef
  have hP : ∀ y, Pm y = y - ⟪e, y⟫_ℝ • e := fun y => by simp [Pm]
  set Qm : E →L[ℝ] E := Pm.comp (Q.comp Pm) + μ • (innerSL ℝ e).smulRight e with hQmdef
  have hQm : ∀ y, Qm y = Pm (Q (Pm y)) + (μ * ⟪e, y⟫_ℝ) • e := fun y => by
    simp [Qm, smul_smul]
  have hPe : ∀ y, ⟪Pm y, e⟫_ℝ = 0 := by
    intro y
    rw [hP, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he,
      real_inner_comm e y]
    ring
  have hPsym : ∀ x y, ⟪Pm x, y⟫_ℝ = ⟪x, Pm y⟫_ℝ := by
    intro x y
    rw [hP, hP, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm e x]
    ring
  have hPplane : ∀ y, ⟪y, e⟫_ℝ = 0 → Pm y = y := by
    intro y hy
    rw [hP, real_inner_comm, hy, zero_smul, sub_zero]
  have hPe0 : Pm e = 0 := by
    rw [hP, real_inner_self_eq_norm_sq, he]; simp
  have hsym : LinearMap.IsSymmetric (Qm : E →ₗ[ℝ] E) := by
    intro x y
    simp only [ContinuousLinearMap.coe_coe]
    rw [hQm, hQm, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hPsym (Q (Pm x)) y, hQs (Pm x) (Pm y), hPsym x (Q (Pm y)), real_inner_comm e x]
    ring
  have hn : Module.finrank ℝ E = n := finrank_euclideanSpace_fin
  set b := hsym.eigenvectorBasis hn with hbdef
  set ev := hsym.eigenvalues hn with hevdef
  have heig : ∀ i, Qm (b i) = ev i • b i := fun i => by
    have := hsym.apply_eigenvectorBasis hn i
    exact this
  have hQme : ∀ y, ⟪Qm y, e⟫_ℝ = μ * ⟪e, y⟫_ℝ := by
    intro y
    rw [hQm, inner_add_left, hPe, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    ring
  have hev_e : ∀ i, (ev i - μ) * ⟪e, b i⟫_ℝ = 0 := by
    intro i
    have h1 := hQme (b i)
    rw [heig, real_inner_smul_left, real_inner_comm] at h1
    linarith
  -- the eigenvectors not orthogonal to `e` are `±e`
  have hdich : ∀ i, ⟪e, b i⟫_ℝ ≠ 0 → b i = ⟪e, b i⟫_ℝ • e := by
    intro i hi
    have hevμ : ev i = μ := by
      rcases mul_eq_zero.1 (hev_e i) with h0 | h0
      · linarith
      · exact absurd h0 hi
    have hz : ⟪Pm (b i), e⟫_ℝ = 0 := hPe _
    have h1 : Pm (Qm (b i)) = Pm (Q (Pm (b i))) := by
      rw [hQm, map_add, map_smul, hPe0, smul_zero, add_zero, hPplane _ (hPe _)]
    have h2 : Pm (Qm (b i)) = μ • Pm (b i) := by rw [heig, map_smul, hevμ]
    have h3 : ⟪Q (Pm (b i)), Pm (b i)⟫_ℝ = μ * ‖Pm (b i)‖ ^ 2 := by
      have : ⟪Q (Pm (b i)), Pm (b i)⟫_ℝ = ⟪Pm (Q (Pm (b i))), Pm (b i)⟫_ℝ := by
        rw [hPsym, hPplane _ hz]
      rw [this, ← h1, h2, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have h4 := hup (Pm (b i)) hz
    have hz0 : ‖Pm (b i)‖ ^ 2 = 0 := by
      rw [h3] at h4
      nlinarith [sq_nonneg ‖Pm (b i)‖]
    have hz1 : Pm (b i) = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hz0)
    have hb := hP (b i)
    rw [hz1] at hb
    exact sub_eq_zero.1 hb.symm
  have hexists : ∃ i₀, ⟪e, b i₀⟫_ℝ ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have h0 : ∀ i, ⟪b i, e⟫_ℝ = 0 := fun i => by rw [real_inner_comm]; exact hcon i
    have : e = 0 := by rw [← b.sum_repr' e]; simp [h0]
    rw [this, norm_zero] at he
    exact zero_ne_one he
  obtain ⟨i₀, hi₀⟩ := hexists
  have huniq : ∀ i, i ≠ i₀ → ⟪e, b i⟫_ℝ = 0 := by
    intro i hne
    by_contra hi
    have h1 : ⟪b i, b i₀⟫_ℝ = 0 := b.orthonormal.2 hne
    rw [hdich i hi, hdich i₀ hi₀, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he] at h1
    rcases mul_eq_zero.1 h1 with h0 | h0
    · exact hi h0
    · exact hi₀ (by simpa using h0)
  have hσ : ⟪e, b i₀⟫_ℝ ^ 2 = 1 := by
    have h1 : ‖b i₀‖ = 1 := b.orthonormal.1 i₀
    rw [hdich i₀ hi₀, norm_smul, he, mul_one, Real.norm_eq_abs] at h1
    rw [← sq_abs, h1, one_pow]
  have hbi₀y : ∀ y, ⟪b i₀, y⟫_ℝ = ⟪e, b i₀⟫_ℝ * ⟪e, y⟫_ℝ := by
    intro y
    conv_lhs => rw [hdich i₀ hi₀]
    rw [real_inner_smul_left]
  have hbi₀e : ⟪b i₀, e⟫_ℝ = ⟪e, b i₀⟫_ℝ := real_inner_comm _ _
  -- plane eigenvalues
  have hplane : ∀ i, i ≠ i₀ → 2 * lam ≤ ev i ∧ ev i ≤ 2 * Lam := by
    intro i hne
    have hbe : ⟪b i, e⟫_ℝ = 0 := by rw [real_inner_comm]; exact huniq i hne
    have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hval : ⟪Qm (b i), b i⟫_ℝ = ⟪Q (b i), b i⟫_ℝ := by
      rw [hQm, hPplane _ hbe, inner_add_left, real_inner_smul_left, hPsym, hPplane _ hbe,
        huniq i hne]
      ring
    have hev : ⟪Qm (b i), b i⟫_ℝ = ev i := by
      rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm]; ring
    have h1 := hlow (b i) hbe
    have h2 := hup (b i) hbe
    rw [hnorm, one_pow, mul_one] at h1 h2
    constructor <;> linarith
  have hev_pos : ∀ i, i ≠ i₀ → 0 < ev i := fun i hne => by
    have := (hplane i hne).1; linarith
  -- the diagonal entries
  set P : ℝ := ∏ i ∈ univ.erase i₀, (Real.sqrt (ev i))⁻¹ with hPdef
  have hPpos : 0 < P := Finset.prod_pos fun i hi =>
    inv_pos.2 (Real.sqrt_pos.2 (hev_pos i (ne_of_mem_erase hi)))
  set c : ℝ := P⁻¹ with hcdef
  have hc : 0 < c := inv_pos.2 hPpos
  set s : Fin n → ℝ := fun i => if i = i₀ then c else (Real.sqrt (ev i))⁻¹ with hsdef
  have hs_i₀ : s i₀ = c := by simp [s]
  have hs_ne : ∀ i, i ≠ i₀ → s i = (Real.sqrt (ev i))⁻¹ := fun i hi => by simp [s, hi]
  have hs_pos : ∀ i, 0 < s i := by
    intro i
    by_cases hi : i = i₀
    · rw [hi, hs_i₀]; exact hc
    · rw [hs_ne i hi]; exact inv_pos.2 (Real.sqrt_pos.2 (hev_pos i hi))
  -- bounds on the entries
  have hcard : (univ.erase i₀).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hfac_lo : ∀ i, i ≠ i₀ → ℓ ≤ (Real.sqrt (ev i))⁻¹ := fun i hi =>
    inv_anti₀ (Real.sqrt_pos.2 (hev_pos i hi)) (Real.sqrt_le_sqrt (hplane i hi).2)
  have hfac_hi : ∀ i, i ≠ i₀ → (Real.sqrt (ev i))⁻¹ ≤ h := fun i hi =>
    inv_anti₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt (hplane i hi).1)
  have hP_lo : ℓ ^ (n - 1) ≤ P := by
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hℓ.le) fun i hi => hfac_lo i (ne_of_mem_erase hi)
  have hP_hi : P ≤ h ^ (n - 1) := by
    rw [← hcard, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun i hi => (inv_pos.2 (Real.sqrt_pos.2
      (hev_pos i (ne_of_mem_erase hi)))).le) fun i hi => hfac_hi i (ne_of_mem_erase hi)
  have hs_le : ∀ i, |s i| ≤ K := by
    intro i
    rw [abs_of_pos (hs_pos i)]
    by_cases hi : i = i₀
    · rw [hi, hs_i₀]; change P⁻¹ ≤ K
      exact (inv_anti₀ (pow_pos hℓ _) hP_lo).trans (by rw [← inv_pow]; exact hK3)
    · rw [hs_ne i hi]; exact (hfac_hi i hi).trans hK1
  have hsinv_le : ∀ i, |(s i)⁻¹| ≤ K := by
    intro i
    rw [abs_of_pos (inv_pos.2 (hs_pos i))]
    by_cases hi : i = i₀
    · rw [hi, hs_i₀, hcdef, inv_inv]; exact hP_hi.trans hK4
    · rw [hs_ne i hi, inv_inv]
      refine (Real.sqrt_le_sqrt (hplane i hi).2).trans ?_
      rw [hℓdef, inv_inv] at hK2
      exact hK2
  have hK0 : 0 ≤ K := by linarith
  -- the map
  set Tm := diagOp b s with hTmdef
  set Um := diagOp b (fun i => (s i)⁻¹) with hUmdef
  have hUT : ∀ y, Um (Tm y) = y :=
    diagOp_comp b s _ fun i => inv_mul_cancel₀ (hs_pos i).ne'
  have hTU : ∀ y, Tm (Um y) = y :=
    diagOp_comp b _ s fun i => mul_inv_cancel₀ (hs_pos i).ne'
  set T : E ≃L[ℝ] E := ContinuousLinearEquiv.ofContinuousLinearMap Tm Um
    (ContinuousLinearMap.ext hTU) (ContinuousLinearMap.ext hUT) with hTdef
  have hTapply : ∀ y, T y = Tm y := fun y => rfl
  have hinner : ∀ y, ⟪T y, e⟫_ℝ = c * ⟪y, e⟫_ℝ := by
    intro y
    rw [hTapply, hTmdef, diagOp_apply, sum_inner]
    simp_rw [real_inner_smul_left]
    rw [Finset.sum_eq_single i₀]
    · rw [hbi₀y y, hbi₀e, hs_i₀, real_inner_comm e y]
      linear_combination (c * ⟪e, y⟫_ℝ) * hσ
    · intro i _ hne
      rw [real_inner_comm e (b i), huniq i hne, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  refine ⟨T, c, hc, ?_, hinner, ?_, fun y => ?_, fun x => ?_⟩
  · have hco : (T : E →L[ℝ] E) = Tm := ContinuousLinearMap.ext fun y => rfl
    have hprod : ∏ i ∈ univ.erase i₀, s i = P :=
      Finset.prod_congr rfl fun i hi => hs_ne i (ne_of_mem_erase hi)
    rw [hco, hTmdef, det_diagOp, ← Finset.mul_prod_erase univ s (Finset.mem_univ i₀), hs_i₀, hprod,
      hcdef, inv_mul_cancel₀ hPpos.ne']
    norm_num
  · intro y hy
    have hey : ⟪e, y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hy
    have hy0 : ⟪b i₀, y⟫_ℝ = 0 := by rw [hbi₀y, hey, mul_zero]
    have hTe : ⟪Tm y, e⟫_ℝ = 0 := by rw [← hTapply, hinner, hy, mul_zero]
    have hTe' : ⟪e, Tm y⟫_ℝ = 0 := by rw [real_inner_comm]; exact hTe
    have hQ : ⟪Q (Tm y), Tm y⟫_ℝ = ⟪Qm (Tm y), Tm y⟫_ℝ := by
      rw [hQm, hPplane _ hTe, inner_add_left, real_inner_smul_left, hPsym, hPplane _ hTe, hTe']
      ring
    have hQmT : Qm (Tm y) = ∑ i, (s i * ⟪b i, y⟫_ℝ * ev i) • b i := by
      rw [hTmdef, diagOp_apply, map_sum]
      simp_rw [map_smul, heig, smul_smul]
    rw [hTapply, hQ, hQmT, hTmdef, diagOp_apply, inner_sum_sum, HalfDomainPogorelov.faceQuad_def,
        hy,
      norm_sq_eq_sum b y]
    rw [show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = i₀
    · rw [hi, hy0]; ring
    · rw [hs_ne i hi]
      have hkey : (Real.sqrt (ev i))⁻¹ ^ 2 * ev i = 1 := by
        rw [inv_pow, Real.sq_sqrt (hev_pos i hi).le, inv_mul_cancel₀ (hev_pos i hi).ne']
      linear_combination (⟪b i, y⟫_ℝ ^ 2) * hkey
  · rw [hTapply]; exact norm_diagOp_le b s hK0 hs_le y
  · have hsx : T.symm x = Um x := by
      rw [ContinuousLinearEquiv.symm_apply_eq, hTapply, hTU]
    rw [hsx]
    exact norm_diagOp_le b _ hK0 hsinv_le x

end MongeAmpere.HalfDomainViscosity

end
