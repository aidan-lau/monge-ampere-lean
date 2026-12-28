/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.InteriorC2Alpha.Applications.AffineTransport
public import MongeAmpere.Compat.Measure
public import MongeAmpere.Compat.Holder
public import MongeAmpere.Defs.IsMongeAmpereMeasure
public import MongeAmpere.Statements.InteriorW2p.ExistsHasC2AlphaBoundOfHolderDensity
public import MongeAmpere.Statements.Classical.ExistsUniqueSmoothDirichlet
public import MongeAmpere.Viscosity.Alexandrov.ViscosityIffWeak
public import MongeAmpere.Section.NearUnitDensity.CompactContainment
public import MongeAmpere.Viscosity.VariableDensity
public import MongeAmpere.Elliptic.LinearDirichlet.PolynomialApproximation

/-!
# Caffarelli's interior `C^{2,γ}` estimate in dimension `n ≥ 2` from the `MongeAmpere` library

Adapter core for `exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure`. The library's Theorem 2
(`MongeAmpere.exists_hasC2AlphaBound_of_holder_density`) is stated for viscosity solutions on
normalized domains `B_1 ⊆ Ω ⊆ B_n`, with data continuous and Hölder up to `∂Ω`. Steps:

1. Alexandrov ⇒ viscosity: `detHessianFun_iff_isWeakMASolution`, whose premise is
   the proved `existsUnique_smooth_dirichlet`;
2. Hölder extension of `F` to the whole space (`CAlphaBound.exists_extension`),
   clamped to `[λ, Λ]`;
3. John normalization `T x = A x + b` of `G` (`exists_normalization_of_isOpen`),
   with `‖A‖ ≤ 4n`, `‖A⁻¹‖ ≤ 4D` and `det A` bounded above and below (`abs_det_le`); the
   viscosity inequalities are transported by `detHessianGEFun_affine_image`;
4. Theorem 2 on `T(G)` with `ρ = min (ϱ / 4D) (1/2)`, pulled back by `D²V = Aᵀ D²Ṽ(T·) A`.

* `InteriorC2Alpha.core`: for `n ≥ 2`, `C²` regularity at, and the Hessian and Hölder bounds
  between, points at distance `> ϱ` from `∂G`, with `C = C(n, λ, Λ, γ, D, ϱ, K)`.
-/

public section

open MeasureTheory Set Metric
open scoped NNReal ENNReal ContDiff InnerProductSpace

namespace MongeAmpere.InteriorC2Alpha

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- Alexandrov solutions with continuous positive density are viscosity solutions. -/
theorem detHessianFun_of_isMongeAmpereMeasure [NeZero n] {G : Set (E n)} {V F : (E n) → ℝ}
    (hG : IsOpen G) (hV : ConvexOn ℝ G V) (hFc : ContinuousOn F G) (hFpos : ∀ x ∈ G, 0 < F x)
    (hMA : IsMongeAmpereMeasure G V (volume.withDensity fun x => ENNReal.ofReal (F x))) :
    MongeAmpere.DetHessianGEFun G V F ∧ MongeAmpere.DetHessianLEFun G V F :=
  (MongeAmpere.detHessianFun_iff_isWeakMASolution
    (fun hU _ hΛ _ hg => MongeAmpere.existsUnique_smooth_dirichlet hU hΛ hg) hG hV hFc
    hFpos).2 (Compat.isMongeAmpereMeasure_withDensity_iff_isWeakMASolution.1 hMA)

theorem detHessianGEFun_congr {G : Set (E n)} {V F F' : (E n) → ℝ}
    (h : MongeAmpere.DetHessianGEFun G V F) (hFF' : EqOn F F' G) :
    MongeAmpere.DetHessianGEFun G V F' := fun x hx φ hφ hmax => by
  rw [← hFF' hx]; exact h x hx φ hφ hmax

theorem detHessianLEFun_congr {G : Set (E n)} {V F F' : (E n) → ℝ}
    (h : MongeAmpere.DetHessianLEFun G V F) (hFF' : EqOn F F' G) :
    MongeAmpere.DetHessianLEFun G V F' := by
  intro x hx φ hφ hloc hmin
  rw [← hFF' hx]
  exact h x hx φ hφ hloc hmin

/-- Hölder extension of `F` from `G` to the whole space, clamped to `[λ, Λ]`. -/
theorem exists_clamped_extension {G : Set (E n)} {F : (E n) → ℝ} {lam Λ : ℝ} {γ K : ℝ≥0}
    (hγ : γ ∈ Ioo (0 : ℝ≥0) 1) (hlamΛ : lam ≤ Λ) (hF : HolderNormLE 0 γ G F K)
    (hb : ∀ x ∈ G, lam ≤ F x ∧ F x ≤ Λ) :
    ∃ Fb : (E n) → ℝ, EqOn F Fb G ∧ (∀ x, lam ≤ Fb x ∧ Fb x ≤ Λ) ∧
      ∀ x y, |Fb x - Fb y| ≤ K * dist x y ^ (γ : ℝ) := by
  have hγ0 : (0 : ℝ) < γ := by exact_mod_cast hγ.1
  have hγ1 : (γ : ℝ) ≤ 1 := by exact_mod_cast hγ.2.le
  have hCA : MongeAmpere.CAlphaBound G F γ K := fun x hx y hy =>
    ⟨by simpa [Real.norm_eq_abs] using (Compat.holderNormLE_zero_iff.1 hF).2.1 x hx,
      Compat.abs_sub_le_of_holderNormLE_zero hF hx hy⟩
  obtain ⟨g, hg, hFg⟩ := hCA.exists_extension hγ0 hγ1 K.coe_nonneg
  refine ⟨fun x => max (min (g x) Λ) lam, fun x hx => ?_, fun x => ⟨le_max_right _ _, ?_⟩,
    fun x y => ?_⟩
  · simp only
    rw [← hFg hx, min_eq_left (hb x hx).2, max_eq_left (hb x hx).1]
  · exact max_le (min_le_right _ _) hlamΛ
  · refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
    exact (hg x (mem_univ x) y (mem_univ y)).2

/-- Convexity is preserved by composition with an affine map sending `s'` into `s`. -/
theorem convexOn_comp_affine {s s' : Set (E n)} {V : (E n) → ℝ} (hV : ConvexOn ℝ s V)
    (hs' : Convex ℝ s') (A : (E n) ≃L[ℝ] (E n)) (b : E n)
    (hmap : ∀ X ∈ s', A.symm (X - b) ∈ s) : ConvexOn ℝ s' fun X => V (A.symm (X - b)) := by
  refine ⟨hs', fun X hX Y hY α β hα hβ hαβ => ?_⟩
  have h := hV.2 (hmap X hX) (hmap Y hY) hα hβ hαβ
  have e : A.symm (α • X + β • Y - b) = α • A.symm (X - b) + β • A.symm (Y - b) := by
    obtain rfl : α = 1 - β := by linarith
    simp only [map_sub, map_add, map_smul]
    module
  simp only [smul_eq_mul] at h ⊢
  rw [e]
  exact h

/-- `dist p q ≤ c dist x y` with `c ≥ 1` and `0 < γ ≤ 1` gives
`dist p q ^ γ ≤ c dist x y ^ γ`. -/
theorem rpow_dist_le {X : Type*} [PseudoMetricSpace X] {p q x y : X} {c γ : ℝ} (hc : 1 ≤ c)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (h : dist p q ≤ c * dist x y) :
    dist p q ^ γ ≤ c * dist x y ^ γ :=
  calc _ ≤ (c * dist x y) ^ γ := Real.rpow_le_rpow dist_nonneg h hγ0.le
    _ = c ^ γ * dist x y ^ γ := Real.mul_rpow (by positivity) dist_nonneg
    _ ≤ c * dist x y ^ γ := mul_le_mul_of_nonneg_right
        (by simpa using Real.rpow_le_rpow_of_exponent_le hc hγ1)
        (Real.rpow_nonneg dist_nonneg _)

end MongeAmpere.InteriorC2Alpha

end
