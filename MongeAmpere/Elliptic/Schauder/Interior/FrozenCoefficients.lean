/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Schauder.Interior.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import MongeAmpere.InteriorC2Alpha.LinearizedCoefficients

/-!
# Freezing the coefficients

Infrastructure for the interior Schauder estimate (F9) (`w2p:F:schauder`): the operator
`matOp A : v ↦ A v` of a symmetric `θ`-elliptic matrix, its inverse `S` in the form used by the
mean-value kernels, the identity `L_{matOp A} g = ∑ᵢⱼ A_ij D_ij g`, and the Hölder bound of the
frozen remainder `L_{a(x)} g (p) = ∑ᵢⱼ (a_ij(x) - a_ij(p)) D_ij g (p)` when `a_ij D_ij g = 0`.

## Main results

* `matOp`, `apply_matOp_sum`, `exists_inv_matOp`.
* `abs_coeff_sub_le`: `|a_ij(y) - a_ij(z)| ≤ θ⁻¹ |y - z|^β` from the three-point hypothesis.
* `abs_opL_matOp_sub_le`: the Hölder bound of the frozen remainder.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric
open scoped InnerProductSpace

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- The operator `v ↦ A v` of a matrix. -/
noncomputable def matOp (A : Matrix (Fin n) (Fin n) ℝ) : (E n) →L[ℝ] (E n) :=
  ∑ i, ∑ j, A i j • (EuclideanSpace.proj j).smulRight (stdE i)

theorem matOp_apply (A : Matrix (Fin n) (Fin n) ℝ) (v : E n) :
    matOp A v = ∑ i, ∑ j, (A i j * v j) • stdE i := by
  simp [matOp, mul_smul]

theorem inner_matOp (A : Matrix (Fin n) (Fin n) ℝ) (v w : E n) :
    ⟪matOp A v, w⟫_ℝ = ∑ i, ∑ j, A i j * v j * w i := by
  rw [matOp_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, EuclideanSpace.inner_single_left]
  simp

theorem apply_matOp_sum (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) :
    ∑ i, B (stdE i) (matOp A (stdE i)) = ∑ i, ∑ j, A i j * B (stdE i) (stdE j) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matOp_apply, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [hA.apply k i]
  · intro b _ hb; simp [hb]
  · simp

/-- The frozen operator and the inverse used by the mean-value kernels. -/
theorem exists_inv_matOp {θ : ℝ} (hθ : 0 < θ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hell : ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j ∧
      ∑ i, ∑ j, A i j * ξ i * ξ j ≤ θ⁻¹ * ‖ξ‖ ^ 2) :
    ∃ S : (E n) →L[ℝ] (E n), IsSymmElliptic θ S ∧ ‖S‖ ≤ θ⁻¹ ∧ ∀ z, matOp A (S z) = z := by
  have hq : ∀ v : E n, ⟪matOp A v, v⟫_ℝ = ∑ i, ∑ j, A i j * v i * v j := by
    intro v; rw [inner_matOp]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hT : IsEllipticOp θ (matOp A) := by
    refine ⟨fun u v => ?_, fun v => by rw [hq]; exact hell v⟩
    rw [real_inner_comm (matOp A v) u, inner_matOp, inner_matOp, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hA.apply i j]; ring
  obtain ⟨S, hST, hTS⟩ := hT.exists_inv hθ
  refine ⟨S, ⟨inner_inv_symm hT.1 hST hTS, inner_inv_bounds hθ hT.1 hT.2 hST hTS⟩,
    norm_inv_le hθ hT.2 hTS, fun z => ?_⟩
  have := congrArg (fun L : (E n) →L[ℝ] (E n) => L z) hTS
  simpa using this

/-- Hölder bound for a coefficient from the three-point hypothesis of (F9). -/
theorem abs_coeff_sub_le {Ω : Set (E n)} {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {θ β : ℝ}
    (hβ : 0 < β)
    (h3 : ∀ i j, ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω, |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹)
    {i j : Fin n} {y z : E n} (hy : y ∈ Ω) (hz : z ∈ Ω) :
    |a y i j - a z i j| ≤ θ⁻¹ * ‖y - z‖ ^ β := by
  have h := h3 i j y hy y hy z hz
  by_cases hyz : y = z
  · subst hyz
    simp only [sub_self, abs_zero, norm_zero]
    have : 0 ≤ θ⁻¹ := (abs_nonneg _).trans (by simpa using h)
    rw [Real.zero_rpow hβ.ne', mul_zero]
  · have hd : 0 < dist y z ^ β := Real.rpow_pos_of_pos (dist_pos.2 hyz) _
    have : |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹ := by linarith [abs_nonneg (a y i j)]
    rw [div_le_iff₀ hd] at this
    rwa [dist_eq_norm] at this

theorem abs_apply_unit_le (B : (E n) →L[ℝ] (E n) →L[ℝ] ℝ) (i j : Fin n) :
    |B (stdE i) (stdE j)| ≤ ‖B‖ := by
  have h1 : ‖stdE (n := n) i‖ = 1 := by simp [stdE]
  have h2 : ‖stdE (n := n) j‖ = 1 := by simp [stdE]
  rw [← Real.norm_eq_abs]
  calc ‖B (stdE i) (stdE j)‖ ≤ ‖B (stdE i)‖ * ‖stdE (n := n) j‖ := (B (stdE i)).le_opNorm _
    _ ≤ ‖B‖ * ‖stdE (n := n) i‖ * ‖stdE (n := n) j‖ :=
        mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ = ‖B‖ := by rw [h1, h2, mul_one, mul_one]

/-- Hölder bound for the frozen remainder `L_{a(x)} g = (a(x) - a) : D²g`. -/
theorem abs_opL_matOp_sub_le {Ω : Set (E n)} {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {θ β : ℝ}
    (hβ : 0 < β)
    (h3 : ∀ i j, ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ z ∈ Ω, |a x i j| + |a y i j - a z i j| / dist y z ^ β ≤ θ⁻¹)
    (hθ : 0 < θ) {g : (E n) → ℝ} {x : E n} {ρ₁ H S₂ : ℝ} (hxΩ : x ∈ Ω) (hBΩ : ball x ρ₁ ⊆ Ω)
    (hA : (a x).IsSymm)
    (heq : ∀ p ∈ ball x ρ₁,
      ∑ i, ∑ j, a p i j * fderiv ℝ (fderiv ℝ g) p (stdE i) (stdE j) = 0)
    (hH : ∀ p ∈ ball x ρ₁, ∀ q ∈ ball x ρ₁,
      ‖fderiv ℝ (fderiv ℝ g) p - fderiv ℝ (fderiv ℝ g) q‖ ≤ H * ‖p - q‖ ^ β)
    (hS₂ : ∀ p ∈ ball x ρ₁, ‖fderiv ℝ (fderiv ℝ g) p‖ ≤ S₂) :
    ∀ p ∈ ball x ρ₁, ∀ q ∈ ball x ρ₁, |opL (matOp (a x)) g p - opL (matOp (a x)) g q| ≤
      (n * n * (θ⁻¹ * ρ₁ ^ β * H + θ⁻¹ * S₂)) * ‖p - q‖ ^ β := by
  intro p hp q hq
  set D : (E n) → Fin n → Fin n → ℝ := fun p i j => fderiv ℝ (fderiv ℝ g) p (stdE i) (stdE j)
    with hD
  have hθ0 : 0 ≤ θ⁻¹ := inv_nonneg.2 hθ.le
  have hopL : ∀ r ∈ ball x ρ₁, opL (matOp (a x)) g r =
      ∑ i, ∑ j, (a x i j - a r i j) * D r i j := by
    intro r hr
    rw [opL, apply_matOp_sum _ hA]
    have := heq r hr
    simp only [hD, sub_mul, Finset.sum_sub_distrib, this, sub_zero]
  have hterm : ∀ i j, |(a x i j - a p i j) * D p i j - (a x i j - a q i j) * D q i j| ≤
      (θ⁻¹ * ρ₁ ^ β * H + θ⁻¹ * S₂) * ‖p - q‖ ^ β := by
    intro i j
    have e1 : (a x i j - a p i j) * D p i j - (a x i j - a q i j) * D q i j =
        (a x i j - a p i j) * (D p i j - D q i j) + (a q i j - a p i j) * D q i j := by ring
    have hpΩ := hBΩ hp
    have hqΩ := hBΩ hq
    have b1 : |a x i j - a p i j| ≤ θ⁻¹ * ρ₁ ^ β := by
      refine (abs_coeff_sub_le hβ h3 hxΩ hpΩ).trans (mul_le_mul_of_nonneg_left ?_ hθ0)
      rw [mem_ball, dist_eq_norm] at hp
      rw [norm_sub_rev]
      exact Real.rpow_le_rpow (norm_nonneg _) hp.le hβ.le
    have b2 : |D p i j - D q i j| ≤ H * ‖p - q‖ ^ β := by
      have := abs_apply_unit_le (fderiv ℝ (fderiv ℝ g) p - fderiv ℝ (fderiv ℝ g) q) i j
      simp only [sub_apply] at this
      exact this.trans (hH p hp q hq)
    have b3 : |a q i j - a p i j| ≤ θ⁻¹ * ‖p - q‖ ^ β := by
      rw [norm_sub_rev]; exact abs_coeff_sub_le hβ h3 hqΩ hpΩ
    have b4 : |D q i j| ≤ S₂ := (abs_apply_unit_le _ i j).trans (hS₂ q hq)
    rw [e1]
    have hpq : 0 ≤ ‖p - q‖ ^ β := Real.rpow_nonneg (norm_nonneg _) _
    calc _ ≤ |a x i j - a p i j| * |D p i j - D q i j| + |a q i j - a p i j| * |D q i j| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (θ⁻¹ * ρ₁ ^ β) * (H * ‖p - q‖ ^ β) + (θ⁻¹ * ‖p - q‖ ^ β) * S₂ := by
          gcongr
          · exact (abs_nonneg _).trans b1
      _ = _ := by ring
  rw [hopL p hp, hopL q hq, ← Finset.sum_sub_distrib]
  calc |∑ i, (∑ j, (a x i j - a p i j) * D p i j - ∑ j, (a x i j - a q i j) * D q i j)|
      ≤ ∑ i, |∑ j, ((a x i j - a p i j) * D p i j - (a x i j - a q i j) * D q i j)| := by
        refine (Finset.abs_sum_le_sum_abs (fun i => ∑ j, (a x i j - a p i j) * D p i j -
          ∑ j, (a x i j - a q i j) * D q i j) Finset.univ).trans_eq ?_
        simp only [Finset.sum_sub_distrib]
    _ ≤ ∑ i, ∑ j, |(a x i j - a p i j) * D p i j - (a x i j - a q i j) * D q i j| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs
          (fun j => (a x i j - a p i j) * D p i j - (a x i j - a q i j) * D q i j) Finset.univ
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (θ⁻¹ * ρ₁ ^ β * H + θ⁻¹ * S₂) * ‖p - q‖ ^ β :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by simp; ring

end MongeAmpere

end
