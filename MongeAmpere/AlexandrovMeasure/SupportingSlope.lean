/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.C1Alpha.SectionDefs
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Supporting slopes of finite convex functions
-/

public section

namespace MongeAmpere

open Set
open scoped InnerProductSpace

/-- At any point of an open convex domain, a finite convex function has a
supporting slope. Separate the strict epigraph from the graph point and use
the positivity of the vertical component to normalize the separating form. -/
theorem exists_supportingSlope {n : ℕ} {D : Set (Space n)} {u : Space n → ℝ}
    (hD : IsOpen D) (hu : ConvexOn ℝ D u) {x : Space n} (hx : x ∈ D) :
    ∃ p : Space n, ∀ y ∈ D, u x + ⟪p, y - x⟫_ℝ ≤ u y := by
  let E : Set (Space n × ℝ) := {z | z.1 ∈ D ∧ u z.1 < z.2}
  have hE : IsOpen E := by
    have hf : ContinuousOn (fun z : Space n × ℝ ↦ u z.1) (Prod.fst ⁻¹' D) :=
      (hu.continuousOn hD).comp continuous_fst.continuousOn fun _ hz ↦ hz
    simpa only [E, Set.inter_def, Set.mem_preimage, Set.mem_Iio, Pi.sub_apply, sub_neg] using
      (hf.sub continuous_snd.continuousOn).isOpen_inter_preimage
        (hD.preimage continuous_fst) (isOpen_Iio (a := (0 : ℝ)))
  have hxE : (x, u x) ∉ E := fun h ↦ lt_irrefl _ h.2
  obtain ⟨F, hsep⟩ := geometric_hahn_banach_point_open hu.convex_strict_epigraph hE hxE
  let g : StrongDual ℝ (Space n) := F.comp (ContinuousLinearMap.inl ℝ (Space n) ℝ)
  let c : ℝ := F (0, 1)
  have hsplit (y : Space n) (t : ℝ) : F (y, t) = g y + c * t := by
    rw [show (y, t) = (y, 0) + t • ((0, 1) : Space n × ℝ) by ext <;> simp,
      map_add, map_smul, smul_eq_mul, mul_comm t]
    rfl
  have hc : 0 < c := by
    have h := hsep (x, u x + 1) ⟨hx, lt_add_one _⟩
    simp only [hsplit] at h
    linarith
  have hle (y : Space n) (hy : y ∈ D) : g x + c * u x ≤ g y + c * u y := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have h := hsep (y, u y + ε / c) ⟨hy, lt_add_of_pos_right _ (div_pos hε hc)⟩
    have hcancel : c * (ε / c) = ε := by rw [mul_comm c, div_mul_cancel₀ _ hc.ne']
    simp only [hsplit, mul_add, hcancel] at h
    linarith
  let p := (InnerProductSpace.toDual ℝ (Space n)).symm ((-c⁻¹) • g)
  refine ⟨p, fun y hy ↦ ?_⟩
  have hinner : ⟪p, y - x⟫_ℝ = (-c⁻¹) * (g y - g x) := by
    dsimp only [p]
    rw [InnerProductSpace.toDual_symm_apply, smul_apply, map_sub, smul_eq_mul]
  rw [hinner]
  apply (mul_le_mul_iff_right₀ hc).mp
  have hcancel : c * ((-c⁻¹) * (g y - g x)) = -(g y - g x) := by
    field_simp
  rw [mul_add, hcancel]
  linarith [hle y hy]

end MongeAmpere
