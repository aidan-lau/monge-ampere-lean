/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.HigherRegularity.HolderProducts
import MongeAmpere.Basic.HessianEntries
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Composition with the finite-regularity boundary chart -/

public section

open Set Filter
open scoped Topology NNReal ENNReal ContDiff

namespace MongeAmpere

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem holderNormLE_zero_iff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {α C : ℝ≥0} (hα : 0 < α) :
    HolderNormLE 0 α U f C ↔ (∀ x ∈ U, ‖f x‖ ≤ C) ∧ HolderOnWith C α f U := by
  have hi := (continuousMultilinearCurryFin0 ℝ E F).symm.isometry
  constructor
  · intro h
    refine ⟨fun x hx => by simpa only [norm_iteratedFDeriv_zero] using h.2.1 0 le_rfl x hx,
      fun x hx y hy => ?_⟩
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, hi.edist_eq]
      using h.2.2.edist_le hx hy
  · rintro ⟨hNorm, hH⟩
    refine ⟨contDiffOn_zero.2 (hH.continuousOn hα), fun j hj x hx => ?_,
      fun x hx y hy => ?_⟩
    · obtain rfl : j = 0 := Nat.le_zero.1 hj
      simpa only [norm_iteratedFDeriv_zero] using hNorm x hx
    · simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, hi.edist_eq]
        using hH.edist_le hx hy

private theorem exists_holderNormLE_succ_of_fderiv
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {f : E → F} {j : ℕ} {α K B : ℝ≥0}
    (hc : ContDiffOn ℝ (j + 1 : ℕ) f U) (hB : ∀ x ∈ U, ‖f x‖ ≤ B)
    (hD : HolderNormLE j α U (fderiv ℝ f) K) : ∃ C, HolderNormLE (j + 1) α U f C := by
  let C := max B K
  have hBK : (B : ℝ) ≤ C := by exact_mod_cast le_max_left B K
  have hKC : (K : ℝ) ≤ C := by exact_mod_cast le_max_right B K
  refine ⟨C, hc, fun m hm x hx => ?_, fun x hx y hy => ?_⟩
  · cases m with
    | zero => simpa only [norm_iteratedFDeriv_zero] using (hB x hx).trans hBK
    | succ k =>
      rw [← norm_iteratedFDeriv_fderiv]
      exact (hD.2.1 k (Nat.le_of_succ_le_succ hm) x hx).trans hKC
  · let L := (continuousMultilinearCurryRightEquiv' ℝ j E F).symm
    have he (x : E) : iteratedFDeriv ℝ (j + 1) f x =
        L (iteratedFDeriv ℝ j (fderiv ℝ f) x) := iteratedFDeriv_succ_eq_comp_right
    rw [he x, he y, L.isometry.edist_eq]
    exact (hD.2.2.mono_const (le_max_right B K)).edist_le hx hy

/-- Bounded Hölder norms are preserved by a continuous bilinear map on an open, bounded
and convex chart domain. -/
theorem exists_holderNormLE_bilinear (m : ℕ)
    {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {U : Set E} (hU : IsOpen U) (hc : Convex ℝ U) (hb : Bornology.IsBounded U)
    {α K C : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {f : E → F} {g : E → G} (hf : HolderNormLE m α U f K) (hg : HolderNormLE m α U g C)
    (L : F →L[ℝ] G →L[ℝ] H) : ∃ B, HolderNormLE m α U (fun x => L (f x) (g x)) B := by
  induction m generalizing F G H K C with
  | zero =>
    obtain ⟨hF, hFH⟩ := (holderNormLE_zero_iff hα.1).1 hf
    obtain ⟨hG, hGH⟩ := (holderNormLE_zero_iff hα.1).1 hg
    let B := 2 * ‖L‖₊ * K * C
    have hB : (B : ℝ) = 2 * ‖L‖ * (K : ℝ) * (C : ℝ) := by simp [B]
    have hn (a : F) (b : G) : ‖L a b‖ ≤ ‖L‖ * ‖a‖ * ‖b‖ :=
      ((L a).le_opNorm b).trans (mul_le_mul_of_nonneg_right (L.le_opNorm a) (norm_nonneg _))
    refine ⟨B, (holderNormLE_zero_iff hα.1).2 ⟨fun x hx => ?_,
      holderOnWith_of_forall_dist_le fun x hx y hy => ?_⟩⟩
    · refine (hn _ _).trans ?_
      rw [hB]
      have h := mul_le_mul (mul_le_mul_of_nonneg_left (hF x hx) (norm_nonneg L))
        (hG x hx) (norm_nonneg _) (by positivity)
      exact h.trans (by
        nlinarith [mul_nonneg (mul_nonneg (norm_nonneg L) K.coe_nonneg) C.coe_nonneg])
    · have he : L (f x) (g x) - L (f y) (g y) =
          L (f x) (g x - g y) + L (f x - f y) (g y) := by
        simp only [map_sub, sub_apply]
        abel
      rw [dist_eq_norm, he, hB]
      have hfx := hFH.dist_le hx hy
      have hgx := hGH.dist_le hx hy
      rw [dist_eq_norm] at hfx hgx
      calc
        _ ≤ ‖L (f x) (g x - g y)‖ + ‖L (f x - f y) (g y)‖ := norm_add_le _ _
        _ ≤ ‖L‖ * ‖f x‖ * ‖g x - g y‖ + ‖L‖ * ‖f x - f y‖ * ‖g y‖ :=
          add_le_add (hn _ _) (hn _ _)
        _ ≤ ‖L‖ * (K : ℝ) * ((C : ℝ) * dist x y ^ (α : ℝ)) +
            ‖L‖ * ((K : ℝ) * dist x y ^ (α : ℝ)) * (C : ℝ) := by
          exact add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left (hF x hx) (norm_nonneg L)) hgx
              (norm_nonneg _) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left hfx (norm_nonneg L)) (hG y hy)
              (norm_nonneg _) (by positivity))
        _ = _ := by ring
  | succ m ih =>
    obtain ⟨K', hf'⟩ := exists_holderNormLE_pred_of_holderNormLE_succ hU hc hb hα hf
    obtain ⟨C', hg'⟩ := exists_holderNormLE_pred_of_holderNormLE_succ hU hc hb hα hg
    have hdf := hf.fderiv_of_isOpen hU (j := m)
    have hdg := hg.fderiv_of_isOpen hU (j := m)
    obtain ⟨R, hR⟩ := ih hf' hdg (L.precompR E)
    obtain ⟨S, hS⟩ := ih hdf hg' (L.precompL E)
    let Q (x : E) := L (f x) (g x)
    have hd : HolderNormLE m α U (fderiv ℝ Q) (R + S) := by
      refine holderNormLE_congr_of_isOpen hU (hR.fun_add_of_isOpen hU hS) fun x hx => ?_
      exact (L.fderiv_of_bilinear
        (((hf.1 x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
        (((hg.1 x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))).symm
    have hQ : ContDiffOn ℝ (m + 1 : ℕ) Q U := (L.contDiff.comp_contDiffOn hf.1).clm_apply hg.1
    have hB (x : E) (hx : x ∈ U) : ‖Q x‖ ≤ (‖L‖₊ * K * C : ℝ≥0) := by
      have hf0 := hf.2.1 0 (Nat.zero_le _) x hx
      have hg0 := hg.2.1 0 (Nat.zero_le _) x hx
      rw [norm_iteratedFDeriv_zero] at hf0 hg0
      rw [NNReal.coe_mul, NNReal.coe_mul, coe_nnNorm]
      exact ((L (f x)).le_opNorm (g x)).trans
        (mul_le_mul ((L.le_opNorm (f x)).trans (mul_le_mul_of_nonneg_left hf0 (norm_nonneg L)))
          hg0 (norm_nonneg _) (by positivity))
    exact exists_holderNormLE_succ_of_fderiv hQ hB hd

/-- Bounded Hölder estimates transfer through the forward chart. The induction uses
the derivative chain rule and continuous bilinear composition of linear maps. -/
theorem exists_holderNormLE_comp (m : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hc : Convex ℝ V)
    (hb : Bornology.IsBounded V) {α K C L : ℝ≥0} (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    {f : E → F} {φ : E → E} (hf : HolderNormLE m α U f K) (hφ : HolderNormLE m α V φ C)
    (hmap : MapsTo φ V U) (hLip : LipschitzOnWith L φ V) :
    ∃ B, HolderNormLE m α V (f ∘ φ) B := by
  induction m generalizing F K C with
  | zero =>
    obtain ⟨hB, hH⟩ := (holderNormLE_zero_iff hα.1).1 hf
    let B := max K (K * L ^ (α : ℝ))
    refine ⟨B, (holderNormLE_zero_iff hα.1).2 ⟨fun x hx => ?_, ?_⟩⟩
    · exact (hB _ (hmap hx)).trans (by exact_mod_cast le_max_left K (K * L ^ (α : ℝ)))
    · have h := hH.comp hLip.holderOnWith hmap
      rw [mul_one] at h
      exact h.mono_const (le_max_right _ _)
  | succ m ih =>
    have hf' := hf.fderiv_of_isOpen hU (j := m)
    have hφ' := hφ.fderiv_of_isOpen hV (j := m)
    obtain ⟨C', hC'⟩ := exists_holderNormLE_pred_of_holderNormLE_succ hV hc hb hα hφ
    obtain ⟨K', hK'⟩ := ih hf' hC'
    obtain ⟨D, hD⟩ := exists_holderNormLE_bilinear m hV hc hb hα hK' hφ'
      (ContinuousLinearMap.compL ℝ E E F)
    have hD' := holderNormLE_congr_of_isOpen hV hD fun x hx => by
      have hfx := ((hf.1 _ (hmap hx)).contDiffAt (hU.mem_nhds (hmap hx))).differentiableAt (by simp)
      have hφx := ((hφ.1 _ hx).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
      exact (fderiv_comp x hfx hφx).symm
    have hB (x : E) (hx : x ∈ V) : ‖(f ∘ φ) x‖ ≤ (K : ℝ) := by
      simpa only [norm_iteratedFDeriv_zero, Function.comp_apply] using
        hf.2.1 0 (Nat.zero_le _) (φ x) (hmap hx)
    exact exists_holderNormLE_succ_of_fderiv (hf.1.comp hφ.1 hmap) hB hD'

end MongeAmpere

end
