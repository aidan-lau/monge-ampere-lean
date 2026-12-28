/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import MongeAmpere.Convex.AffineNormalization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Local `C^{2,α}` bounds: affine changes of variables and patching

Bookkeeping for Theorem L (`w2p:thm:L#part-b`, `w2p:thm:L#n1`): the `C^{2,α}` bound of Theorem 2 for
`ũ = c₀ (u - ℓ - h) ∘ T⁻¹` passes back to `u` near `x₀`, and local bounds near every point of the
compact closure of `V` give a bound on `V` (left implicit in `w2p:thm:L#part-b`: finite cover,
Hölder estimate across different neighbourhoods by a Lebesgue number).

## Main results

* `LocC2Alpha N u α`: `u` is `C²` on the open set `N` with `D²u` `α`-Hölder there.
* `locC2Alpha_affine_comp`: `x ↦ c u(A x + b) + ⟪p, x⟫ + a` from a `C^{2,α}` bound of `u` on
  `T '' N`.
* `exists_hasC2AlphaBound_of_forall_mem_compact`: patching.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped InnerProductSpace

variable {n : ℕ}

/-- `u` is `C²` on the open set `N` and `D²u` is `α`-Hölder on `N` with some constant. -/
def LocC2Alpha (N : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : ℝ) : Prop :=
  IsOpen N ∧ ContDiffOn ℝ 2 u N ∧ ∃ C : ℝ, ∀ x ∈ N, ∀ y ∈ N,
    ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤ C * dist x y ^ α

/-- An affine change of variables `w x = c g(A x + b) + ⟪p, x⟫ + a` of a function with a
`C^{2,α}` bound on `T '' N` is `C²` on `N` with `α`-Hölder second derivative. -/
theorem locC2Alpha_affine_comp {N : Set (EuclideanSpace ℝ (Fin n))} (hN : IsOpen N)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {α C : ℝ} (hα : 0 ≤ α)
    (hg : MongeAmpere.HasC2AlphaBound ((fun x => A x + b) '' N) g α C) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) (a : ℝ) :
    LocC2Alpha N (fun x => c * g (A x + b) + (⟪p, x⟫_ℝ + a)) α := by
  set T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x => A x + b with hT
  set A' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := A.toContinuousLinearMap
  obtain ⟨hTo, hg2, hgb⟩ := hg
  have hTc : ContDiff ℝ 2 T := A'.contDiff.add contDiff_const
  have hmaps : MapsTo T N (T '' N) := mapsTo_image T N
  have hTx : ∀ x ∈ N, T '' N ∈ 𝓝 (T x) := fun x hx => hTo.mem_nhds (mem_image_of_mem T hx)
  have hgd : ∀ x ∈ N, DifferentiableAt ℝ g (T x) := fun x hx =>
    ((hg2.differentiableOn (by norm_num)) (T x) (mem_image_of_mem T hx)).differentiableAt
      (hTx x hx)
  have hg1 : ContDiffOn ℝ 1 (fderiv ℝ g) (T '' N) := hg2.fderiv_of_isOpen hTo (by norm_num)
  have hgdd : ∀ x ∈ N, DifferentiableAt ℝ (fderiv ℝ g) (T x) := fun x hx =>
    ((hg1.differentiableOn (by norm_num)) (T x) (mem_image_of_mem T hx)).differentiableAt
      (hTx x hx)
  have hTd : ∀ x, HasFDerivAt T A' x := fun x => A'.hasFDerivAt.add_const b
  set Φ : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ).flip A'
  have hΦ : ∀ L, Φ L = L.comp A' := fun L => rfl
  have h1 : ∀ x ∈ N, HasFDerivAt (fun x => c * g (A x + b) + (⟪p, x⟫_ℝ + a))
      (c • Φ (fderiv ℝ g (T x)) + innerSL ℝ p) x := fun x hx => by
    have hgx : HasFDerivAt (fun x => g (T x)) ((fderiv ℝ g (T x)).comp A') x :=
      (hgd x hx).hasFDerivAt.comp x (hTd x)
    have hin : HasFDerivAt (fun x => ⟪p, x⟫_ℝ + a) (innerSL ℝ p) x :=
      ((innerSL ℝ p).hasFDerivAt).add_const a
    exact (hgx.const_mul c).add hin
  have hfd : ∀ x ∈ N, fderiv ℝ (fderiv ℝ (fun x => c * g (A x + b) + (⟪p, x⟫_ℝ + a))) x =
      c • (Φ.comp ((fderiv ℝ (fderiv ℝ g) (T x)).comp A')) := fun x hx => by
    have hev : fderiv ℝ (fun x => c * g (A x + b) + (⟪p, x⟫_ℝ + a)) =ᶠ[𝓝 x]
        fun y => c • Φ (fderiv ℝ g (T y)) + innerSL ℝ p :=
      Filter.eventually_of_mem (hN.mem_nhds hx) fun y hy => (h1 y hy).fderiv
    rw [hev.fderiv_eq]
    have hd : HasFDerivAt (fun y => fderiv ℝ g (T y))
        ((fderiv ℝ (fderiv ℝ g) (T x)).comp A') x :=
      (hgdd x hx).hasFDerivAt.comp x (hTd x)
    exact (((Φ.hasFDerivAt.comp x hd).const_smul c).add_const _).fderiv
  refine ⟨hN, ?_, ?_⟩
  · refine ((hg2.comp hTc.contDiffOn hmaps).const_smul c).add ?_
    exact ((innerSL ℝ p).contDiff.add contDiff_const).contDiffOn
  · refine ⟨|c| * C * ‖A'‖ ^ α * ‖A'‖ ^ 2, fun x hx y hy => ?_⟩
    have happ : ∀ z ∈ N, ∀ v w,
        fderiv ℝ (fderiv ℝ (fun x => c * g (A x + b) + (⟪p, x⟫_ℝ + a))) z v w =
          c * fderiv ℝ (fderiv ℝ g) (T z) (A' v) (A' w) := fun z hz v w => by
      rw [hfd z hz]; rfl
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hgb (T x) (mem_image_of_mem T hx) (T x)
      (mem_image_of_mem T hx)).1
    have hb := (hgb (T x) (mem_image_of_mem T hx) (T y) (mem_image_of_mem T hy)).2.2.2
    have hdist : dist (T x) (T y) ≤ ‖A'‖ * dist x y := by
      rw [dist_eq_norm, dist_eq_norm, hT]
      simp only [add_sub_add_right_eq_sub, ← map_sub]
      exact A'.le_opNorm _
    have hpow : dist (T x) (T y) ^ α ≤ ‖A'‖ ^ α * dist x y ^ α := by
      rw [← Real.mul_rpow (norm_nonneg _) dist_nonneg]
      exact Real.rpow_le_rpow dist_nonneg hdist hα
    have hd0 : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg α
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w => ?_
    rw [sub_apply, sub_apply, happ x hx, happ y hy,
      ← mul_sub, norm_mul, Real.norm_eq_abs]
    set X := fderiv ℝ (fderiv ℝ g) (T x) - fderiv ℝ (fderiv ℝ g) (T y)
    have hX : fderiv ℝ (fderiv ℝ g) (T x) (A' v) (A' w) -
        fderiv ℝ (fderiv ℝ g) (T y) (A' v) (A' w) = X (A' v) (A' w) := rfl
    rw [hX]
    have h1 : ‖X (A' v) (A' w)‖ ≤ ‖X‖ * ‖A' v‖ * ‖A' w‖ := X.le_opNorm₂ _ _
    have h2 : ‖X‖ ≤ C * (‖A'‖ ^ α * dist x y ^ α) :=
      hb.trans (mul_le_mul_of_nonneg_left hpow hC0)
    have h3 : ‖A' v‖ ≤ ‖A'‖ * ‖v‖ := A'.le_opNorm v
    have h4 : ‖A' w‖ ≤ ‖A'‖ * ‖w‖ := A'.le_opNorm w
    calc |c| * ‖X (A' v) (A' w)‖ ≤ |c| * (C * (‖A'‖ ^ α * dist x y ^ α) * (‖A'‖ * ‖v‖) *
          (‖A'‖ * ‖w‖)) := by
          gcongr
          exact h1.trans (by gcongr)
      _ = |c| * C * ‖A'‖ ^ α * ‖A'‖ ^ 2 * dist x y ^ α * ‖v‖ * ‖w‖ := by ring

/-- **Patching.** If `u` is `C²` with `α`-Hölder second derivative (`α > 0`) on an open
neighbourhood of every point of the compact set `K`, then `u` has a `C^{2,α}` bound on every open
`V ⊆ K`. -/
theorem exists_hasC2AlphaBound_of_forall_mem_compact {K V : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsCompact K) (hVK : V ⊆ K) (hV : IsOpen V) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {α : ℝ} (hα : 0 < α) (h : ∀ x ∈ K, ∃ N, x ∈ N ∧ LocC2Alpha N u α) :
    ∃ C : ℝ, MongeAmpere.HasC2AlphaBound V u α C := by
  classical
  choose! N hxN hN using h
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover N fun x hx => (hN x hx).1.mem_nhds (hxN x hx)
  set O := ⋃ x ∈ t, N x with hOdef
  have hO : IsOpen O := isOpen_biUnion fun x hx => (hN x (htK x hx)).1
  have hKO : K ⊆ O := hKt
  have hu : ContDiffOn ℝ 2 u O := by
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hx
    exact ⟨N y, (hN y (htK y hy)).1, hxy, (hN y (htK y hy)).2.1.mono inter_subset_right⟩
  have hc0 : ContinuousOn u O := hu.continuousOn
  have hc1 := hu.continuousOn_fderiv_of_isOpen hO (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hc2 :=
    (hu.fderiv_of_isOpen hO (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hO le_rfl
  obtain ⟨M0, hM0⟩ := hK.exists_bound_of_continuousOn (hc0.mono hKO)
  obtain ⟨M1, hM1⟩ := hK.exists_bound_of_continuousOn (hc1.mono hKO)
  obtain ⟨M2, hM2⟩ := hK.exists_bound_of_continuousOn (hc2.mono hKO)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK (c := fun i : t => N i)
    (fun i => (hN i (htK i i.2)).1) (fun x hx => by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hKt hx)
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩)
  choose! Cl hCl using fun x hx => (hN x (htK x hx)).2.2
  set Cm : ℝ := ∑ i : t, |Cl i|
  have hCm : ∀ i : t, Cl i ≤ Cm := fun i =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i : t => |Cl i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hCm0 : 0 ≤ Cm := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hδα : 0 < δ ^ α := Real.rpow_pos_of_pos hδ α
  set C : ℝ := |M0| + |M1| + |M2| + Cm + 2 * |M2| / δ ^ α
  have hM2' : 0 ≤ 2 * |M2| / δ ^ α := by positivity
  refine ⟨C, hV, hu.mono (hVK.trans hKO), fun x hx y hy => ⟨?_, ?_, ?_, ?_⟩⟩
  · have := hM0 x (hVK hx)
    rw [Real.norm_eq_abs] at this
    linarith [abs_nonneg M1, abs_nonneg M2, le_abs_self M0]
  · have := hM1 x (hVK hx)
    linarith [abs_nonneg M0, abs_nonneg M2, le_abs_self M1]
  · have := hM2 x (hVK hx)
    linarith [abs_nonneg M0, abs_nonneg M1, le_abs_self M2]
  · have hd0 : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg α
    have hCC : Cm ≤ C := by linarith [abs_nonneg M0, abs_nonneg M1, abs_nonneg M2]
    have hCC' : 2 * |M2| / δ ^ α ≤ C := by linarith [abs_nonneg M0, abs_nonneg M1, abs_nonneg M2]
    by_cases hxy : dist x y < δ
    · obtain ⟨i, hi⟩ := hleb x (hVK hx)
      have hxi : x ∈ N i := hi (mem_ball_self hδ)
      have hyi : y ∈ N i := hi (by rw [mem_ball, dist_comm]; exact hxy)
      calc _ ≤ Cl i * dist x y ^ α := hCl i i.2 x hxi y hyi
        _ ≤ Cm * dist x y ^ α := mul_le_mul_of_nonneg_right (hCm i) hd0
        _ ≤ C * dist x y ^ α := mul_le_mul_of_nonneg_right hCC hd0
    · push Not at hxy
      have h1 : 1 ≤ dist x y ^ α / δ ^ α := by
        rw [le_div_iff₀ hδα, one_mul]
        exact Real.rpow_le_rpow hδ.le hxy hα.le
      calc _ ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ + ‖fderiv ℝ (fderiv ℝ u) y‖ :=
            norm_sub_le (fderiv ℝ (fderiv ℝ u) x) (fderiv ℝ (fderiv ℝ u) y)
        _ ≤ 2 * |M2| := by
            linarith [hM2 x (hVK hx), hM2 y (hVK hy), le_abs_self M2]
        _ ≤ 2 * |M2| * (dist x y ^ α / δ ^ α) := le_mul_of_one_le_right (by positivity) h1
        _ = 2 * |M2| / δ ^ α * dist x y ^ α := by ring
        _ ≤ C * dist x y ^ α := mul_le_mul_of_nonneg_right hCC' hd0

end MongeAmpere

end
