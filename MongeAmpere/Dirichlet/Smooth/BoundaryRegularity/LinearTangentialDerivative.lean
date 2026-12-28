/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.BoundaryRegularity.LinearDifferenceQuotient
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Choose

/-!
# The tangential step for linear equations at a flat boundary

Step S1 of the outline in `MongeAmpere/Dirichlet/Smooth/BoundaryRegularity/HolderClassAt.lean`:
`a, b, h ∈ HolAt 1`, `u ∈ HolAt 2`, `u → 0` at the flat boundary and `linOp a b u = h` near a
boundary point `x₀` give `∂_τ u ∈ HolAt 2` and `∂_τ u → 0` at the flat boundary near `x₀`, for every
tangential `τ`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

theorem le_sum_abs_breg {ι : Type*} (s : Finset ι) (K : ι → ℝ) {i : ι} (hi : i ∈ s) :
    K i ≤ ∑ j ∈ s, |K j| :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |K j|) (fun _ _ => abs_nonneg _) hi)

theorem le_sum_sum_abs_breg (K : Fin n → Fin n → ℝ) (i j : Fin n) :
    K i j ≤ ∑ i', ∑ j', |K i' j'| :=
  (le_sum_abs_breg Finset.univ (K i) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i' => ∑ j', |K i' j'|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

/-- **The tangential step (S1).** -/
theorem tangential_deriv_holAt_two_of_linOp_eq [NeZero n] {e τ x₀ : E n} (he : ‖e‖ = 1)
    (hx₀ : inner ℝ x₀ e = (0 : ℝ)) (hτ : inner ℝ τ e = (0 : ℝ)) {α θ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hθ : 0 < θ) {a : (E n) → Matrix (Fin n) (Fin n) ℝ} {b : (E n) → E n}
    {u h : (E n) → ℝ}
    (hell : ∀ᶠ y in 𝓝[upperH e] x₀, (a y).IsSymm ∧
      ∀ ξ : E n, θ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a y i j * ξ i * ξ j)
    (ha : ∀ i j, HolAt e α 1 (fun y => a y i j) x₀) (hb : ∀ i, HolAt e α 1 (fun y => b y i) x₀)
    (hh : HolAt e α 1 h x₀) (hu : HolAt e α 2 u x₀)
    (hu0 : ∀ᶠ y in 𝓝 x₀, inner ℝ y e = (0 : ℝ) → Tendsto u (𝓝[upperH e] y) (𝓝 0))
    (heq : ∀ᶠ y in 𝓝[upperH e] x₀, linOp a b u y = h y) :
    HolAt e α 2 (fun y => fderiv ℝ u y τ) x₀ ∧
      ∀ᶠ y in 𝓝 x₀, inner ℝ y e = (0 : ℝ) →
        Tendsto (fun y => fderiv ℝ u y τ) (𝓝[upperH e] y) (𝓝 0) := by
  have hα₁' : α ≤ 1 := hα₁.le
  set H : Set (E n) := upperH e with hH
  have hdiff : ∀ᶠ y in 𝓝[H] x₀, (∀ ij : Fin n × Fin n,
      DifferentiableAt ℝ (fun z => a z ij.1 ij.2) y) ∧
      (∀ i, DifferentiableAt ℝ (fun z => b z i) y) ∧ DifferentiableAt ℝ h y :=
    (eventually_all.2 fun ij : Fin n × Fin n => (ha ij.1 ij.2).1).and
      ((eventually_all.2 fun i => (hb i).1).and hh.1)
  have E4 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ij : Fin n × Fin n, ∃ K,
      CAlphaBound (ball x₀ ρ ∩ H) (fun y => a y ij.1 ij.2) α K :=
    eventually_all.2 fun ij => (ha ij.1 ij.2).zero_of_one hα₀ hα₁'
  have E5 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ∃ K, CAlphaBound (ball x₀ ρ ∩ H) (fun y => b y i) α K :=
    eventually_all.2 fun i => (hb i).zero_of_one hα₀ hα₁'
  have E6 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ ij : Fin n × Fin n, ∃ K,
      CAlphaBound (ball x₀ ρ ∩ H) (fun y => fderiv ℝ (fun z => a z ij.1 ij.2) y τ) α K :=
    eventually_all.2 fun ij => (ha ij.1 ij.2).2 τ
  have E7 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ∃ K,
      CAlphaBound (ball x₀ ρ ∩ H) (fun y => fderiv ℝ (fun z => b z i) y τ) α K :=
    eventually_all.2 fun i => (hb i).2 τ
  have E11 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i, ∃ K,
      CAlphaBound (ball x₀ ρ ∩ H) (fun y => fderiv ℝ u y (stdE i)) α K :=
    eventually_all.2 fun i => (hu.2 (stdE i)).zero_of_one hα₀ hα₁'
  have E12 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have Eall := (eventually_ball_inter_breg hell).and ((eventually_ball_inter_breg heq).and
    ((hu.eventually_hasC2AlphaBound hα₀ hα₁').and (E4.and (E5.and (E6.and (E7.and
    ((hh.2 τ).and ((eventually_ball_inter_breg hdiff).and
    ((eventually_ball_of_eventually hu0).and (E11.and (E12.and eventually_pos)))))))))))
  obtain ⟨R, hell', heq', ⟨Cu, hCu⟩, hKa, hKb, hKda, hKdb, ⟨Kh, hKh⟩, hdR, hu0R, hK1, hR1,
      hR0⟩ := Eall.exists
  choose Ka hKa using hKa
  choose Kb hKb using hKb
  choose Kda hKda using hKda
  choose Kdb hKdb using hKdb
  choose K1 hK1 using hK1
  set B' : Set (E n) := ball x₀ R ∩ H with hB'
  have hB'o : IsOpen B' := isOpen_ball_inter_upperH_breg x₀ e R
  have hc2 : ∀ z ∈ B', ContDiffAt ℝ 2 u z := fun z hz => hCu.2.1.contDiffAt (hB'o.mem_nhds hz)
  have hdu : ∀ z ∈ B', DifferentiableAt ℝ u z := fun z hz =>
    (hc2 z hz).differentiableAt (by norm_num)
  -- parameters
  set r : ℝ := R / 2 with hr
  set s₀ : ℝ := R / (8 * (‖τ‖ + 1)) with hs₀
  have hs₀0 : 0 < s₀ := by positivity
  have hse : ∀ s ∈ Ioo 0 s₀, r + s * ‖τ‖ ≤ R := fun s hs => by
    have h1 : s * ‖τ‖ ≤ s₀ * (‖τ‖ + 1) :=
      mul_le_mul hs.2.le (by linarith) (norm_nonneg _) hs₀0.le
    have h2 : s₀ * (‖τ‖ + 1) = R / 8 := by rw [hs₀]; field_simp
    rw [hr]; linarith
  set B : Set (E n) := ball x₀ r ∩ H with hB
  have hBo : IsOpen B := isOpen_ball_inter_upperH_breg x₀ e r
  have hseg : ∀ s ∈ Ioo 0 s₀, ∀ z ∈ B, ∀ t ∈ Icc 0 s, z + t • τ ∈ B' := fun s hs z hz t ht =>
    mem_halfBall_of_dir_breg hτ hz ht (hse s hs)
  have hm0 : ∀ s ∈ Ioo 0 s₀, ∀ z ∈ B, z ∈ B' := fun s hs z hz => by
    simpa using hseg s hs z hz 0 (left_mem_Icc.2 hs.1.le)
  have hms : ∀ s ∈ Ioo 0 s₀, ∀ z ∈ B, z + s • τ ∈ B' := fun s hs z hz =>
    hseg s hs z hz s (right_mem_Icc.2 hs.1.le)
  -- the ellipticity constant
  set KA : ℝ := ∑ i, ∑ j, |Ka (i, j)| + ∑ i, |Kb i| with hKA
  set θ' : ℝ := min θ (KA + 1)⁻¹ with hθ'
  have hKA0 : 0 ≤ KA := add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hθ'0 : 0 < θ' := lt_min hθ (by positivity)
  have hθ'inv : θ⁻¹ ≤ θ'⁻¹ ∧ KA ≤ θ'⁻¹ := by
    constructor
    · exact inv_anti₀ hθ'0 (min_le_left _ _)
    · have : KA + 1 ≤ θ'⁻¹ := by
        rw [le_inv_comm₀ (by positivity) hθ'0]; exact min_le_right _ _
      linarith
  have hKaA : ∀ i j, Ka (i, j) ≤ θ'⁻¹ := fun i j => by
    have h1 := le_sum_sum_abs_breg (fun i j => Ka (i, j)) i j
    have h2 : 0 ≤ ∑ i, |Kb i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [hθ'inv.2]
  have hKbA : ∀ i, Kb i ≤ θ'⁻¹ := fun i => by
    have h1 := le_sum_abs_breg Finset.univ Kb (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ i, ∑ j, |Ka (i, j)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith [hθ'inv.2]
  -- the right-hand sides
  set F : ℝ → (E n) → ℝ := fun s y => dq h τ s y -
    ∑ i, ∑ j, dq (fun z => a z i j) τ s y * fderiv ℝ (fderiv ℝ u) y (stdE i) (stdE j) -
    ∑ i, dq (fun z => b z i) τ s y * fderiv ℝ u y (stdE i) with hF
  have hFb : ∀ s ∈ Ioo 0 s₀, CAlphaBound B (F s) α
      (Kh + ∑ i, ∑ j, 2 * (Kda (i, j) * Cu) + ∑ i, 2 * (Kdb i * K1 i)) := by
    intro s hs
    have hsub : B ⊆ B' := fun z hz => hm0 s hs z hz
    have h1 := cAlphaBound_dq_set_breg hs.1 (hseg s hs) (fun y hy => (hdR y hy).2.2) hKh
    have h2 := CAlphaBound.finset_sum Finset.univ fun i _ => CAlphaBound.finset_sum
      Finset.univ fun j _ => (cAlphaBound_dq_set_breg hs.1 (hseg s hs)
        (fun y hy => (hdR y hy).1 (i, j)) (hKda (i, j))).mul
          ((cAlphaBound_hess_entry hCu i j).mono_set hsub)
    have h3 := CAlphaBound.finset_sum Finset.univ fun i _ =>
      (cAlphaBound_dq_set_breg hs.1 (hseg s hs) (fun y hy => (hdR y hy).2.1 i) (hKdb i)).mul
        ((hK1 i).mono_set hsub)
    exact (h1.sub h2).sub h3
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr]; linarith [hR1.2]
  obtain ⟨ρ, hρ, ⟨C, hC⟩, htend⟩ := exists_dir_of_dq_bdry (u := u) (τ := τ)
    (a := fun s y => a (y + s • τ)) (b := fun s y => b (y + s • τ)) (F := F)
    (M := Cu * ‖τ‖) (Ff := Kh + ∑ i, ∑ j, 2 * (Kda (i, j) * Cu) + ∑ i, 2 * (Kdb i * K1 i))
    he hx₀ hα₀ hα₁ hθ'0 hr0 hr1 hs₀0
    (fun y hy => hdu y (hm0 (s₀ / 2) ⟨by positivity, by linarith⟩ y hy))
    (fun s hs y hy => (hell' _ (hms s hs y hy)).1)
    (fun s hs y hy ξ => le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      ((hell' _ (hms s hs y hy)).2 ξ))
    (fun s hs i j => ((cAlphaBound_translate_breg (s • τ) (hKa (i, j))
      fun y hy => hms s hs y hy)).mono (hKaA i j))
    (fun s hs i => ((cAlphaBound_translate_breg (s • τ) (hKb i)
      fun y hy => hms s hs y hy)).mono (hKbA i))
    (fun s hs => ⟨_, hasC2AlphaBound_dq_set_breg hBo hs.1 (hm0 s hs) (hms s hs) hCu⟩)
    (fun s hs y hy hye => by
      have hy' : y + s • τ ∈ ball x₀ R := mem_ball_of_dir hy (right_mem_Icc.2 hs.1.le) (hse s hs)
      have hyR : y ∈ ball x₀ R := ball_subset_ball (by rw [hr]; linarith) hy
      refine tendsto_dq_zero_breg hτ (hu0R _ hy' ?_) (hu0R _ hyR hye)
      rw [inner_add_left, real_inner_smul_left, hτ, mul_zero, add_zero, hye])
    (fun s hs y hy => linOp_dq_eq_breg hBo hB'o (hm0 s hs) (hms s hs) hCu.2.1 heq' hy)
    hFb
    (fun s hs y hy => by
      have h1 := abs_sub_le_of_dir hs.1.le (fun t ht => hdu _ (hseg s hs y hy t ht))
        (fun t ht => by
          have := (hCu.2.2 _ (hseg s hs y hy t ht) _ (hseg s hs y hy t ht)).2.1
          calc |fderiv ℝ u (y + t • τ) τ| ≤ ‖fderiv ℝ u (y + t • τ)‖ * ‖τ‖ := by
                rw [← Real.norm_eq_abs]; exact (fderiv ℝ u _).le_opNorm τ
            _ ≤ Cu * ‖τ‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _))
      rw [dq, abs_mul, abs_inv, abs_of_pos hs.1, inv_mul_le_iff₀ hs.1]
      linarith)
  exact ⟨holAt_two_of_hasC2AlphaBound hρ hC,
    Filter.mem_of_superset (ball_mem_nhds x₀ hρ) fun y hy hye => htend y hy hye⟩

end MongeAmpere

end
