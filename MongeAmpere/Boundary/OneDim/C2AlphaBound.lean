/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.OneDim.RealLineBounds
public import MongeAmpere.Boundary.OneDim.RealLineTransfer

/-!
# The `d = 1` global `C^{2,α}` bound

On `E = EuclideanSpace ℝ (Fin 1)`, `Ω = eqv '' (a,b)` and `det D²u = u''`; the bounds of
`OneDim.bounds` give `‖u‖_{C^{2,α}(Ω)} ≤ C` with `C` depending only on `Ω, φ, K` (`φ` the boundary
values), not on `f, u`.
-/

public section

open Set
open scoped NNReal

namespace MongeAmpere.OneDim

/-- Core `d = 1` estimate: the constant is chosen before `f, u`, and depends only on `Ω`, the
boundary data `φ` and `K`. -/
theorem exists_holderNormLE_two {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω)
    (φ : EuclideanSpace ℝ (Fin 1) → ℝ) (K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ f u : EuclideanSpace ℝ (Fin 1) → ℝ,
      HolderNormLE 0 α Ω f K → ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      (∀ x ∈ Ω, (hessianMatrix u x).det = f x) → (∀ x ∈ frontier Ω, u x = φ x) →
      HolderNormLE 2 α Ω u C := by
  have hΩ' : IsOpen (eqv ⁻¹' Ω) := hΩ.preimage eqv.continuous
  have hconv' : Convex ℝ (eqv ⁻¹' Ω) := hconv.linear_preimage (eqv.toLinearEquiv : ℝ →ₗ[ℝ] _)
  have hne' : (eqv ⁻¹' Ω).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨eqv.symm x, by simpa using hx⟩
  have hb' : Bornology.IsBounded (eqv ⁻¹' Ω) :=
    eqv.isometry.antilipschitzWith.isBounded_preimage hb
  obtain ⟨a, b, hab, hIoo⟩ := exists_eq_Ioo hΩ' hconv' hne' hb'
  have hcl : eqv ⁻¹' closure Ω = Icc a b := by
    rw [show eqv ⁻¹' closure Ω = closure (eqv ⁻¹' Ω) from
      eqv.toHomeomorph.preimage_closure Ω, hIoo, closure_Ioo hab.ne]
  have hfr : eqv ⁻¹' frontier Ω = {a, b} := by
    rw [show eqv ⁻¹' frontier Ω = frontier (eqv ⁻¹' Ω) from
      eqv.toHomeomorph.preimage_frontier Ω, hIoo, frontier_Ioo hab]
  set M1 : ℝ := |φ (eqv b) - φ (eqv a)| / (b - a) + K * (b - a) with hM1
  set M0 : ℝ := |φ (eqv a)| + M1 * (b - a) with hM0
  have hM1nn : 0 ≤ M1 := by
    have : 0 ≤ (K : ℝ) * (b - a) := mul_nonneg K.property (sub_pos.2 hab).le
    have : 0 ≤ |φ (eqv b) - φ (eqv a)| / (b - a) := div_nonneg (abs_nonneg _) (sub_pos.2 hab).le
    linarith
  have hM0nn : 0 ≤ M0 := by
    have := mul_nonneg hM1nn (sub_pos.2 hab).le
    have := abs_nonneg (φ (eqv a))
    linarith
  refine ⟨Real.toNNReal (max M0 (max M1 K)), ?_⟩
  intro f u hf hc hu hH hbd
  have hCval : ((Real.toNNReal (max M0 (max M1 K)) : ℝ≥0) : ℝ) = max M0 (max M1 K) :=
    Real.coe_toNNReal _ (le_trans hM0nn (le_max_left _ _))
  set C : ℝ≥0 := Real.toNNReal (max M0 (max M1 K)) with hC
  set v : ℝ → ℝ := u ∘ eqv with hv
  have hmemΩ : ∀ t ∈ Ioo a b, eqv t ∈ Ω := fun t ht => by
    have : t ∈ eqv ⁻¹' Ω := by rw [hIoo]; exact ht
    exact this
  have hcont : ContinuousOn v (Icc a b) := by
    refine hc.comp eqv.continuous.continuousOn (fun t ht => ?_)
    have : t ∈ eqv ⁻¹' closure Ω := by rw [hcl]; exact ht
    exact this
  have hdiff : ContDiffOn ℝ 2 v (Ioo a b) :=
    hu.comp eqv.contDiff.contDiffOn (fun t ht => hmemΩ t ht)
  have hva : v a = φ (eqv a) := hbd _ (by
    have : a ∈ eqv ⁻¹' frontier Ω := by rw [hfr]; simp
    exact this)
  have hvb : v b = φ (eqv b) := hbd _ (by
    have : b ∈ eqv ⁻¹' frontier Ω := by rw [hfr]; simp
    exact this)
  have hI : ∀ t ∈ Ioo a b, iteratedDeriv 2 v t = f (eqv t) := fun t ht => by
    rw [hv, iteratedDeriv_two_comp_eqv, ← det_hessianMatrix, hH _ (hmemΩ t ht)]
  have hdd : ∀ t, deriv (deriv v) t = iteratedDeriv 2 v t := fun t => by
    simp [iteratedDeriv_succ]
  have hfK : ∀ x ∈ Ω, |f x| ≤ K := fun x hx => by
    have := hf.2.1 0 le_rfl x hx
    simpa [norm_iteratedFDeriv_zero] using this
  have hF : ∀ t ∈ Ioo a b, |deriv (deriv v) t| ≤ K := fun t ht => by
    rw [hdd, hI t ht]; exact hfK _ (hmemΩ t ht)
  obtain ⟨hB1, hB0⟩ := bounds hab hcont hdiff hF
  rw [hva, hvb] at hB1 hB0
  refine ⟨hu, ?_, ?_⟩
  · intro j hj x hx
    have hxs : eqv.symm x ∈ Ioo a b := by
      have : eqv.symm x ∈ eqv ⁻¹' Ω := by simpa using hx
      rwa [hIoo] at this
    have hx' : x = eqv (eqv.symm x) := by simp
    set s := eqv.symm x
    rw [hx', norm_iteratedFDeriv_eqv, ← hv]
    rw [Real.norm_eq_abs]
    have hCge : M0 ≤ (C : ℝ) := by rw [hCval]; exact le_max_left _ _
    have hCge1 : M1 ≤ (C : ℝ) := by rw [hCval]; exact (le_max_left _ _).trans (le_max_right _ _)
    have hCgeK : (K : ℝ) ≤ (C : ℝ) := by
      rw [hCval]; exact (le_max_right _ _).trans (le_max_right _ _)
    interval_cases j
    · simpa using (hB0 s hxs).trans hCge
    · simpa [iteratedDeriv_one] using (hB1 s hxs).trans hCge1
    · rw [hI s hxs]; exact (hfK _ (hmemΩ s hxs)).trans hCgeK
  · have hCgeK : (K : ℝ) ≤ (C : ℝ) := by
      rw [hCval]; exact (le_max_right _ _).trans (le_max_right _ _)
    refine holderOnWith_of_dist_le fun x hx y hy => ?_
    have hxs : eqv.symm x ∈ Ioo a b := by
      have : eqv.symm x ∈ eqv ⁻¹' Ω := by simpa using hx
      rwa [hIoo] at this
    have hys : eqv.symm y ∈ Ioo a b := by
      have : eqv.symm y ∈ eqv ⁻¹' Ω := by simpa using hy
      rwa [hIoo] at this
    have hx' : x = eqv (eqv.symm x) := by simp
    have hy' : y = eqv (eqv.symm y) := by simp
    set s := eqv.symm x
    set t := eqv.symm y
    have h1 : dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) =
        |f (eqv s) - f (eqv t)| := by
      rw [dist_eq_norm, hx', hy', norm_iteratedFDeriv_sub_eqv, ← hv, hI s hxs, hI t hys,
        Real.norm_eq_abs]
    have h2 : dist x y = dist s t := by
      rw [hx', hy', eqv.dist_map]
    have h3 := hf.2.2.dist_le_of_le (hmemΩ s hxs) (hmemΩ t hys)
      (d := dist s t) (by rw [eqv.dist_map])
    have h4 : dist (iteratedFDeriv ℝ 0 f (eqv s)) (iteratedFDeriv ℝ 0 f (eqv t)) =
        |f (eqv s) - f (eqv t)| := by
      rw [dist_eq_norm, norm_iteratedFDeriv_sub_eqv, Real.norm_eq_abs]
      simp
    rw [h1, h2]
    rw [h4] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right hCgeK (Real.rpow_nonneg dist_nonneg _))

end MongeAmpere.OneDim
