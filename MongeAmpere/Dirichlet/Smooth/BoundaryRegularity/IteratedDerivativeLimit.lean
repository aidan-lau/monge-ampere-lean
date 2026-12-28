/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Dirichlet.Smooth.BoundaryRegularity.HolderClassAt
public import MongeAmpere.Dirichlet.Smooth.Domain.HestenesExtension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# From `HolAt` to `C^m` up to the flat boundary

Part of the boundary regularity theory for (F7); see the outline in
`Dirichlet/Smooth/BoundaryRegularity/HolderClassAt.lean`. If `f ∈ HolAt (m + 1)` at `x`, then on
small half balls `s = B_ρ(x)⁺` all iterated derivatives of order `≤ m + 1` are bounded, so those of
order `≤ m` are Lipschitz on the convex set `s` and have limits at every point of `closure s`; the
bridge `contDiffOn_closure_of_tendsto_iteratedFDeriv_ext`
(`Dirichlet/Smooth/Domain/HestenesExtension.lean`) then gives `ContDiffOn ℝ m f (closure s)` for `f`
continuous on `closure s`.

## Main results

* `HolAt.eventually_norm_iteratedFDeriv_le`, `exists_tendsto_of_norm_sub_le_breg`,
  `HolAt.eventually_contDiffOn_closure`.
-/

@[expose] public section

namespace MongeAmpere

open Set Metric Filter Topology
open scoped ContDiff

variable {n : ℕ}

local notation "E" n => EuclideanSpace ℝ (Fin n)

/-- Iterated derivatives of a `HolAt k` function are bounded on small half balls. -/
theorem HolAt.eventually_norm_iteratedFDeriv_le {e : E n} {α : ℝ} {x : E n} (hα₀ : 0 < α)
    {k : ℕ} : ∀ {f : (E n) → ℝ}, HolAt e α k f x →
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ C, ∀ y ∈ ball x ρ ∩ upperH e, ‖iteratedFDeriv ℝ k f y‖ ≤ C := by
  induction k with
  | zero =>
    intro f hf
    filter_upwards [show HolAt e α 0 f x from hf] with ρ ⟨K, hK⟩
    exact ⟨K, fun y hy => by rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact hK.abs_le hy⟩
  | succ k ih =>
    intro f hf
    have hall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i : Fin n, ∃ C, ∀ y ∈ ball x ρ ∩ upperH e,
        ‖iteratedFDeriv ℝ k (fun z => fderiv ℝ f z (stdE i)) y‖ ≤ C :=
      eventually_all.2 fun i => ih (hf.2 (stdE i))
    filter_upwards [hall, hf.eventually_contDiffOn hα₀] with ρ hC hcd
    choose C hC using hC
    refine ⟨∑ i, C i, fun y hy => ?_⟩
    have hs : IsOpen (ball x ρ ∩ upperH e) := isOpen_ball_inter_upperH_breg x e ρ
    have hf' : ContDiffOn ℝ k (fderiv ℝ f) (ball x ρ ∩ upperH e) :=
      hcd.fderiv_of_isOpen hs (by push_cast; exact le_rfl)
    have hC0 : ∀ i, 0 ≤ C i := fun i => (norm_nonneg _).trans (hC i y hy)
    rw [← norm_iteratedFDeriv_fderiv]
    refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun i _ => hC0 i)
      fun m => ?_
    have key : ∀ i, (iteratedFDeriv ℝ k (fderiv ℝ f) y m) (stdE i) =
        iteratedFDeriv ℝ k (fun z => fderiv ℝ f z (stdE i)) y m := by
      intro i
      rw [← iteratedFDerivWithin_of_isOpen k hs hy,
        ← iteratedFDerivWithin_of_isOpen k hs hy,
        iteratedFDerivWithin_clm_apply_const_apply hs.uniqueDiffOn hf' le_rfl hy]
    rw [Finset.sum_mul]
    refine norm_clm_le_sum fun i => ?_
    rw [key, ← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ k (fun z => fderiv ℝ f z (stdE i)) y).le_opNorm m).trans ?_
    exact mul_le_mul_of_nonneg_right (hC i y hy) (Finset.prod_nonneg fun j _ => norm_nonneg _)

/-- A function that is Lipschitz on `s` has a limit within `s` at every point of `closure s`. -/
theorem exists_tendsto_of_norm_sub_le_breg {X F : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup F] [CompleteSpace F] {s : Set X} {f : X → F} {C : ℝ}
    (h : ∀ y ∈ s, ∀ z ∈ s, ‖f y - f z‖ ≤ C * ‖y - z‖) {x : X} (hx : x ∈ closure s) :
    ∃ L, Tendsto f (𝓝[s] x) (𝓝 L) := by
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  refine cauchy_map_iff_exists_tendsto.1 ?_
  rw [Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε => ?_⟩
  have hC : 0 < |C| + 1 := by positivity
  set δ := ε / (2 * (|C| + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  refine ⟨f '' (s ∩ ball x δ),
    image_mem_map (inter_mem_nhdsWithin s (ball_mem_nhds x hδ0)), ?_⟩
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
  rw [dist_eq_norm]
  have h1 := h y hy.1 z hz.1
  have hyz : ‖y - z‖ < 2 * δ := by
    have := dist_triangle y x z
    have hy2 : dist y x < δ := hy.2
    have hz2 : dist x z < δ := by rw [dist_comm]; exact hz.2
    rw [← dist_eq_norm]
    linarith
  have h2 : C * ‖y - z‖ ≤ |C| * ‖y - z‖ :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
  have h3 : |C| * ‖y - z‖ ≤ |C| * (2 * δ) :=
    mul_le_mul_of_nonneg_left hyz.le (abs_nonneg C)
  have h4 : |C| * (2 * δ) < ε := by
    rw [hδ]
    have : |C| * (2 * (ε / (2 * (|C| + 1)))) = ε * (|C| / (|C| + 1)) := by field_simp
    rw [this]
    have : |C| / (|C| + 1) < 1 := (div_lt_one hC).2 (by linarith)
    nlinarith
  linarith

/-- **`HolAt (m + 1)` gives `C^m` up to the flat boundary** on small half balls, for functions
continuous on their closure. -/
theorem HolAt.eventually_contDiffOn_closure {e : E n} {α : ℝ} {x : E n} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) {m : ℕ} {f : (E n) → ℝ} (hf : HolAt e α (m + 1) f x) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ContinuousOn f (closure (ball x ρ ∩ upperH e)) →
      ContDiffOn ℝ m f (closure (ball x ρ ∩ upperH e)) := by
  have hb : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ j : Fin (m + 1), ∃ C, ∀ y ∈ ball x ρ ∩ upperH e,
      ‖iteratedFDeriv ℝ ((j : ℕ) + 1) f y‖ ≤ C :=
    eventually_all.2 fun j =>
      (hf.mono hα₀ hα₁ (by omega)).eventually_norm_iteratedFDeriv_le hα₀
  filter_upwards [hb, hf.eventually_contDiffOn hα₀] with ρ hC hcd hc
  have hs : IsOpen (ball x ρ ∩ upperH e) := isOpen_ball_inter_upperH_breg x e ρ
  have hconv : Convex ℝ (ball x ρ ∩ upperH e) := (convex_ball x ρ).inter (convex_upperH_breg e)
  refine contDiffOn_closure_of_tendsto_iteratedFDeriv_ext hs hconv m f hc
    (hcd.of_le (by exact_mod_cast Nat.le_succ m)) fun k hk _ y hy => ?_
  obtain ⟨C, hC⟩ := hC ⟨k, by omega⟩
  refine exists_tendsto_of_norm_sub_le_breg (C := C) (fun a ha b hb => ?_) hy
  have hd : ∀ z ∈ ball x ρ ∩ upperH e, DifferentiableAt ℝ (iteratedFDeriv ℝ k f) z :=
    fun z hz => ((hcd.contDiffAt (hs.mem_nhds hz)).iteratedFDeriv_right (m := 1) (i := k)
      (by push_cast; exact_mod_cast (by omega : 1 + k ≤ m + 1))).differentiableAt one_ne_zero
  exact hconv.norm_image_sub_le_of_norm_fderiv_le hd
    (fun z hz => by rw [norm_fderiv_iteratedFDeriv]; exact hC z hz) hb ha

end MongeAmpere

end
