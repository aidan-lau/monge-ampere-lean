/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Statements.InteriorW2p.IsSmoothUniformlyConvexDomain
public import MongeAmpere.Statements.InteriorW2p.HasC2AlphaBound
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import MongeAmpere.Dirichlet.Smooth.Continuity.Path
import MongeAmpere.Dirichlet.Smooth.Continuity.Openness
import MongeAmpere.Dirichlet.Smooth.Continuity.Closedness
import MongeAmpere.Dirichlet.Smooth.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Assembly of (F7) from regularity up to the boundary

* `contDiffOn_closure_of_forall_extension`: if for every `m : ℕ` some `C^m` function on an open
  `O ⊇ closure U` agrees with `v` on `closure U`, then `v ∈ C^∞(closure U)`.
* `existsUnique_smooth_dirichlet_of_regularity`: the public statement of (F7)
  (`MongeAmpere.existsUnique_smooth_dirichlet`) under the single extra hypothesis `hM6`,
  which is verbatim the statement of regularity up to the boundary
  (`exists_contDiffOn_extension_of_solution`,
  `Dirichlet/Smooth/BoundaryRegularity/SmoothExtension.lean`) specialised to the dimension `n`.
  Route: continuity method on `T ⊆ [0, 1]` (path data `Path.lean`, openness
  `Dirichlet/Smooth/Continuity/Openness.lean`, closedness
  `Dirichlet/Smooth/Continuity/Closedness.lean`, boundary regularity with `m = 4` and
  `solution_of_eqOn` to stay in the `C⁴`-on-a-neighbourhood class), then closedness along a constant
  sequence at `t = 1` and boundary regularity for every `m`; uniqueness by
  `Dirichlet/Smooth/Uniqueness.lean`.
-/

public section

namespace MongeAmpere

open Set Filter Topology
open scoped ContDiff

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- A function admitting, for every `m : ℕ`, a `C^m` extension from `closure U` to an open
neighbourhood of `closure U` is `C^∞` on `closure U`. -/
theorem contDiffOn_closure_of_forall_extension {U : Set E} {v : E → ℝ}
    (h : ∀ m : ℕ, ∃ (O : Set E) (W : E → ℝ), IsOpen O ∧ closure U ⊆ O ∧ ContDiffOn ℝ m W O ∧
      EqOn W v (closure U)) :
    ContDiffOn ℝ ∞ v (closure U) := by
  refine contDiffOn_infty.2 fun m => ?_
  obtain ⟨O, W, -, hUO, hW, hEq⟩ := h m
  exact (hW.mono hUO).congr fun x hx => (hEq hx).symm

/-- **(F7) conditional on boundary regularity.** The public statement of
`existsUnique_smooth_dirichlet`, with the single extra hypothesis `hM6` = the statement of
`exists_contDiffOn_extension_of_solution`
(regularity up to the boundary and extension of `C^{2,α}(closure U)` solutions). -/
theorem existsUnique_smooth_dirichlet_of_regularity [NeZero n]
    (hM6 : ∀ {U : Set E}, MongeAmpere.IsSmoothUniformlyConvexDomain U →
      ∀ {S : Set E}, IsOpen S → closure U ⊆ S → ∀ {f : E → ℝ}, ContDiffOn ℝ ∞ f S →
      (∀ x ∈ closure U, 0 < f x) → ∀ {g : E → ℝ}, ContDiff ℝ ∞ g →
      ∀ {v : E → ℝ} {α K : ℝ}, 0 < α → α < 1 → ContinuousOn v (closure U) →
      MongeAmpere.HasC2AlphaBound U v α K → ConvexOn ℝ (closure U) v →
      (∀ x ∈ U, (fderiv ℝ (gradient v) x).det = f x) → (∀ x ∈ frontier U, v x = g x) →
      ∀ m : ℕ, ∃ (O : Set E) (W : E → ℝ), IsOpen O ∧ closure U ⊆ O ∧ ContDiffOn ℝ m W O ∧
        EqOn W v (closure U))
    {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : MongeAmpere.IsSmoothUniformlyConvexDomain U) {Λ : ℝ} (hΛ : 0 < Λ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
      ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
      (∀ x ∈ frontier U, w x = g x) ∧
      ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
        ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
        (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U) := by
  have hUo : IsOpen U := hU.1
  have hUb : Bornology.IsBounded U := hU.2.2.1
  have hUc : Convex ℝ U := hU.2.2.2.1
  obtain ⟨S, w₀, Λ₁, Λ₂, hS, -, hUS, hw₀, hbd₀, -, hconv₀, hd, hΛ₁, hf⟩ :=
    exists_continuityPath_data hU hΛ hg
  set d : E → ℝ := fun x => (fderiv ℝ (gradient w₀) x).det with hd_def
  obtain ⟨α, K, hα0, hα1, hlim⟩ := exists_continuityPath_limit hU hg hS hUS hd hΛ₁ hf
  -- the right-hand sides are smooth on `S` and positive on `closure U`
  have hfC : ∀ t : ℝ, ContDiffOn ℝ ∞ (fun x => (1 - t) * d x + t * Λ) S := fun t =>
    (contDiffOn_const.mul hd).add contDiffOn_const
  have hfpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure U, 0 < (1 - t) * d x + t * Λ :=
    fun t ht x hx => hΛ₁.trans_le (hf t ht x hx).1
  -- the continuity set
  set T : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ (O : Set E) (w : E → ℝ), IsOpen O ∧
    closure U ⊆ O ∧ ContDiffOn ℝ 4 w O ∧ ConvexOn ℝ (closure U) w ∧
    (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = (1 - t) * d x + t * Λ) ∧
    ∀ x ∈ frontier U, w x = g x} with hT
  -- a `C^{2,α}(closure U)` solution at time `t` puts `t` in `T` (regularity with `m = 4`)
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (v : E → ℝ) (α' K' : ℝ), 0 < α' → α' < 1 →
      ContinuousOn v (closure U) → MongeAmpere.HasC2AlphaBound U v α' K' →
      ConvexOn ℝ (closure U) v →
      (∀ x ∈ U, (fderiv ℝ (gradient v) x).det = (1 - t) * d x + t * Λ) →
      (∀ x ∈ frontier U, v x = g x) → t ∈ T := by
    intro t ht v α' K' hα'0 hα'1 hvc hvb hvconv hvdet hvbd
    obtain ⟨O, W, hO, hUO, hW, hEq⟩ :=
      hM6 hU hS hUS (hfC t) (hfpos t ht) hg hα'0 hα'1 hvc hvb hvconv hvdet hvbd 4
    obtain ⟨hWc, hWd, hWb⟩ := solution_of_eqOn hUo hEq hvconv hvdet hvbd
    exact ⟨ht, O, W, hO, hUO, by exact_mod_cast hW, hWc, hWd, hWb⟩
  have h0 : (0 : ℝ) ∈ T := by
    refine ⟨⟨le_rfl, zero_le_one⟩, S, w₀, hS, hUS, hw₀.of_le (WithTop.coe_le_coe.2 le_top),
      hconv₀, fun x _ => ?_, hbd₀⟩
    simp [hd_def]
  have hopen : ∀ t ∈ T, ∃ ε > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < ε → s ∈ T := by
    rintro t ⟨ht, O, w, hO, hUO, hw, hwc, hwd, hwb⟩
    obtain ⟨ε, hε, K', hK'⟩ :=
      exists_continuityPath_open hU hS hUS hd hΛ₁ hf hα0 hα1 ht hO hUO hw hwc hwd hwb
    refine ⟨ε, hε, fun s hs hst => ?_⟩
    obtain ⟨v, hvc, hvb, hvconv, hvdet, hvbd⟩ := hK' s hs hst
    exact hmem s hs v α K' hα0 hα1 hvc hvb hvconv hvdet hvbd
  have hclosed : ∀ (τ : ℕ → ℝ) (t : ℝ), (∀ k, τ k ∈ T) → Tendsto τ atTop (𝓝 t) → t ∈ T := by
    intro τ t hτ hτt
    choose hτI O w hO hUO hw hwc hwd hwb using hτ
    have ht : t ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hτt (Eventually.of_forall hτI)
    obtain ⟨v, hvc, hvb, hvconv, hvdet, hvbd⟩ := hlim τ t O w hτI hτt hO hUO hw hwc hwd hwb
    exact hmem t ht v α K hα0 hα1 hvc hvb hvconv hvdet hvbd
  obtain ⟨h1I, O, w, hO, hUO, hw, hwc, hwd, hwb⟩ := one_mem_of_continuity h0 hopen hclosed
  -- at `t = 1`: a `C^{2,α}(closure U)` solution (closedness along the constant sequence),
  -- smooth by regularity
  obtain ⟨v, hvc, hvb, hvconv, hvdet, hvbd⟩ := hlim (fun _ => 1) 1 (fun _ => O) (fun _ => w)
    (fun _ => h1I) tendsto_const_nhds (fun _ => hO) (fun _ => hUO) (fun _ => hw)
    (fun _ => hwc) (fun _ => hwd) (fun _ => hwb)
  have hvdetΛ : ∀ x ∈ U, (fderiv ℝ (gradient v) x).det = Λ := fun x hx => by
    rw [hvdet x hx]; ring
  have hvs : ContDiffOn ℝ ∞ v (closure U) := contDiffOn_closure_of_forall_extension
    (hM6 hU hS hUS (hfC 1) (hfpos 1 h1I) hg hα0 hα1 hvc hvb hvconv hvdet hvbd)
  refine ⟨v, hvs, hvconv, hvdetΛ, hvbd, fun w' hw' hw'c hw'd hw'g => ?_⟩
  exact eqOn_closure_of_smooth_dirichlet hUo hUb hUc hΛ hvs hvconv hvdetΛ hvbd hw' hw'c hw'd hw'g

end MongeAmpere

end
