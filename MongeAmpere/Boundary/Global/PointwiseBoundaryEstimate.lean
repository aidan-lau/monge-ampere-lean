/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Global.PointwiseEstimateAdapter
public import MongeAmpere.Boundary.Pointwise.PointwiseC2Alpha

/-!
# Savin's Theorem 7.1, unconditional

`PointwiseC2AlphaSep d α` for every `d ≥ 2` and `α ∈ (0, 1)`: the adapter
`pointwiseC2AlphaSep_of_quadraticApproximation` with its Lemma 7.5 premise discharged by
`quadraticApproximationFamily_holds`.
-/

public section

open Set
open scoped NNReal

namespace MongeAmpere.GlobalRegularity

/-- [S] Thm 7.1 in the shape consumed by the global estimate, for every `d ≥ 2` and
`α ∈ (0, 1)`. -/
theorem pointwiseC2AlphaSep_holds :
    ∀ (d : ℕ) (α : ℝ≥0), 2 ≤ d → α ∈ Ioo (0 : ℝ≥0) 1 → PointwiseC2AlphaSep d α :=
  fun _ α hd hα =>
    pointwiseC2AlphaSep_of_quadraticApproximation hd
        (by exact_mod_cast hα.1) (by exact_mod_cast hα.2)
      (fun m hm => BoundaryExpansion.Compactness.quadraticApproximationFamily_holds m (by omega)
        (by exact_mod_cast hα.1) (by exact_mod_cast hα.2))

end MongeAmpere.GlobalRegularity
