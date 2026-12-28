/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import MongeAmpere.Statements.InteriorW2p.HasW2qBound
public import MongeAmpere.Elliptic.Morrey.HolderWeakGradient

/-!
# Morrey's embedding, local form ((F11))

Proved in this library: the classical result (F11) (`w2p:F:morrey`) ([G-T, Theorem 7.17]; [EG,
Section 4.5]).
-/

public section

namespace MongeAmpere

open Set

/-- (F11) (`w2p:F:morrey`): let `m ≥ 1`, `U ⊆ ℝᵐ` open and `v ∈ W^{2,p}_loc(U)` with `p > m`
(for every open `V` with `closure V` compact in `U`, `v ∈ W^{2,p}(V)`). Then the weak gradient
`∇v` has a representative in `C^{0,1-m/p}_loc(U)`: there are functions `G i`, weak derivatives
`∂_i v` on `U`, that are `(1 - m/p)`-Hölder on every compact subset of `U`. -/
theorem exists_holder_weak_gradient_of_w2p_loc {m : ℕ} [NeZero m]
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U)
    {v : EuclideanSpace ℝ (Fin m) → ℝ} {p : ℝ} (hp : (m : ℝ) < p)
    (hv : ∀ V : Set (EuclideanSpace ℝ (Fin m)), IsOpen V → IsCompact (closure V) →
      closure V ⊆ U → ∃ C : ℝ, HasW2qBound V v p C) :
    ∃ G : Fin m → EuclideanSpace ℝ (Fin m) → ℝ, (∀ i, HasWeakDerivOn U v ![i] (G i)) ∧
      ∀ K ⊆ U, IsCompact K → ∃ C : ℝ, ∀ i, ∀ x ∈ K, ∀ y ∈ K,
        |G i x - G i y| ≤ C * dist x y ^ (1 - (m : ℝ) / p) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact MongeAmpere.Proofs.exists_holder_weak_gradient_of_w2p_loc hU hp hv
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end MongeAmpere

end
-- FROZEN_ANCHOR_SUFFIX_END
