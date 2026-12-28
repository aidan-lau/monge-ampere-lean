# Errata and deviations

This record lists every place where the Lean statements and proofs of this
project differ from the three printed papers they formalize, and every place
where we believe the printed text itself is wrong.

**Errata and deviations.** An *erratum* is a defect of the printed paper: a
misprint with a clear intended meaning (*typo*), a *wrong constant, sign or
exponent*, a *missing hypothesis*, a statement *false as stated*, or a *gap*.
We use one conservative policy for gaps: a gap is listed as an erratum only when
a printed assertion is false (we then give a counterexample). When the printed
argument merely leaves a true step unproved and the formalization supplies the
missing argument, that is a *deviation*, not an erratum. A *deviation* is any
other deliberate difference between the formalization and the print: scope,
conventions (including Lean's total functions, which are constrained only on the
domain), the reading chosen for an ambiguous phrase, strengthened, specialized
or reformulated statements, explicit constants in place of "small enough",
supplied proofs and different proof routes. When in doubt we classified an item
as a deviation.

**Pinned sources.**

| Short name | Paper | Pinned version |
| --- | --- | --- |
| Localization | L. A. Caffarelli, *A localization property of viscosity solutions to the Monge–Ampère equation and their strict convexity*, Ann. of Math. **131** (1990), no. 1, 129–134 | journal pages 129–134 (JSTOR 1971509) |
| Regularity | L. A. Caffarelli, *Some regularity properties of solutions of Monge Ampère equation*, Comm. Pure Appl. Math. **44** (1991), 965–969 | journal pages 965–969 |
| W^{2,p} | L. A. Caffarelli, *Interior W^{2,p} estimates for solutions of the Monge–Ampère equation*, Ann. of Math. **131** (1990), no. 1, 135–150 | journal pages 135–150 (JSTOR 1971510) |

The formalization follows a complete proof restatement of each paper, written in
this project from the printed text. The restatements are not included in this
repository. They keep the printed statements, make hypotheses explicit and supply missing arguments; each
ends with an appendix listing its own differences from the print. This record
covers both layers: print versus restatement, and restatement versus Lean.

**Locations** are printed page numbers of the journal versions, followed by the
printed theorem, lemma or display. Results that the print does not contain are
named as in the restatements (for example "Lemma K" or "Theorem L").

**Counting.** We count entries, not occurrences. One entry may group several
misprints in the same proof or statement. Purely editorial slips (spacing,
fonts) are not counted.

**Effect on the main results.** No erratum below affects a main result. Every
printed main theorem that is in scope is proved in Lean in the form described
under Deviations. Every public declaration of the library, including each
main theorem, depends only on the standard axioms `propext`, `Classical.choice`
and `Quot.sound`; the check is reproducible with
`lake env lean --run scripts/Audit.lean`. The main theorems are:

- Localization: Theorem 1
  ([`extremePoints_zeroSet_eq_empty`](../MongeAmpere/Statements/StrictConvexity/ExtremePointsZeroSetEqEmpty.lean)),
  Corollary 1
  ([`existsUnique_isSupportingAt_of_strictConvexAt`](../MongeAmpere/Statements/StrictConvexity/ExistsUniqueIsSupportingAtOfStrictConvexAt.lean)),
  Corollary 2(a)
  ([`strictConvexAt_of_lt_convexEnvelope`](../MongeAmpere/Statements/StrictConvexity/StrictConvexAtOfLtConvexEnvelope.lean)),
  Corollary 2(b)
  ([`exists_forall_diam_section_le`](../MongeAmpere/Statements/StrictConvexity/ExistsForallDiamSectionLe.lean)),
  Corollary 3(a)
  ([`supportingHyperplane_inter_eq_singleton_of_hasGaussCurvatureBetween`](../MongeAmpere/Statements/StrictConvexity/SupportingHyperplaneInterEqSingletonOfHasGaussCurvatureBetween.lean)),
  Corollary 3(b)
  ([`exists_forall_diam_cap_le_of_hasGaussCurvatureBetween`](../MongeAmpere/Statements/StrictConvexity/ExistsForallDiamCapLeOfHasGaussCurvatureBetween.lean))
  and Corollary 4
  ([`strictConvexAt_of_c1Alpha_boundary_data`](../MongeAmpere/Statements/StrictConvexity/StrictConvexAtOfC1AlphaBoundaryData.lean)).
- Regularity: the Alexandrov measure
  ([`existsUnique_alexandrovMeasure`](../MongeAmpere/Statements/InteriorC1Alpha/ExistsUniqueAlexandrovMeasure.lean)),
  Lemma 1 ([`exists_volume_subgradientImage_bounds_of_centroid_mass`](../MongeAmpere/Statements/InteriorC1Alpha/ExistsVolumeSubgradientImageBoundsOfCentroidMass.lean)),
  Theorem 1 ([`hasContactSetAlternative_of_hasSectionDoubling`](../MongeAmpere/Statements/InteriorC1Alpha/HasContactSetAlternativeOfHasSectionDoubling.lean)),
  Theorem 1′
  ([`hasContactSetAlternative_of_tendstoUniformlyOn`](../MongeAmpere/Statements/InteriorC1Alpha/HasContactSetAlternativeOfTendstoUniformlyOn.lean)),
  Lemma 2 ([`exists_sectionCone_half_le_mul`](../MongeAmpere/Statements/InteriorC1Alpha/ExistsSectionConeHalfLeMul.lean)),
  Theorem 2
  ([`exists_holder_gradient_bound_of_hasSectionDoubling`](../MongeAmpere/Statements/InteriorC1Alpha/ExistsHolderGradientBoundOfHasSectionDoubling.lean))
  and the bounded-density consequence
  ([`exists_holderOnWith_gradient_of_density_bounds`](../MongeAmpere/Statements/InteriorC1Alpha/ExistsHolderOnWithGradientOfDensityBounds.lean),
  [`isAlexandrovMeasure_withDensity_det_fderiv_gradient`](../MongeAmpere/Statements/InteriorC1Alpha/IsAlexandrovMeasureWithDensityDetFderivGradient.lean)).
- W^{2,p}: Theorem 1(a)
  ([`exists_hasW2qBound_of_detHessian_near_one`](../MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundOfDetHessianNearOne.lean)),
  Theorem 1(b)
  ([`exists_hasW2qBound_of_continuous_density`](../MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundOfContinuousDensity.lean)),
  Theorem 2 ([`exists_hasC2AlphaBound_of_holder_density`](../MongeAmpere/Statements/InteriorW2p/ExistsHasC2AlphaBoundOfHolderDensity.lean)),
  Theorem 4
  ([`exists_hasW2qBound_and_hasC2AlphaBound_of_isViscosityGaussCurvature`](../MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundAndHasC2AlphaBoundOfIsViscosityGaussCurvature.lean))
  and Theorem 5
  ([`exists_hasW2qBound_and_hasC2AlphaBound_of_c1Alpha_boundary_data`](../MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundAndHasC2AlphaBoundOfC1AlphaBoundaryData.lean)),
  together with the supplied Theorem L
  ([`exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt`](../MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundAndHasC2AlphaBoundOfStrictConvexAt.lean)).

No erratum is certified by a Lean theorem. Each counterexample below is an
explicit computation given in this record; none is a Lean theorem.

## Counts

| Source | Errata | Deviations |
| --- | --- | --- |
| Localization (Ann. of Math. 131 (1990), 129–134) | 3 | 15 |
| Regularity (Comm. Pure Appl. Math. 44 (1991), 965–969) | 1 | 10 |
| W^{2,p} (Ann. of Math. 131 (1990), 135–150) | 9 | 17 |
| **Total** | **13** | **42** |

## Localization (Ann. of Math. 131 (1990), 129–134)

### Errata

1. **p. 130, proof of Lemma 1, the formula for D_nn h and the first term of
   det D²h.** *Wrong constant.* The barrier is h = y^{2/n}(|x′|² − C) (the
   printed D_ij h = 2δ_ij y^{2/n} and D_in h = (4/n) x_i y^{(2−n)/n} fix this).
   Printed: D_nn h = (4(2 − n)/n²)(|x′|² − C) y^{2(1−n)/n}, and the first term of
   det D²h is printed as 2^{n+1}((2 − n)/n²)(|x′|² − C). Correction: since
   ∂²_y y^{2/n} = (2(2 − n)/n²) y^{2(1−n)/n}, the factor is 2(2 − n)/n², and the
   first term of the determinant is 2^n((2 − n)/n²)(|x′|² − C). The printed
   "D_in" also lacks the letter h. Effect: none. With the corrected value,
   det D²h = (2^n/n²)((n − 2)(C − |x′|²) − 4|x′|²) > 1 on {|x′|² < 2} for
   n ≥ 3 and C large, as printed. (For n ≤ 2 see deviation 2.)

2. **p. 132, proof of Corollary 1, "Hence C⁻ ≥ −σ/2".** *Wrong sign.* The
   preceding display shows u_{σ,τ}(−t e_n) ≤ 0 for t < σ/2, so the points −t e_n
   lie in the set {u_{σ,τ} ≤ 0}, whose lower supporting plane is
   Π₁ = {x_n = C⁻}. Hence C⁻ ≤ −σ/2, that is |C⁻| ≥ σ/2, which is what the
   ratio argument C⁺/C⁻ → 0 needs. Effect: none on the statement.

3. **p. 131, proof of Theorem 1, the "first observation" and the notation
   after it.** *Typo.* Printed:
   u*_ε(X*)/inf_{K*_ε} u*_ε = u_ε(X₀)/inf_{K_ε} u_ε = εy₀/(ε sup_{K_ε} y) ≥ 1/2.
   The second step is an inequality, not an equality: u_ε(X₀) = −εy₀, and
   u ≥ 0 gives only inf_{K_ε} u_ε ≥ −ε sup_{K_ε} y. Notation slips on the same
   page: X* stands for X₀*, "inf_{K_ε} u*_ε" for the infimum over K*_ε, ∂Ω* for
   ∂K*_ε, and u* for u*_ε. Effect: none.

### Deviations

| # | Location | Kind | Lean statement |
| --- | --- | --- | --- |
| 1 | p. 129, viscosity solutions | convention, interpretation | `DetHessianGE`, `DetHessianLE` |
| 2 | pp. 129–130, Lemma 1 | dimension, supplied argument | used inside Theorem 1 |
| 3 | p. 130, Theorem 1 | interpretation, explicit hypotheses | `extremePoints_zeroSet_eq_empty` |
| 4 | p. 132, strict convexity and supporting planes | definition supplied | `IsSupportingAt`, `StrictConvexAt` |
| 5 | p. 132, Corollary 1 | specialized (pointwise), extra conclusion | `existsUnique_isSupportingAt_of_strictConvexAt` |
| 6 | p. 133, Corollary 2 | split, explicit dependence, added hypothesis | `strictConvexAt_of_lt_convexEnvelope`, `exists_forall_diam_section_le`, `convexEnvelope` |
| 7 | p. 133, Corollary 3 | definition supplied, interpretation | `HasGaussCurvatureBetween` and the two Corollary 3 theorems |
| 8 | pp. 133–134, Corollary 4 | definitions supplied, explicit hypotheses | `HasC1AlphaBoundary`, `IsC1Alpha`, `strictConvexAt_of_c1Alpha_boundary_data` |
| 9 | all statements | convention (hypotheses) | all of the above |
| 10 | pp. 130–131, proof of Theorem 1 | supplied proof, explicit constants | route only |
| 11 | p. 132, proof of Corollary 1 | different route | route only |
| 12 | p. 133, proof of Corollary 2 | supplied proof | route only |
| 13 | pp. 133–134, proof of Corollary 4 | different route | route only |
| 14 | p. 133, Corollary 3 (no printed proof) | supplied proof | route only |
| 15 | standard facts | proved instead of cited | route only |

1. **p. 129, definition of viscosity solution.** *Convention and
   interpretation.* The print tests with C²
   functions v (u − v cannot have a local maximum when Mv < λ₁, nor a local
   minimum when Mv > λ₂), but does not say where Mv is evaluated or whether v
   must be convex. The Lean
   definitions
   [`DetHessianGE`](../MongeAmpere/Statements/StrictConvexity/DetHessianGE.lean) and
   [`DetHessianLE`](../MongeAmpere/Statements/StrictConvexity/DetHessianLE.lean) read
   it as follows: a test function φ is C² at the touching point x₀
   (`ContDiffAt ℝ 2 φ x₀`); touching means that u − φ has a local maximum
   (respectively minimum) *relative to the domain* (`IsLocalMaxOn`,
   `IsLocalMinOn`; for open domains this is the usual local extremum); in the
   upper bound det D²u ≤ λ₂ the test function is also convex on a neighbourhood
   of x₀, which the print leaves implicit; the paper's "Mv < λ₁" is read at the
   touching point; and det D²φ(x₀) is the determinant of the derivative of the
   gradient. The standing assumptions (domain open, u convex, λ > 0) are
   hypotheses of each theorem rather than part of the definitions, and u is a
   total function on ℝⁿ constrained only on the domain. The print's one-line
   argument that weak (Alexandrov) solutions are viscosity solutions is not
   formalized (see "Outside scope").

2. **pp. 129–130, Lemma 1 (barrier for det D²u ≤ 1).** *Dimension and supplied
   argument.* Lemma 1 is printed for n ≥ 3 only
   ("(n ≥ 3 X ∈ Ω)"), and its barrier h = y^{2/n}(|x′|² − C) needs this: for
   n = 2 the corrected determinant (erratum 1) is −4|x′|² ≤ 0, and for n = 1 the
   function is concave. Theorem 1 and Corollaries 1 and 2, whose proofs use
   Lemma 1, are stated without a restriction on the dimension. The formalization
   uses a barrier exponent β ∈ (0, 1) with nβ ≤ 2, which covers every n ≥ 1, so
   Theorem 1 and Corollaries 1 and 2 hold for all n ≥ 1. The comparison region
   is {|x′|² < 4} instead of {|x′|² < 2}, because after a boundary point is
   moved to the origin the domain lies in a ball of radius 2. The proof that the
   barrier lies below u (a comparison principle) and the reduction from the
   distance to the boundary to a supporting hyperplane are supplied, and the
   rotation to adapted coordinates is an explicit linear isometry. Lemma 1 has
   no separate public statement; it is proved in
   [`Barrier.lean`](../MongeAmpere/StrictConvexity/Barrier.lean).

3. **p. 130, Theorem 1.** *Explicit hypotheses and interpretation.* The print
   assumes "u ≥ 0 satisfies (1) and the convex set {u = 0} is not a point". The
   Lean statement
   [`extremePoints_zeroSet_eq_empty`](../MongeAmpere/Statements/StrictConvexity/ExtremePointsZeroSetEqEmpty.lean)
   assumes a nonempty open convex domain Ω, u convex and nonnegative on Ω, and
   λ₁ ≤ det D²u ≤ λ₂ in the viscosity sense with λ₁, λ₂ > 0. "Not a point" is
   read as "Z ≠ {x} for every x", for Z = {x ∈ Ω | u(x) = 0}, which allows Z
   to be empty. "No extremal points in the interior of the domain of
   definition" is read as "Z has no extreme points" (Z ⊆ Ω already). λ₁ ≤ λ₂ is
   not a hypothesis.

4. **p. 132, strict convexity and supporting planes.** *Definition supplied.*
   The print uses "strictly convex" and "plane of support" without definitions.
   The Lean definitions
   [`IsSupportingAt`](../MongeAmpere/Statements/StrictConvexity/IsSupportingAt.lean) and
   [`StrictConvexAt`](../MongeAmpere/Statements/StrictConvexity/StrictConvexAt.lean)
   represent an affine supporting function at x₀ by its gradient p
   (u(x₀) + ⟨p, x − x₀⟩ ≤ u(x) on Ω), and call u strictly convex at x₀ when every
   supporting affine function touches u only at x₀. "A unique supporting plane"
   becomes `∃! p, IsSupportingAt Ω u x₀ p`.

5. **p. 132, Corollary 1.** *Specialized to a point, with an added conclusion.*
   The print: "Assume that u is strictly convex; then u has a unique supporting
   plane at each point." The Lean statement
   [`existsUnique_isSupportingAt_of_strictConvexAt`](../MongeAmpere/Statements/StrictConvexity/ExistsUniqueIsSupportingAtOfStrictConvexAt.lean)
   assumes that u solves λ₁ ≤ det D²u ≤ λ₂ on a convex domain and is strictly
   convex *at the point x₀* (deviation 4), and concludes uniqueness of the
   supporting plane at x₀. This implies the printed statement. Since the proof
   needs strict convexity only at x₀, the pointwise form is the one stated. A
   second conjunct adds the consequence "u is C¹ on Ω" (both
   `DifferentiableOn` and `ContDiffOn ℝ 1`) when u is strictly convex at every
   point; the print does not state it.

6. **p. 133, Corollary 2.** *Split statement, explicit dependence, added
   hypothesis.* The convex envelope Γ(f) = sup{L affine : L ≤ f on ∂Ω} is the
   Lean function
   [`convexEnvelope`](../MongeAmpere/Statements/StrictConvexity/ConvexEnvelope.lean),
   valued in the extended reals and defined at every point; "u(X₀) < Γ(f)(X₀)"
   and "Γ(f)(X₀) − u(X₀) ≥ δ" are read in the extended reals. The corollary is
   split in two statements. Part (a),
   [`strictConvexAt_of_lt_convexEnvelope`](../MongeAmpere/Statements/StrictConvexity/StrictConvexAtOfLtConvexEnvelope.lean),
   is the qualitative claim: u(X₀) < Γ(f)(X₀) implies that u is strictly convex
   at X₀. Part (b),
   [`exists_forall_diam_section_le`](../MongeAmpere/Statements/StrictConvexity/ExistsForallDiamSectionLe.lean),
   is the uniform claim σ(0⁺) = 0, stated without defining σ: for every η > 0
   there is ρ₀ > 0 such that every admissible configuration has sections
   {u ≤ L_{X₀} + ρ} of diameter at most η for 0 < ρ < ρ₀. The print bounds
   neither Ω nor the dependence on the dimension; part (b) assumes Ω ⊆ B_R, so
   ρ₀ also depends on n and R. The modulus of continuity ω of f enters only
   through its values on the boundary data; a modulus is a nondecreasing,
   nonnegative function on [0, ∞).

7. **p. 133, Corollary 3.** *Definition supplied and interpretation.* The print
   gives neither a definition of Gauss curvature in the viscosity sense nor a
   proof. The Lean definition
   [`HasGaussCurvatureBetween`](../MongeAmpere/Statements/StrictConvexity/HasGaussCurvatureBetween.lean)
   writes ∂Γ near each direction e as the graph of
   ψ_e(y) = sup{t : Jy + te ∈ Γ} over the unit ball of e^⊥ (for every unit
   vector e and every orthonormal frame J of e^⊥), and imposes the viscosity
   inequalities λ₁(1 + |∇φ|²)^{(n+1)/2} ≤ det D²φ ≤ λ₂(1 + |∇φ|²)^{(n+1)/2}
   on −ψ_e, with convex test functions in the upper bound. Further readings:
   Γ is compact and n ≥ 2; the normalization is B̄₁ ⊆ Γ ⊆ B̄ₙ; "strictly
   convex C¹ surface" means that every supporting hyperplane meets Γ in exactly
   one point and every boundary point has a unique outward unit normal
   ([`supportingHyperplane_inter_eq_singleton_of_hasGaussCurvatureBetween`](../MongeAmpere/Statements/StrictConvexity/SupportingHyperplaneInterEqSingletonOfHasGaussCurvatureBetween.lean));
   the "strict convexity modulus" is the diameter σ of boundary caps, the "C¹
   modulus" is the modulus τ of the normal map, and both moduli are uniform
   over the class and depend on n as well as λ₁, λ₂
   ([`exists_forall_diam_cap_le_of_hasGaussCurvatureBetween`](../MongeAmpere/Statements/StrictConvexity/ExistsForallDiamCapLeOfHasGaussCurvatureBetween.lean),
   which states σ(0⁺) = 0 and τ(0⁺) = 0).

8. **pp. 133–134, Corollary 4.** *Definitions supplied, explicit hypotheses.*
   The print: "If ∂Ω is C^{1,α} and f is C^{1,α} for α > 1 − 2/n, then u is
   strictly convex on Ω." The Lean statement
   [`strictConvexAt_of_c1Alpha_boundary_data`](../MongeAmpere/Statements/StrictConvexity/StrictConvexAtOfC1AlphaBoundaryData.lean)
   assumes n ≥ 2, 1 − 2/n < α ≤ 1, a bounded convex domain, and boundary values
   u = F on ∂Ω, where:
   [`HasC1AlphaBoundary`](../MongeAmpere/Statements/StrictConvexity/HasC1AlphaBoundary.lean)
   asks for exactly one outward unit normal at each boundary point and an
   α-Hölder normal map; and
   [`IsC1Alpha`](../MongeAmpere/Statements/StrictConvexity/IsC1Alpha.lean) reads
   "F ∈ C^{1,α}(ℝⁿ)" locally (F is C¹ and DF is α-Hölder on every ball about the
   origin), since the print does not define the class. There is no separate
   function f: the boundary condition is u = F on ∂Ω. The conclusion adds that
   u is C¹ on Ω.

9. **All statements: hypotheses.** *Convention.* In Corollaries 1, 2 and 4 the
   hypothesis λ₁ ≤ λ₂ is kept, following the printed display 0 < λ₁ ≤ λ₂; in
   Theorem 1 it is not a hypothesis. Some hypotheses are kept although the
   proofs do not use them, so that the statements match the print: for example
   `[NeZero n]`, nonemptiness of Ω and λ₂ > 0 in Theorem 1.

10. **pp. 130–131, proof of Theorem 1.** *Supplied proof with explicit
    constants.* The existence of the half space {y ≥ 0} uses Straszewicz's
    theorem (exposed points are dense in the extreme points,
    [`extremePoints_subset_closure_exposedPoints`](../MongeAmpere/Convex/ExposedPointsDense.lean)).
    The normalization argument is isolated as "Lemma K" with an explicit
    constant
    ([`div_min_le_affineRatioConst_mul_rpow`](../MongeAmpere/StrictConvexity/AffineRatioEstimate.lean),
    constant `affineRatioConst`), built on affine invariance of the viscosity
    inequalities and rescaled forms of Lemmas 1 and 2. The paper's
    "ε > 0" in the family K_ε is used for 0 < ε < μ/Y, where μ and Y are the
    quantities defined in the restatement's Step 2. The printed strict bounds
    2 < d(Π₁*, Π₃*) < 2n become the non-strict bound ≤ 2n, which is all that
    is used.

11. **p. 132, proof of Corollary 1.** *Different route.* The print reduces to
    the normal form a)–c) by a change of variables and an appeal "as in
    Theorem 1". The formal proof
    ([`tendsto_div_zero_of_inner_le_of_strict_min`](../MongeAmpere/StrictConvexity/UniqueSupportingPlane.lean)) performs no
    linear change of variables: it applies Lemma K on the original domain with
    ℓ(x) = ⟨q, x − x₀⟩, and replaces the one-sided directional derivative by a
    limit of supporting slopes along a sequence.

12. **p. 133, proof of Corollary 2.** *Supplied proof.* The print's compactness
    sketch is written out
    ([`UniformSectionDiameter.lean`](../MongeAmpere/StrictConvexity/UniformSectionDiameter.lean),
    [`SectionDiameterCompactness.lean`](../MongeAmpere/StrictConvexity/SectionDiameterCompactness.lean)),
    with stability of viscosity inequalities under uniform convergence,
    properties of the convex envelope, and a quantitative form of the
    parenthetical claim "u − Γ(f) → 0 uniformly at ∂Ω", with an explicit rate
    that does not use the modulus of f. Part (a) is proved directly from
    Theorem 1 and Minkowski's theorem, without compactness. In part (b) the
    normalization uses f(z₀) − ω(2R) instead of min f, the auxiliary points are
    moved into the approximating domains, a one-sided Lipschitz bound is used,
    and the parameter t is fixed before the sequence index; the constants differ
    from the restatement's.

13. **pp. 133–134, proof of Corollary 4.** *Different route.* The print
    reduces to a chord along which u = Γ(f). The formal proof uses a chord along
    which u equals a supporting affine function
    ([`exists_affine_chord_of_not_strictConvexAt`](../MongeAmpere/StrictConvexity/ChordOfContact.lean)),
    which is what the barrier needs, and proves the estimate
    Γ(f) ≤ C|x′|^{1+α} by a reflection argument on boundary points over ±x′,
    using the height bound ⟨ν(x), z − x⟩ ≥ −C|z − x|^{1+α}, instead of local
    graph functions with Hölder gradients. The barrier constants (2C, C) become
    (4C₀, C₀), and x_n is scaled by the half-length of the chord so that the
    barrier dominates u on the whole boundary of the cylinder
    ([`false_of_chord_of_c1Alpha_boundary_data`](../MongeAmpere/StrictConvexity/C1AlphaBoundaryNoChord.lean)).

14. **p. 133, Corollary 3 (no printed proof).** *Supplied proof.* The proof is
    in [`Faces.lean`](../MongeAmpere/StrictConvexity/GaussCurvature/Faces.lean),
    [`LocalGraph.lean`](../MongeAmpere/StrictConvexity/GaussCurvature/LocalGraph.lean),
    [`HausdorffLimit.lean`](../MongeAmpere/StrictConvexity/GaussCurvature/HausdorffLimit.lean) and
    [`UniformModulus.lean`](../MongeAmpere/StrictConvexity/GaussCurvature/UniformModulus.lean).
    Compared with the restatement's proof: the gradient bound at the base point
    comes from the Lipschitz constant 2n of the local graph on the ball of
    radius 1/2; the face/zero-set correspondence uses an explicit orthonormal
    frame of e^⊥ and is proved inline, and its converse is proved by short
    segments; the uniformity uses an Arzelà–Ascoli subsequence (rather than
    convergence of the whole sequence) together with Blaschke selection; and the
    modulus τ of the normal map is obtained by showing that a limit point lies
    on the boundary of the limit body (from its supporting unit normal) and then
    using part (a).

15. **Standard facts.** *Proved instead of cited.* The print and the
    restatement use standard facts without proof (convexity facts, separation,
    Straszewicz, Minkowski, John's ellipsoid, Blaschke selection). In the
    formalization they are taken from Mathlib or proved in the project. John's
    theorem is proved with the source's exact radius n
    ([`exists_john_normalization`](../MongeAmpere/Convex/JohnNormalization.lean));
    Blaschke selection is
    [`blaschke_selection`](../MongeAmpere/Convex/Blaschke.lean).
    The Lipschitz bound for convex functions
    ([`lipschitzOnWith_of_ball_subset`](../MongeAmpere/Convex/LipschitzMinkowski.lean))
    carries an explicit positive margin s > 0 between the ball and the domain;
    it is false in Lean without it.

## Regularity (Comm. Pure Appl. Math. 44 (1991), 965–969)

### Errata

1. **p. 966, Lemma 1, conclusion "|U*(X)| ≤ C d^α(X, ∂Ω*) |inf_{Ω*} U*| ∼
   C d^α(X, ∂Ω*) μ*(Ω*)".** *Wrong exponent.* The comparison
   |inf U*| ∼ μ*(Ω*) should read |inf U*| ∼ μ*(Ω*)^{1/n}. The printed proof
   itself gives |U(X₀)|^n ≤ C d(X₀, ∂Ω) μ*(Ω*) and
   μ*(λΩ*) ≤ (1 − λ)^{−n} |inf U*|^n, that is, two-sided bounds between
   μ*(Ω*) and |inf U*|^n. Counterexample to the printed comparison for n ≥ 2:
   replacing U* by tU* (t > 0) keeps the domain and the hypothesis
   μ*(λΩ*) ≥ δμ*(Ω*) (both sides scale by tⁿ), multiplies |inf U*| by t and
   μ*(Ω*) by tⁿ; so |inf U*|/μ*(Ω*) is multiplied by t^{1−n}, and no constant
   depending only on δ, λ, R bounds it above and below. Effect: none on the
   theorems. The Lean statement
   [`exists_volume_subgradientImage_bounds_of_centroid_mass`](../MongeAmpere/Statements/InteriorC1Alpha/ExistsVolumeSubgradientImageBoundsOfCentroidMass.lean)
   states c Mⁿ ≤ μ(S) ≤ C Mⁿ and |v(x)| ≤ C M d(x, ∂S)^{1/n}, where
   M = −min v.

### Deviations

| # | Location | Kind | Lean statement |
| --- | --- | --- | --- |
| 1 | p. 965, det D²U = dμ | definition supplied | `subgradientImage`, `IsAlexandrovMeasure`, `existsUnique_alexandrovMeasure` |
| 2 | p. 965, Property P1 | weakened hypothesis, definition made explicit | `HasSectionDoubling` |
| 3 | p. 966, Theorem 1 | interpretation | `HasContactSetAlternative`, `hasContactSetAlternative_of_hasSectionDoubling` |
| 4 | p. 966, Lemma 1 | explicit hypotheses and constants | `exists_volume_subgradientImage_bounds_of_centroid_mass` |
| 5 | pp. 966–967, Theorem 1′ | interpretation, explicit convergence | `hasContactSetAlternative_of_tendstoUniformlyOn` |
| 6 | p. 967, Lemma 2 | explicit hypotheses | `exists_sectionCone_half_le_mul` |
| 7 | p. 968, Theorem 2 | reformulated (quantitative), explicit exponent | `exists_holder_gradient_bound_of_hasSectionDoubling` |
| 8 | p. 965, bounded densities | interpretation, added smooth case | `exists_holderOnWith_gradient_of_density_bounds`, `isAlexandrovMeasure_withDensity_det_fderiv_gradient` |
| 9 | p. 967, proof of Lemma 2 | different route | route only |
| 10 | p. 968, proof of Theorem 2 | different route | route only |

1. **p. 965, "det D_ij U = dμ" in the Alexandrov sense.** *Definition
   supplied.* The subgradient image ∂u(E) is taken relative to the open convex
   domain D
   ([`subgradientImage`](../MongeAmpere/Statements/InteriorC1Alpha/SubgradientImage.lean)), and
   "det D²u = dμ" means μ(E) = |∂u(E)| for every Borel set E
   ([`IsAlexandrovMeasure`](../MongeAmpere/Statements/InteriorC1Alpha/IsAlexandrovMeasure.lean)).
   Existence and uniqueness of this measure for a convex function on an open
   convex set is proved
   ([`existsUnique_alexandrovMeasure`](../MongeAmpere/Statements/InteriorC1Alpha/ExistsUniqueAlexandrovMeasure.lean)).

2. **p. 965, Property P1.** *Weakened hypothesis; definition made explicit.*
   The print asks μ(Ω) ≤ Cμ(½Ω) for every section Ω = {U < l}, "taking as
   origin the center of mass of Ω". The Lean predicate
   [`HasSectionDoubling`](../MongeAmpere/Statements/InteriorC1Alpha/HasSectionDoubling.lean)
   asks it only for nonempty sections whose closure is compact and contained in
   the domain, with a constant A ≥ 1; ½Ω is the contraction by 1/2 about the
   centroid. This suffices for all proofs (the normalized domains are exhausted
   by lower sections), so every theorem using P1 is stronger than printed. The
   centroid and the contraction are defined in
   [`SectionDefs.lean`](../MongeAmpere/C1Alpha/SectionDefs.lean).

3. **p. 966, Theorem 1.** *Interpretation.* "{U = l_{X₀}} has no extremal
   points in the domain of definition of U" is read as: for every affine L that supports u at a
   point x₀ of D, the contact set Z = {x ∈ D | u(x) = L(x)} is {x₀} or has no
   extreme points
   ([`HasContactSetAlternative`](../MongeAmpere/Statements/InteriorC1Alpha/HasContactSetAlternative.lean),
   [`hasContactSetAlternative_of_hasSectionDoubling`](../MongeAmpere/Statements/InteriorC1Alpha/HasContactSetAlternativeOfHasSectionDoubling.lean)).
   For an open domain this agrees with the reading through the closure of Z.
   The print's "locally Lipschitz" is not assumed separately; convexity on the
   open domain implies it.

4. **p. 966, Lemma 1.** *Explicit hypotheses and constants.* The Lean
   statement [`exists_volume_subgradientImage_bounds_of_centroid_mass`](../MongeAmpere/Statements/InteriorC1Alpha/ExistsVolumeSubgradientImageBoundsOfCentroidMass.lean)
   makes convexity of the open set S explicit, takes the Alexandrov measure and
   the P1-type condition on S itself, and normalizes by "S contains a unit ball
   and has diameter at most D₀" (the centroid need not be the centre of that
   ball). The unspecified exponent α of the print is α = 1/n, and the
   conclusion includes the two-sided mass bounds with the corrected scaling
   (erratum 1).

5. **pp. 966–967, Theorem 1′.** *Interpretation; explicit convergence.* The
   print: "Let U be a uniform limit of solutions U_k as in Theorem 1." The Lean
   statement
   [`hasContactSetAlternative_of_tendstoUniformlyOn`](../MongeAmpere/Statements/InteriorC1Alpha/HasContactSetAlternativeOfTendstoUniformlyOn.lean)
   requires one P1 constant A for all U_k; allows varying open domains D_k that
   eventually contain every compact subset of the limit domain D; asks for
   uniform convergence on compact subsets of D; and concludes that the limit is
   convex and has the contact-set alternative. A common constant is necessary:
   on (−1, 1) the functions u_k(x) = max(0, −x)² + x²/k have Alexandrov
   densities between 2/k and 2 + 2/k, so each satisfies P1 with its own
   constant, but their uniform limit max(0, −x)² touches the plane 0 along
   [0, 1), whose endpoint 0 is an extreme point inside the domain.

6. **p. 967, Lemma 2.** *Explicit hypotheses.* The Lean statement
   [`exists_sectionCone_half_le_mul`](../MongeAmpere/Statements/InteriorC1Alpha/ExistsSectionConeHalfLeMul.lean)
   assumes the normalization (a)–(c) on an open convex set S with
   B₁ ⊆ S ⊆ Bₙ, u convex and continuous on the closure, u = 1 on ∂S, u(x₀) = 0
   and u ≥ 0, with the cones h_α expressed by the gauge of the section
   (`sectionCone`, defined in
   [`SectionDefs.lean`](../MongeAmpere/C1Alpha/SectionDefs.lean)).
   It concludes h_{1/2} ≤ γh₁ everywhere and h_{1/2} < γh₁ away from the
   vertex, with γ < 1 depending only on n and the P1 constant.

7. **p. 968, Theorem 2.** *Reformulated as a quantitative estimate; explicit
   exponent.* The print states that a strictly convex solution is C^{1,α} with
   norm depending on the Lipschitz norm and on the strict convexity, and defines
   α by 2^{−α} = γ. The Lean statement
   [`exists_holder_gradient_bound_of_hasSectionDoubling`](../MongeAmpere/Statements/InteriorC1Alpha/ExistsHolderGradientBoundOfHasSectionDoubling.lean)
   is a quantitative bound on a compact set K: given a Lipschitz bound L on
   balls of radius r about points of K and a strict convexity margin t₀ on the
   spheres of radius r, u is differentiable on K and ∇u is β-Hölder on K with
   explicit constants depending on n, A, r, t₀, L. The exponent is
   β = a/(1 − a) with 2^{−a} = γ, where the statement provides γ in
   (2^{−1/2}, 1), so that 0 < β < 1: the printed iteration is in powers of section
   height, and converting heights to distances gives this exponent for the
   gradient. A Lipschitz bound on balls replaces the print's bound on
   subgradients. The qualitative local statement for general P1 measures is
   not stated as a separate Lean theorem; for bounded densities it is part of
   deviation 8.

8. **p. 965, solutions of 0 < λ₁ ≤ det D²U ≤ λ₂.** *Interpretation; added
   smooth case.* The introduction's claim (strictly convex solutions with
   bounded density are C^{1,α}) is
   [`exists_holderOnWith_gradient_of_density_bounds`](../MongeAmpere/Statements/InteriorC1Alpha/ExistsHolderOnWithGradientOfDensityBounds.lean):
   the Alexandrov measure has a density f, a.e.-measurable with values in
   [0, ∞], with λ₁ ≤ f ≤ λ₂ almost everywhere (weaker than pointwise bounds).
   It concludes P1 with the constant 2ⁿλ₂/λ₁ and, for strictly convex u,
   differentiability and a Hölder gradient on compact sets, with an exponent
   depending only on n, λ₁, λ₂. A companion statement
   [`isAlexandrovMeasure_withDensity_det_fderiv_gradient`](../MongeAmpere/Statements/InteriorC1Alpha/IsAlexandrovMeasureWithDensityDetFderivGradient.lean)
   checks that for C² convex u the Alexandrov measure has density det D²u.

9. **p. 967, proof of Lemma 2 (compactness).** *Different route.* The print
   argues by compactness and Theorem 1′. In the formal proof: the bound
   "u_j(z) ≤ 1/2 implies a ball of fixed radius about z lies in S_j" is passed to
   the Hausdorff limit directly, without a boundary estimate for the limit
   function; the mass comparison and the two-sided gauge bounds of the
   restatement are not formalized, since only ρ ≤ r₁(e) ≤ 2n is used; and
   equicontinuity comes from the local Lipschitz bound for bounded convex
   functions and a countable dense set
   ([`HausdorffInteriorMargin.lean`](../MongeAmpere/C1Alpha/HausdorffInteriorMargin.lean))
   rather than from subgradient bounds. Convexity of the limit is taken from
   Theorem 1′.

10. **p. 968, proof of Theorem 2.** *Different route.* Only the non-strict half
    h_{1/2} ≤ γh₁ of Lemma 2 is used. The iteration over dyadic heights and
    the conversion to a Hölder bound for the gradient are in
    [`DyadicSectionIteration.lean`](../MongeAmpere/C1Alpha/DyadicSectionIteration.lean).

## W^{2,p} (Ann. of Math. 131 (1990), 135–150)

### Errata

1. **p. 136, Theorem 3.** *Typo.* The equation is printed as
   "det D_ij(w) = f in Γ"; the domain is Ω. (The boundary condition
   w|_{∂Ω} = g is printed correctly.) Effect: none.

2. **p. 136, proof of Lemma 2.** *Gap (a printed step is false).* With
   v* = v + ε − δ(1 − r²) the proof asserts "v*|_{B_{1−ε/δ}} ≤ u". This holds
   only where δ(1 − |x|²) ≥ 2ε. Counterexample: u ≡ 0 and v ≡ ε on B₁, with
   δ > ε > 0. Then v* = 2ε − δ(1 − |x|²), and on the sphere |x| = 1 − ε/δ we
   get δ(1 − |x|²) = 2ε − ε²/δ < 2ε, so v* > 0 = u there, hence also at nearby
   points of B_{1−ε/δ}. The printed statement of Lemma 2 is true; the
   restatement proves it with a cone-shaped comparison function instead of the
   quadratic one. Effect: none. The formal development does not use Lemma 2; it
   uses the variant Lemma 2A
   ([`mem_subgradientImage_ball_of_abs_sub_le`](../MongeAmpere/Viscosity/Alexandrov/RelativeSubdifferential.lean)).

3. **p. 137, proof of the Remark; p. 138, proof of Lemma 3(a).** *Typo.* In the
   proof of the Remark the point X₂ is normalized to e₁, but the argument then
   uses u = 0 at −e₁ and ⟨∇u(X), X + e₁⟩ > 0, which fit X₂ = −e₁; and the
   excluded cone is around −e₁, printed "−e_n". In the proof of
   Lemma 3(a), "u = v on ∂Ω" should be "on ∂𝒪", the boundary of the
   neighbourhood 𝒪 where the comparison is made. Effect: none.

4. **pp. 141–142, Lemma 7.** *Typo and wrong constant.* (i) The sublevel set is
   printed as "S⁰_μ = {X : u(X) < u(X₀ + μ)}"; it should be u(X₀) + μ.
   (ii) The normalization "∏ α_i/2 = 1" of the ellipsoid
   E = {Σ((x_i − x_i⁰)/α_i)² = 1} and the conclusion "|α_i − 2| < Cδ^{1/3}"
   are inconsistent with the level sets of a solution close to |x|²/2:
   they should read ∏ α_i²/2 = 1 (that is, ∏ α_i = 2^{n/2}) and
   |α_i² − 2| < Cδ^{1/3}. Counterexample to the printed form: Ω = B₁ and
   u = (|x|² − 1)/2 (so f ≡ 1), X₀ = 0. Then S_μ is the sphere of radius
   √(2μ) = √2·γ, and S_μ ⊆ N_δ(γE) with δ = C(γ^{3/2} + ε^{1/2}) forces every
   α_i → √2 as μ → 0, so ∏ α_i → 2^{n/2} ≠ 2ⁿ and |α_i − 2| → 2 − √2. The same normalization is repeated on p. 143,
   where the next sentence ("E₀ becomes B_{√2}(X₀)" under a map of
   determinant 1) needs ∏ α_i = 2^{n/2}. Effect:
   none on the theorems; Lemma 7 is used only in the proof of Theorem 2, in the
   corrected form.

5. **p. 142, proof of Lemma 7.** *Wrong constants.* Printed:
   "1 − Cδ + Σ x_i²/2 ≤ w ≤ 1 + Cδ + Σ x_i²/2" and "|D_ij w − ½δ_ij| < Cδ^{1/3}".
   Since w vanishes on ∂Ω, which lies within δ of ∂B₁, the bounds should read
   ½(|x|² − 1) − Cδ ≤ w ≤ ½(|x|² − 1) + Cδ, and the Hessian comparison should be
   |D_ij w − δ_ij|. Counterexample to the printed bounds: Ω = B₁ and
   w = (|x|² − 1)/2 satisfy Mw = 1 and w = 0 on ∂B₁, while the printed lower
   bound gives w ≥ 3/2 − Cδ > 0 there; and D²w = I, not ½I. Effect: none.

6. **pp. 145–146, Lemma 8.** *Wrong constants; typos.* For the barrier
   h = −x_n^{1/n}(1 − |x′|²/2) the determinant is printed as
   ((n − 1)/n) x_n^{−1}(1 − |x′|²/2) − ((n − 1)/n²) x_n^{−1}|x′|². The correct
   value is n^{−2} x_n^{−1}[(n − 1)(1 − |x′|²/2) − |x′|²] (expand the printed
   Hessian by the Schur complement). "x¹" stands for x′, and on p. 146
   "C = C(n₁C₁, C₂)" should be C(n, C₁, C₂). Effect: none; the printed lower
   bound (n − 1)/n² for |x′| < 1/2, x_n < 1/4 still holds with the corrected
   value when n ≥ 2. The formal proof of Lemma 8
   ([`ball_subset_of_detHessianLE_of_eq_one_on_frontier`](../MongeAmpere/W2p/InnerBall.lean))
   uses a different barrier argument (deviation 12).

7. **p. 147, property ii).** *Wrong exponent.* Printed:
   "0 ≤ Cμ^{1+σ/2} ≤ min rad S_μ ≤ max rad S_μ ≤ Cμ^{1−σ/2}". The exponents
   should be ½ ± σ (from the preceding display,
   S_μ ⊂ T_μ(N B_{√(2μ)}(X₀)) with ‖T_μ‖, ‖T_μ⁻¹‖ ≤ μ^{−σ}). Any exponents
   ½ ± O(σ) serve the argument; the print may have meant (1 ± σ)/2. Counterexample to the upper bound: Ω = B₁,
   u = (|x|² − 1)/2, X₀ = 0. The sections S_μ are balls of radius √(2μ), and
   √(2μ) ≤ Cμ^{1−σ/2} fails as μ → 0 whenever σ < 1. Effect: none; the formal
   route to Theorem 1 does not use this property (deviation 10).

8. **pp. 148–149, the covering step.** *Typo.* On p. 148,
   "A^k = A_{m^k} ∩ B^k" should be A_{M^k} ∩ B^k. On p. 149 the count of |A^k|
   ends with "= ε̄3ⁿ|∪ ⅓E^l| = ε̄3ⁿ|A^{(k−1)}|"; the last step is an inequality
   ≤ (the sets ⅓E^l are disjoint subsets of A^{(k−1)}, but need not cover it).
   Effect: none.

9. **p. 149, proof of Theorem 1(b).** *Typo (wrong reference).* Printed: "we
    need a localization lemma, saying that our solutions are strictly convex in
    Ω uniformly on f. This is precisely the statement of Corollary 1 of [C2]."
    [C2] is the localization paper; its Corollary 1 is the statement on unique
    supporting planes, and the uniform strict convexity is its Corollary 2.
    Effect: none; the formal proof of Theorem 1(b) uses Corollary 2(b) of the
    localization paper
    ([`exists_forall_diam_section_le`](../MongeAmpere/Statements/StrictConvexity/ExistsForallDiamSectionLe.lean)).

### Deviations

| # | Location | Kind | Lean statement |
| --- | --- | --- | --- |
| 1 | p. 135, Theorem 1(a) | explicit hypotheses, strengthened, reformulated | `exists_hasW2qBound_of_detHessian_near_one` |
| 2 | p. 137, viscosity solutions | convention made explicit, reformulated | `DetHessianGEFun`, `DetHessianLEFun` |
| 3 | p. 135, W^{2,p} and C^{2,α} norms | encoding | `HasWeakDerivOn`, `HasW2qBound`, `HasC2AlphaBound` |
| 4 | p. 135, Theorem 1(b) | changed dependence, added hypotheses | `exists_hasW2qBound_of_continuous_density` |
| 5 | p. 135, Theorem 2 | quantitative, supplied proof | `exists_hasC2AlphaBound_of_holder_density` |
| 6 | p. 149, localization in Theorems 4 and 5 | supplied statement | `exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt` |
| 7 | p. 149, Theorem 4 | definition supplied, interpretation | `IsViscosityGaussCurvature`, `exists_hasW2qBound_and_hasC2AlphaBound_of_isViscosityGaussCurvature` |
| 8 | p. 149, Theorem 5 | interpretation, explicit hypotheses | `exists_hasW2qBound_and_hasC2AlphaBound_of_c1Alpha_boundary_data` |
| 9 | p. 136, Theorem 3 and cited results | stated and proved | the seven input theorems |
| 10 | pp. 146–149, proof of Theorem 1(a) | different route | route only |
| 11 | pp. 141–144, Lemma 7 and Corollary 2 | corrected exponents and ranges | route only (Lemma 7 used for Theorem 2) |
| 12 | pp. 136–141, Lemmas 1–6, Corollary 1, Lemma 8 | supplied proofs, explicit constants | route only |
| 13 | p. 149, proof of Theorem 1(b) | different route | route only |
| 14 | p. 146 and p. 149, from A_λ to L^p | different route | route only |
| 15 | pp. 137–138, Lemma 3 | different route | route only |
| 16 | p. 136, Theorem 3(b) (model solution) | different route | route only |
| 17 | supplied steps of the restatement | corrected | route only |

1. **p. 135, Theorem 1(a).** *Explicit hypotheses; strengthened;
   reformulated.* The Lean statement
   [`exists_hasW2qBound_of_detHessian_near_one`](../MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundOfDetHessianNearOne.lean)
   assumes n ≥ 2, an open convex Ω with B₁ ⊆ Ω ⊆ Bₙ, u continuous on the
   closure, convex, u = 0 on ∂Ω, and 1 − ε ≤ det D²u ≤ 1 + ε in the viscosity
   sense with ε ≤ ε₀(n, q); f is never assumed continuous (only these two
   inequalities are used). The exponent is called q, with 1 < q < ∞. The bound
   is on Ω_ρ = {x ∈ Ω | dist(x, ∂Ω) > ρ} for every ρ ∈ (0, 1/2], with
   C = C(n, q, ρ), instead of on B_{1/2}. The printed "u ∈ W^{2,p}(B_{1/2})" is
   not stated separately: B_{1/2} ⊆ Ω_{1/2} because B₁ ⊆ Ω.

2. **p. 137, Definition b) (viscosity solution).** *Convention made
   explicit; reformulated.* The print: "u is a viscosity solution of Mu = f if it
   is a sub and super solution; that is, if for any C^{2,α} function v, with
   Mv ≤ f (resp. ≥ f), u − v cannot have a strict local maximum (resp.
   minimum)." The print does not say that the test functions are convex. The
   paper's proof of Lemma 3(a) treats them as convex, and the localization paper
   leaves the same point implicit (localization deviation 1). We make it
   explicit: test functions in the supersolution half are convex. Without this,
   genuine solutions would be excluded in even dimensions: for n = 2,
   u = |x|²/2, f ≡ 1 and v = −|x|²/2 we have Mv = 1 ≥ f, while u − v = |x|² has
   a strict local minimum at 0. The Lean definitions
   [`DetHessianGEFun`](../MongeAmpere/Statements/InteriorW2p/DetHessianGEFun.lean) and
   [`DetHessianLEFun`](../MongeAmpere/Statements/InteriorW2p/DetHessianLEFun.lean) use a
   pointwise condition instead of the printed neighbourhood condition: a C²
   test function (the print says C^{2,α}) touches at a point, which need not be
   a strict extremum, and the inequality uses f at that point. With constant f
   they coincide with the Lean definitions used for the localization paper
   (`DetHessianGE`, `DetHessianLE`). The restatement proves (Lemma A(e)) that
   for continuous f this is equivalent to the printed form with convex test
   functions; that equivalence is not formalized.

3. **p. 135, Sobolev and Hölder norms.** *Encoding.* "u ∈ W^{2,q}(V) with
   ‖u‖ ≤ C" is
   [`HasW2qBound`](../MongeAmpere/Statements/InteriorW2p/HasW2qBound.lean): every weak
   derivative of order at most two
   ([`HasWeakDerivOn`](../MongeAmpere/Statements/InteriorW2p/HasWeakDerivOn.lean)) exists
   on V, lies in L^q(V) and has L^q norm at most C (the maximum of these norms,
   equivalent to the usual Sobolev norm up to factors depending on n).
   "u ∈ C^{2,α}(V) with norm ≤ C" is
   [`HasC2AlphaBound`](../MongeAmpere/Statements/InteriorW2p/HasC2AlphaBound.lean) on an
   open V: u is C² with u, Du, D²u bounded by C and D²u α-Hölder with constant
   C. "Locally" (W^{2,q}_loc, C^{2,α}_loc) means a bound on every open V with
   compact closure in the domain.

4. **p. 135, Theorem 1(b).** *Changed dependence; added hypotheses.* The print
   assumes "f continuous and strictly positive" and bounds the norm by
   "C(p, σ) with σ the modulus of continuity of f". The Lean statement
   [`exists_hasW2qBound_of_continuous_density`](../MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundOfContinuousDensity.lean)
   assumes f continuous on Ω̄ with λ₁ ≤ f ≤ λ₂ (λ₁ > 0) and
   |f(x) − f(y)| ≤ ω(|x − y|) for a modulus ω (nondecreasing on [0, ∞),
   ω(0⁺) = 0), and bounds ‖u‖_{W^{2,q}(Ω_ρ)} by C(n, q, ρ, λ₁, λ₂, ω) for every
   ρ ∈ (0, 1/2]. The dependence on λ₁, λ₂ cannot be dropped: for f ≡ t the
   solution is t^{1/n}w_Ω, whose norm grows like t^{1/n} while the modulus is 0.
   We read the printed C(p, σ) as suppressing this dependence.

5. **p. 135, Theorem 2.** *Quantitative statement; supplied proof.* The print
   states "If f ∈ C^α, then u ∈ C^{2,α}" and gives a one-sentence proof
   (p. 149). The Lean statement
   [`exists_hasC2AlphaBound_of_holder_density`](../MongeAmpere/Statements/InteriorW2p/ExistsHasC2AlphaBoundOfHolderDensity.lean)
   assumes 0 < α < 1, λ₁ ≤ f ≤ λ₂ with λ₁ > 0 and |f(x) − f(y)| ≤ F|x − y|^α on
   Ω̄, and bounds ‖u‖_{C^{2,α}(Ω_ρ)} by C(n, α, ρ, λ₁, λ₂, F), with the printed
   exponent α. The proof is a complete improvement-of-flatness argument
   ([`Assembly.lean`](../MongeAmpere/InteriorC2Alpha/Assembly.lean) and the
   `Thm2*` modules), which uses Lemma 7(i), (ii) at a single height.

6. **p. 149, localization in Theorems 4 and 5.** *Supplied statement.* The
   printed proofs of Theorems 4 and 5 localize by citing the localization paper.
   The formalization isolates the local result as Theorem L
   ([`exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt`](../MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundAndHasC2AlphaBoundOfStrictConvexAt.lean)):
   for n ≥ 1, a convex domain U, f continuous and positive on U, and u convex,
   strictly convex at every point and a viscosity solution of det D²u = f,
   u ∈ W^{2,q}_loc(U) for every 1 ≤ q < ∞, and u ∈ C^{2,α}_loc(U) when f is
   α-Hölder on compact subsets (0 < α < 1).

7. **p. 149, Theorem 4.** *Definition supplied; interpretation.* The print
   defines neither the viscosity sense of 𝒢(X) = f(X, ν) nor what "∂Γ is
   locally a W^{2,p} graph" means, and gives a one-line proof. The Lean
   definition
   [`IsViscosityGaussCurvature`](../MongeAmpere/Statements/InteriorW2p/IsViscosityGaussCurvature.lean)
   uses the local graphs ψ_e(y) = max{t : Jy + te ∈ Γ} for every unit vector e
   and every orthonormal frame J of e^⊥, with the viscosity inequalities for
   −ψ_e and right-hand side f(X₀, ν_φ)(1 + |∇φ|²)^{(n+1)/2} (convex test
   functions in the upper bound). The Lean statement
   [`exists_hasW2qBound_and_hasC2AlphaBound_of_isViscosityGaussCurvature`](../MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundAndHasC2AlphaBoundOfIsViscosityGaussCurvature.lean)
   assumes n ≥ 2, Γ compact convex with B̄₁ ⊆ Γ ⊆ B̄ₙ, f continuous on
   ℝⁿ × Sⁿ⁻¹ with λ₁ ≤ f ≤ λ₂, and concludes that every ψ_e is W^{2,q}_loc on the
   ball of radius 1/2 in ℝⁿ⁻¹ for every q < ∞, and C^{2,α}_loc there when f is
   locally α-Hölder. The statement is qualitative.

8. **p. 149, Theorem 5.** *Interpretation; explicit hypotheses.* The print:
   "In Theorems 1 and 2, replace u|_{∂Ω} = 0 by u|_{∂Ω} = g with
   ∂Ω ∈ C^{1+α} and g ∈ C^{1+α}, α > 1 − 2/n; then the conclusion of Theorem 4
   holds." We read "the conclusion of Theorem 4" as the local conclusions of
   Theorems 1 and 2: the Lean statement
   [`exists_hasW2qBound_and_hasC2AlphaBound_of_c1Alpha_boundary_data`](../MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundAndHasC2AlphaBoundOfC1AlphaBoundaryData.lean)
   assumes n ≥ 2, 1 − 2/n < α ≤ 1, a bounded convex domain with C^{1,α}
   boundary and g ∈ C^{1,α} in the sense of the localization paper (its
   deviation 8), f continuous and positive on Ω̄, and concludes
   u ∈ W^{2,q}_loc(Ω) for every q < ∞ and u ∈ C^{2,α′}_loc(Ω) when f is locally
   α′-Hölder.

9. **p. 136, Theorem 3, and other cited results.** *Stated and proved.* The
   results the paper cites from the literature are stated as Lean theorems and
   proved in the project:
   the solvability of the smooth Dirichlet problem (Caffarelli–Nirenberg–Spruck;
   [`existsUnique_smooth_dirichlet`](../MongeAmpere/Statements/Classical/ExistsUniqueSmoothDirichlet.lean)),
   Pogorelov's interior estimate
   ([`exists_abs_mul_norm_hessian_le`](../MongeAmpere/Statements/Classical/ExistsAbsMulNormHessianLe.lean)),
   the Evans–Krylov estimate
   ([`exists_holder_hessian_of_concave_elliptic`](../MongeAmpere/Statements/Classical/ExistsHolderHessianOfConcaveElliptic.lean)),
   Alexandrov's existence and uniqueness theorem
   ([`existsUnique_alexandrov_dirichlet`](../MongeAmpere/Statements/Classical/ExistsUniqueAlexandrovDirichlet.lean)),
   the Schauder estimate
   ([`exists_hasC2AlphaBound_of_nondivergence`](../MongeAmpere/Statements/Classical/ExistsHasC2AlphaBoundOfNondivergence.lean)),
   Morrey's embedding
   ([`exists_holder_weak_gradient_of_w2p_loc`](../MongeAmpere/Statements/Classical/ExistsHolderWeakGradientOfW2pLoc.lean))
   and the area inequality for Lipschitz maps
   ([`nullMeasurableSet_image_and_volume_image_le_of_lipschitzWith`](../MongeAmpere/Statements/Classical/NullMeasurableSetImageAndVolumeImageLeOfLipschitzWith.lean)).
   Theorem 3(a) is stated with C^∞ data, as in Caffarelli–Nirenberg–Spruck (the
   print says C⁴), on smooth uniformly convex domains given by a defining
   function
   ([`IsSmoothUniformlyConvexDomain`](../MongeAmpere/Statements/InteriorW2p/IsSmoothUniformlyConvexDomain.lean)).
   Theorem 3(b) is replaced by deviation 16. The localization paper's
   Corollary 3(a) is also used (in Theorem 4) and is proved there.

10. **pp. 146–149, proof of Theorem 1(a).** *Different route.* The formal proof
    does not follow the paper's route through Lemma 7 and Corollary 2 (the
    ellipsoids T_μ⁻¹B₁). It follows the restatement's route through sections
    S_t(x₀) = {u < ℓ_{x₀} + t} and their engulfing property: model solution
    (Lemma M) → Lemmas 4, 5, 6 → Corollary 1 → section estimates (Lemmas N, G)
    → engulfing (Corollary 3(b)) → Lemmas D, U, P → decay of |A_λ| → Lemma W →
    Theorem 1(a). Reasons: the printed passage from a tangent paraboloid inside a
    normalized level set to the original solution needs roundness bounds whose
    constants are not uniform in μ; the maps T_μ are not continuous in μ, while
    the stopping argument needs a monotone family; and the printed finite
    overlapping selection is not justified for ellipsoids of unbounded
    eccentricity, whereas engulfing gives a Vitali-type selection directly. The
    stopping scale is the height t̄ = sup{t : R_t² > λt}, and the domains Ω_{ρ_k}
    shrink along the iteration so that every section used stays in Ω. The
    opening of the tangent paraboloid from above is λ^{2γ_n} (Lemma U:
    λ^{n−1} for n ≥ 3, λ³ for n = 2), which is at most the printed λ^{2n−1}
    for λ ≥ 1; the print attributes that bound to Lemma 7, and we read it as
    the bound Lemma 8 gives. The resulting exponent is q = (p − 1)/(2γ_n), in
    place of the printed "L^{p/2(n−1)}". Key modules:
    [`DensityEstimate.lean`](../MongeAmpere/W2p/Decay/DensityEstimate.lean),
    [`UpperParaboloid.lean`](../MongeAmpere/W2p/Decay/UpperParaboloid.lean),
    [`MeasureDecay.lean`](../MongeAmpere/W2p/Decay/MeasureDecay.lean),
    [`Engulfing.lean`](../MongeAmpere/Section/NearUnitDensity/Engulfing.lean),
    [`OpeningToSobolev.lean`](../MongeAmpere/W2p/OpeningToSobolev.lean).

11. **pp. 141–144, Lemma 7 and Corollary 2.** *Corrected exponents and
    ranges.* Lemma 7 is restated with the corrections of errata 4 and 5, at
    every base point of Ω_ρ, with explicit smallness ε₂(σ)
    ([`ShapeAtMinimum.lean`](../MongeAmpere/Section/NearUnitDensity/ShapeAtMinimum.lean)). In
    Corollary 2 the printed exponent Cσ/|log σ| and the step bound
    ‖T_{k+1}T_k⁻¹ − Id‖ ≤ Cσ^{1/2} are replaced by what the printed
    interpolation gives, an exponent of the form Cσ^{1/3}/|log μ₀(σ)| and steps
    of size Cσ^{1/3}; the normalizing map of an ellipsoid {xᵀAx ≤ 1} is taken
    as A^{1/2}; and the printed range μ < σ is replaced by
    μ ≤ μ* ≈ cσ²h_ρ, since at height μ the relative deviation of a section from
    an ellipsoid is of order μ^{1/2}. Only Lemma 7(i), (ii) at one height enter
    the proofs (of Theorem 2, hence of Theorems L, 4 and 5); Corollary 2 is
    restated in this form but not formalized.

12. **pp. 136–141 and 145–146, Lemmas 1–6, Corollary 1 and Lemma 8.**
    *Supplied proofs and explicit constants.* Lemma 1 is used only for the
    existence of a normalizing affine map, with (1/n)E ⊆ Ω̄ (for an open
    simplex the inscribed ellipsoid touches the facets). The Remark on p. 137
    becomes Lemma R with a different description of the exceptional set.
    Lemma 3 gets a supplied proof of its second half and two added parts.
    Lemma 4 is two-sided with explicit constants. Lemma 5 is proved in
    integrated form through the area formula and density points, for
    v ∈ C²(Ω) ∩ C(Ω̄) with D²v > 0 (the print: v convex of class C^{2,α}),
    with the Alexandrov bound in place of the viscosity bound; the degenerate
    case is not needed. Lemma 6 and Corollary 1 have explicit constants
    C₆(n, ρ)ε^{1/2} and N(n, ρ). Lemma 8 is proved by reduction to the
    localization paper's barrier lemma, without the hypotheses it does not
    need.

13. **p. 149, proof of Theorem 1(b).** *Different route.* The print localizes
    with the uniform strict convexity of the localization paper and applies
    part (a). The formal proof
    ([`exists_hasW2qBound_of_continuous_of_inputs`](../MongeAmpere/W2p/ContinuousDensityAssembly.lean))
    takes the uniform strict convexity from
    [`exists_forall_diam_section_le`](../MongeAmpere/Statements/StrictConvexity/ExistsForallDiamSectionLe.lean),
    transports the opening function of Theorem 1(a) through each normalizing
    map, takes the supremum over a finite cover, and applies Lemma W once on
    Ω_ρ, instead of transporting the W^{2,q} bound of part (a) and patching weak
    derivatives. C¹ regularity of u comes from Lemma N(a) for the normalized
    solution. This avoids a change of variables for weak derivatives and a
    patching argument.

14. **p. 146 and p. 149, from the decay of |A_λ| to an L^p bound.** *Different
    route.* Lemma W derives D²u ∈ L^q from the decay of |A_λ| through second
    difference quotients
    ([`exists_hasWeakDerivOn_of_pointwise_paraboloid`](../MongeAmpere/W2p/Sobolev/PointwiseParaboloid.lean)); neither Alexandrov's
    theorem nor a separate argument excluding a singular part of D²u is needed.
    The weak limit of the difference quotients is obtained from the Riesz
    representation in the weighted Hilbert space L²(hW dx) and an ultrafilter
    limit of the pairings
    ([`exists_abs_le_integral_mul_eq_of_tendsto`](../MongeAmpere/W2p/Sobolev/LpWeakLimit.lean)),
    instead of the duality (L^{q′})* = L^q and density of smooth functions, and
    gives the pointwise bound |D_vv u| ≤ 2Θ|v|².

15. **pp. 137–138, Lemma 3.** *Different route.* In parts (b), (c), (d) the
    passage from balls to Borel sets uses the Besicovitch Vitali family
    (`VitaliFamily.measure_le_of_frequently_le` in Mathlib; see
    [`ViscosityIffWeak.lean`](../MongeAmpere/Viscosity/Alexandrov/ViscosityIffWeak.lean)),
    instead of covering and density theorems, Radon–Nikodym, outer regularity
    and a separate absolute-continuity step. The upper bound in Lemma 3(a)
    uses the regularity paper's density formula for C² convex functions
    ([`isAlexandrovMeasure_withDensity_det_fderiv_gradient`](../MongeAmpere/Statements/InteriorC1Alpha/IsAlexandrovMeasureWithDensityDetFderivGradient.lean))
    instead of the area formula and injectivity of the gradient map
    ([`ViscosityOfAlexandrov.lean`](../MongeAmpere/Viscosity/Alexandrov/ViscosityOfAlexandrov.lean)).

16. **p. 136, Theorem 3(b) (interior bound for the model solution).**
    *Different route.* Theorem 3(b) is replaced by Lemma M
    ([`exists_model_solution`](../MongeAmpere/ModelSolution/Existence.lean)), proved from the
    cited results of deviation 9 for domains that need not be smooth, with
    explicit dependence C_P(n, ρ) on Ω_ρ; it gives w ∈ C³(Ω) with bounded D²w,
    D³w on Ω_ρ. In its last step no Arzelà–Ascoli subsequence is taken: an
    interpolation inequality and equicontinuity show that the derivatives of
    order at most three of the approximating solutions are uniformly Cauchy on
    Ω_ρ, so the whole sequence converges
    ([`exists_limit_contDiffOn_and_bounds`](../MongeAmpere/ModelSolution/PassageToLimit.lean)).

17. **Supplied steps of the restatement.** *Corrected.* Two steps that the
    restatement supplies (they are not in the print) needed repair; the
    conclusions are unchanged. In Lemma P (the restatement's version of the
    printed Remark on p. 147), Steps 2–4 are carried out for x₁ ∈ G ∩ S′
    rather than for all x₁ ∈ G, since Step 3 uses x₁ ∈ S′; Step 4 needs only
    this case ([`exists_volume_section_inter_setA_le`](../MongeAmpere/W2p/Decay/DensityEstimate.lean)). In
    Lemma 6, Step 4, the inclusion (1 − 2r)Ω_ρ ⊆ Ω_{ρ+r} is used for 2r < 1
    only; at 2r = 1 it fails (Ω = B₁, ρ = r = 1/2 gives Ω₁ = ∅), and the
    measure bound |Ω_{ρ+r}| ≥ (1 − 2nr)|Ω_ρ| is trivial there
    ([`volume_diff_contact_div_le`](../MongeAmpere/W2p/ContactSet/MeasureEstimate.lean)).

## How the formal proof route differs from the printed proofs

The Lean proofs follow the project's proof restatements, which keep the papers'
statements and, except where listed above, their arguments, and which supply
every step the print leaves out. Along the way the formalization:

- proves the classical inputs instead of citing them: John's ellipsoid with the
  exact radius n, Straszewicz's theorem, Blaschke selection, the
  Caffarelli–Nirenberg–Spruck, Pogorelov, Evans–Krylov, Alexandrov, Schauder
  and Morrey theorems, and the area inequality for Lipschitz maps (localization
  deviation 15, W^{2,p} deviation 9);
- proves Theorem 1 of the W^{2,p} paper through sections and engulfing rather
  than through the ellipsoids of Lemma 7 and Corollary 2 (W^{2,p} deviation 10),
  and Theorem 2 by improvement of flatness (W^{2,p} deviation 5);
- reuses results across the three papers: the W^{2,p} proofs use Corollaries 2(b),
  3(a) and 4 of the localization paper and the density formula of the regularity
  paper;
- fills many short routine steps that the print and the restatements assert
  without proof (convexity of auxiliary sets, measurability, identification of
  e^⊥ with ℝⁿ⁻¹, patching of local bounds). These do not change any statement
  and are not listed individually.

## Outside scope

- Localization paper: the weak (Alexandrov) solution argument on p. 129 and the
  Pogorelov example in the Remark after Theorem 1 (p. 130) are not formalized.
  The Remark says that {u = 0} "may be a line"; in the example it is a line
  segment, since u lives on a bounded domain.
- Regularity paper: the introduction's applications (harmonic measure, the
  Minkowski problem, rearrangement of vector fields) are background and are not
  formalized. The qualitative form of Theorem 2 for a general P1 measure is not
  a separate Lean theorem (regularity deviation 7).
- W^{2,p} paper: Corollaries 2, 2A, 3(a) on ellipsoids and the printed lemma
  comparing normalizing transformations (p. 147) are not used by any formal
  proof; Pogorelov's earlier two-dimensional result and Urbas's results (p. 135)
  are cited background.

## Sources used only as references

None of the papers' references is formalized as a source. The results the
W^{2,p} paper cites (Caffarelli–Nirenberg–Spruck, Pogorelov, Evans–Krylov,
Alexandrov, Schauder, Morrey, the Lipschitz area inequality) and the standard
facts used by the localization paper are proved in the project as described
above, from statements written by the project; no other pinned source is used.
