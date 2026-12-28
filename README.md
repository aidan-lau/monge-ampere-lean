# Monge–Ampère regularity in Lean

[![Lean build and audit](https://github.com/aidan-lau/monge-ampere-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/aidan-lau/monge-ampere-lean/actions/workflows/lean_action_ci.yml)
[![Comparator](https://github.com/aidan-lau/monge-ampere-lean/actions/workflows/comparator.yml/badge.svg)](https://github.com/aidan-lau/monge-ampere-lean/actions/workflows/comparator.yml)

A complete Lean 4 / Mathlib formalization of three papers of L. A. Caffarelli on the
regularity of solutions of the Monge–Ampère equation, together with 24 further
theorems, among them special cases of the Caffarelli–Nirenberg–Spruck and Evans–Krylov theorems,
Pogorelov's estimate, Alexandrov's theorem, the Caffarelli–Gutiérrez Harnack inequality, and the
boundary regularity theorems of Savin and Trudinger–Wang. This page states every theorem: first those
of [the three papers](#the-three-papers), then the [other theorems](#other-theorems-proved-here).

Every result listed below is proved: there is no `sorry`, no custom axiom, and each theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Notation

Each theorem is stated in ordinary notation, with a link to the exact Lean statement.

- $n \ge 1$ is the dimension, $B_r(x)$ is the ball of radius $r$ about $x$, and $B_r = B_r(0)$.
  $C(a, b)$ is a constant that depends only on $a$ and $b$. A *convex domain* is a nonempty open convex set.
- **Viscosity solutions.** A convex $u$ satisfies $\det D^2u \ge f$ in $\Omega$ if
  $\det D^2\varphi(x_0) \ge f(x_0)$ whenever $\varphi$ is $C^2$ near $x_0 \in \Omega$ and $u - \varphi$ has a
  local maximum at $x_0$. It satisfies $\det D^2u \le f$ if $\det D^2\varphi(x_0) \le f(x_0)$ whenever
  $\varphi$ is $C^2$ and convex near $x_0$ and $u - \varphi$ has a local minimum at $x_0$.
- **Alexandrov solutions.** $\partial u(A)$ is the set of slopes of the affine functions that support $u$ at a
  point of $A$. A convex $u$ is an *Alexandrov solution* of $\det D^2u = \mu$ in $\Omega$ if
  $|\partial u(A)| = \mu(A)$ for every Borel $A \subseteq \Omega$; $\mu$ is then the *Monge–Ampère measure* of $u$.
- **Strict convexity at a point.** $u$ is *strictly convex at* $x_0$ if every affine function that supports $u$
  at $x_0$ touches $u$ only at $x_0$.
- **Sections.** $S_h(u, x) = \lbrace y \in \Omega : u(y) < u(x) + \nabla u(x) \cdot (y - x) + h\rbrace$.
- **Domains.** A *normalized domain* is an open convex $\Omega$ with $B_1 \subseteq \Omega \subseteq B_n$, and
  $\Omega_\rho = \lbrace x \in \Omega : \mathrm{dist}(x, \partial\Omega) > \rho\rbrace$. A *smooth uniformly convex domain* is a
  bounded convex domain whose boundary is a $C^\infty$ hypersurface with all principal curvatures positive.
  A bounded *uniformly convex domain* with $C^{k,\alpha}$ boundary is a bounded convex domain
  $\Omega = \lbrace\varrho < 0\rbrace$, where $\varrho \in C^{k,\alpha} _ {\mathrm{loc}}(\mathbb{R}^n)$ and, for some $c > 0$,
  $\nabla\varrho \ne 0$ and $D^2\varrho \ge cI$ on $\lbrace\varrho = 0\rbrace$; for $C^3$ boundary, $\varrho \in C^3(\mathbb{R}^n)$.
- **$C^{1,\alpha}$ data.** A convex domain has $C^{1,\alpha}$ boundary if it has a unique outward unit normal at every
  boundary point and the normal is $\alpha$-Hölder on $\partial\Omega$. A function is of class $C^{1,\alpha}$ if it is
  $C^1$ on $\mathbb{R}^n$ and its gradient is $\alpha$-Hölder on every ball.

## The three papers

Each public statement lives alone in a file under `MongeAmpere/Statements/`, and each shared
definition in a file under `MongeAmpere/Defs/`; the proofs are in the other folders, by topic.
Every declaration below is in the namespace `MongeAmpere`. Each paper has an entry module, so it can
be imported on its own.

### Localization and strict convexity — `import MongeAmpere.Entry.StrictConvexity`

L. A. Caffarelli, *A localization property of viscosity solutions to the Monge–Ampère
equation and their strict convexity*, Ann. of Math. **131** (1990), 129–134.

Throughout, $0 < \lambda_1 \le \lambda_2$, $\Omega$ is a convex domain, and we say that $u$ solves (1) if
it is a convex viscosity solution of

$$
\lambda_1 \le \det D^2u \le \lambda_2 \quad \text{in } \Omega. \qquad (1)
$$

**Theorem 1** (localization).
Let $u \ge 0$ solve (1).
If the set $\lbrace x \in \Omega : u(x) = 0\rbrace$ is not a single point, then it has no extreme points.

— [`extremePoints_zeroSet_eq_empty`](MongeAmpere/Statements/StrictConvexity/ExtremePointsZeroSetEqEmpty.lean)

**Corollary 1** (unique supporting plane).
Let $u$ solve (1).
If $u$ is strictly convex at $x_0 \in \Omega$, then exactly one affine function supports $u$ at $x_0$.
If $u$ is strictly convex at every point of $\Omega$, then $u \in C^1(\Omega)$.

— [`existsUnique_isSupportingAt_of_strictConvexAt`](MongeAmpere/Statements/StrictConvexity/ExistsUniqueIsSupportingAtOfStrictConvexAt.lean)

**Corollary 2(a)** (strict convexity below the convex envelope).
Let $\Omega$ be bounded, $f \in C(\partial\Omega)$, and let $u \in C(\overline\Omega)$ solve (1) with $u = f$ on $\partial\Omega$.
Let $\Gamma(f)$ be the supremum of the affine functions that lie below $f$ on $\partial\Omega$.
If $X_0 \in \Omega$ and $u(X_0) < \Gamma(f)(X_0)$, then $u$ is strictly convex at $X_0$, and

$$
\mathrm{diam} \lbrace x \in \overline\Omega : u(x) \le u(X_0) + p \cdot (x - X_0) + \rho\rbrace \to 0\text{ as }\rho \downarrow 0
$$

for the slope $p$ of every affine function that supports $u$ at $X_0$.

— [`strictConvexAt_of_lt_convexEnvelope`](MongeAmpere/Statements/StrictConvexity/StrictConvexAtOfLtConvexEnvelope.lean)

**Corollary 2(b)** (uniformity).
Let $R, \delta, \eta > 0$ and let $\omega \ge 0$ be nondecreasing on $[0, \infty)$.
There is $\rho_0(n, R, \lambda_1, \lambda_2, \delta, \omega, \eta) > 0$ such that, in the setting of Corollary 2(a), if

$$
\Omega \subseteq B_R, \quad |f(x) - f(z)| \le \omega(|x - z|)\text{ on }\partial\Omega, \quad u(X_0) + \delta \le \Gamma(f)(X_0),
$$

then for all $0 < \rho < \rho_0$

$$
\mathrm{diam} \lbrace x \in \overline\Omega : u(x) \le u(X_0) + p \cdot (x - X_0) + \rho\rbrace \le \eta.
$$

— [`exists_forall_diam_section_le`](MongeAmpere/Statements/StrictConvexity/ExistsForallDiamSectionLe.lean)

**Setting of Corollary 3** (Gauss curvature bounds).
Let $n \ge 2$, and let $\Gamma$ be compact and convex with $\overline{B} _ 1 \subseteq \Gamma \subseteq \overline{B} _ n$.
The Gauss curvature of $\partial\Gamma$ lies between $\lambda_1$ and $\lambda_2$ in the viscosity sense:
for every unit vector $e$, the function $v(y) = -\max\lbrace t : y + te \in \Gamma\rbrace$ satisfies

$$
\lambda_1 (1 + |\nabla v|^2)^{(n+1)/2} \le \det D^2v \le \lambda_2 (1 + |\nabla v|^2)^{(n+1)/2}
$$

in the unit ball of $e^\perp$, in the viscosity sense.

**Corollary 3(a)**.
Every supporting hyperplane of $\Gamma$ meets $\Gamma$ at exactly one point,
and $\Gamma$ has a unique outward unit normal at every boundary point.

— [`supportingHyperplane_inter_eq_singleton_of_hasGaussCurvatureBetween`](MongeAmpere/Statements/StrictConvexity/SupportingHyperplaneInterEqSingletonOfHasGaussCurvatureBetween.lean)

**Corollary 3(b)** (uniformity).
For $\eta > 0$ there are $\rho_0, r_0 > 0$, depending only on $n, \lambda_1, \lambda_2, \eta$, such that for all such $\Gamma$:

$$
\mathrm{diam} \lbrace x \in \Gamma : \nu \cdot (x - p) \ge -\rho\rbrace \le \eta\text{ for }p \in \partial\Gamma\text{ and }0 < \rho < \rho_0,
$$

where $\nu$ is the outward unit normal at $p$; and

$$
|\nu_p - \nu_q| \le \eta\text{ for }p, q \in \partial\Gamma\text{ with }|p - q| < r_0,
$$

where $\nu_p, \nu_q$ are the outward unit normals at $p$ and $q$.

— [`exists_forall_diam_cap_le_of_hasGaussCurvatureBetween`](MongeAmpere/Statements/StrictConvexity/ExistsForallDiamCapLeOfHasGaussCurvatureBetween.lean)

**Corollary 4** (Hölder boundary data).
Let $n \ge 2$ and $1 - 2/n < \alpha \le 1$. Let $\Omega$ be bounded with $C^{1,\alpha}$ boundary, and $F \in C^{1,\alpha}$.
Let $u \in C(\overline\Omega)$ solve (1) with $u = F$ on $\partial\Omega$.
Then $u$ is strictly convex at every point of $\Omega$, and $u \in C^1(\Omega)$.

— [`strictConvexAt_of_c1Alpha_boundary_data`](MongeAmpere/Statements/StrictConvexity/StrictConvexAtOfC1AlphaBoundaryData.lean)

### Some regularity properties — `import MongeAmpere.Entry.InteriorC1Alpha`

L. A. Caffarelli, *Some regularity properties of solutions of Monge Ampère equation*,
Comm. Pure Appl. Math. **44** (1991), 965–969.

**Setting and property (P1)** (section doubling).
$D$ is a convex domain and $u$ is convex in $D$.
For a bounded convex set $S$, $aS$ is the contraction of $S$ by the factor $a$ about its centroid.
$u$ has property (P1) with constant $A \ge 1$ if

$$
|\partial u(S)| \le A  |\partial u(\tfrac12 S)|
$$

for every nonempty $S = \lbrace x \in D : u(x) < \ell(x)\rbrace$, $\ell$ affine, that is compactly contained in $D$.

**Monge–Ampère measure**.
There is exactly one Borel measure $\mu$ with $\mu(E) = |\partial u(E \cap D)|$ for every Borel set $E$,
and it is finite on compact subsets of $D$.

— [`existsUnique_alexandrovMeasure`](MongeAmpere/Statements/InteriorC1Alpha/ExistsUniqueAlexandrovMeasure.lean)

**Monge–Ampère measure of a smooth function**.
If $u \in C^2(D)$, then the Monge–Ampère measure of $u$ has density $\det D^2u$ on $D$.

— [`isAlexandrovMeasure_withDensity_det_fderiv_gradient`](MongeAmpere/Statements/InteriorC1Alpha/IsAlexandrovMeasureWithDensityDetFderivGradient.lean)

**Lemma 1** (boundary estimate).
Let $0 < a, \delta < 1$ and $D_0 > 0$. There are $c, C > 0$, depending only on $n, D_0, a, \delta$, such that:
Let $S$ be open and convex, containing a ball of radius $1$, with $\mathrm{diam}  S \le D_0$.
Let $v \in C(\overline S)$ be convex with $v = 0$ on $\partial S$ and $\min v = -M < 0$.
If $|\partial v(aS)| \ge \delta  |\partial v(S)|$, then

$$
c M^n \le |\partial v(S)| \le C M^n,
$$

$$
|v(x)| \le C M  \mathrm{dist}(x, \partial S)^{1/n}\text{ for }x \in S.
$$

— [`exists_volume_subgradientImage_bounds_of_centroid_mass`](MongeAmpere/Statements/InteriorC1Alpha/ExistsVolumeSubgradientImageBoundsOfCentroidMass.lean)

**Theorem 1** (contact sets).
Let $u$ have property (P1), and let the affine function $L$ support $u$ at a point of $D$.
Then $\lbrace x \in D : u(x) = L(x)\rbrace$ is a single point or has no extreme points.

— [`hasContactSetAlternative_of_hasSectionDoubling`](MongeAmpere/Statements/InteriorC1Alpha/HasContactSetAlternativeOfHasSectionDoubling.lean)

**Theorem 1′** (contact sets of limits).
Let $u_j$ be convex in convex domains $D_j$, with property (P1) for one common constant $A$.
Suppose that every compact subset of $D$ lies in $D_j$ for all large $j$,
and that $u_j \to u$ uniformly on compact subsets of $D$.
Then $u$ is convex and satisfies the conclusion of Theorem 1.

— [`hasContactSetAlternative_of_tendstoUniformlyOn`](MongeAmpere/Statements/InteriorC1Alpha/HasContactSetAlternativeOfTendstoUniformlyOn.lean)

**Lemma 2** (comparison of section cones).
For $A \ge 1$ there is $\gamma(n, A) \in (0, 1)$ such that:
Let $S$ be a normalized domain and $u \in C(\overline S)$ convex with property (P1) in $S$ with constant $A$,

$$
u \ge 0, \quad u = 1\text{ on }\partial S, \quad u(x_0) = 0\text{ for some }x_0 \in S.
$$

Let $h_t$ be the cone with $h_t(x_0) = 0$ and $h_t = t$ on $\partial\lbrace u < t\rbrace$, linear on rays from $x_0$.
Then $h_{1/2} \le \gamma  h_1$, with strict inequality away from $x_0$.

— [`exists_sectionCone_half_le_mul`](MongeAmpere/Statements/InteriorC1Alpha/ExistsSectionConeHalfLeMul.lean)

**Theorem 2** (interior gradient Hölder estimate).
For $A \ge 1$ there is $\beta(n, A) > 0$ such that:
Let $u$ be strictly convex in $D$ with property (P1) with constant $A$.
Let $K \subset D$ be compact, $r, t_0 > 0$ and $L \ge 1$. Suppose that for every $x \in K$
the ball $\overline{B} _ {2r}(x)$ lies in $D$, $u$ is $L$-Lipschitz on $\overline{B} _ r(x)$, and

$$
u(y) - u(x) - p \cdot (y - x) > t_0\text{ for }|y - x| = r\text{ and every }p \in \partial u(x).
$$

Then $u$ is differentiable at every point of $K$, and with $C = C(n, A, r, t_0, L)$

$$
|\nabla u(y) - \nabla u(x)| \le C |y - x|^\beta\text{ for }x, y \in K,
$$

$$
|u(y) - u(x) - \nabla u(x) \cdot (y - x)| \le C |y - x|^{1+\beta}\text{ for }x \in K\text{ and }y\text{ near }x.
$$

— [`exists_holder_gradient_bound_of_hasSectionDoubling`](MongeAmpere/Statements/InteriorC1Alpha/ExistsHolderGradientBoundOfHasSectionDoubling.lean)
The Lean statement gives the constant and the size of the neighborhood explicitly.

**Bounded densities**.
For $0 < \lambda_1 \le \lambda_2$ there is $\beta(n, \lambda_1, \lambda_2) > 0$ such that:
Let the Monge–Ampère measure of $u$ in $D$ have a density $f$
with $\lambda_1 \le f \le \lambda_2$ almost everywhere.
Then $u$ has property (P1) with $A = 2^n \lambda_2 / \lambda_1$.
If $u$ is also strictly convex, then $u$ is differentiable in $D$,
and $\nabla u$ is $\beta$-Hölder on every compact subset of $D$.

— [`exists_holderOnWith_gradient_of_density_bounds`](MongeAmpere/Statements/InteriorC1Alpha/ExistsHolderOnWithGradientOfDensityBounds.lean)

### Interior $W^{2,p}$ estimates — `import MongeAmpere.Entry.InteriorW2p`

L. A. Caffarelli, *Interior* $W^{2,p}$ *estimates for solutions of the Monge–Ampère equation*,
Ann. of Math. **131** (1990), 135–150.

**Setting of Theorems 1 and 2**.
$n \ge 2$, $\Omega$ is a normalized domain, $0 < \rho \le 1/2$,
$u \in C(\overline\Omega)$ is convex with $u = 0$ on $\partial\Omega$.
In this paper all equations for $\det D^2u$ are meant in the viscosity sense.

**Theorem 1(a)** (right-hand side close to 1).
Let $1 < q < \infty$. There are $\varepsilon_0(n, q) > 0$ and $C(n, q, \rho)$ such that,
if $1 - \varepsilon \le \det D^2u \le 1 + \varepsilon$ in $\Omega$ with $\varepsilon \le \varepsilon_0$, then

$$
\Vert u\Vert _ {W^{2,q}(\Omega_\rho)} \le C.
$$

— [`exists_hasW2qBound_of_detHessian_near_one`](MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundOfDetHessianNearOne.lean)

**Theorem 1(b)** (continuous right-hand side).
Let $1 < q < \infty$, $0 < \lambda_1 \le \lambda_2$, and let $\omega$ be a modulus of continuity.
There is $C(n, q, \rho, \lambda_1, \lambda_2, \omega)$ such that, if $\det D^2u = f$ in $\Omega$, where $f \in C(\overline\Omega)$ and

$$
\lambda_1 \le f \le \lambda_2, \quad |f(x) - f(y)| \le \omega(|x - y|)\text{ on }\overline\Omega,
$$

then

$$
\Vert u\Vert _ {W^{2,q}(\Omega_\rho)} \le C.
$$

— [`exists_hasW2qBound_of_continuous_density`](MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundOfContinuousDensity.lean)

**Theorem 2** (Hölder right-hand side).
Let $0 < \alpha < 1$, $0 < \lambda_1 \le \lambda_2$ and $F \ge 0$.
There is $C(n, \alpha, \rho, \lambda_1, \lambda_2, F)$ such that, if $\det D^2u = f$ in $\Omega$, where

$$
\lambda_1 \le f \le \lambda_2, \quad |f(x) - f(y)| \le F |x - y|^\alpha\text{ on }\overline\Omega,
$$

then

$$
\Vert u\Vert _ {C^{2,\alpha}(\Omega_\rho)} \le C.
$$

— [`exists_hasC2AlphaBound_of_holder_density`](MongeAmpere/Statements/InteriorW2p/ExistsHasC2AlphaBoundOfHolderDensity.lean)

**Theorem L** (local regularity).
Let $U$ be a convex domain and $f \in C(U)$ with $f > 0$.
Let $u$ be a convex solution of $\det D^2u = f$ in $U$ that is strictly convex at every point of $U$.
Then $u \in W^{2,q} _ {\mathrm{loc}}(U)$ for every $1 \le q < \infty$.
If $f \in C^{\alpha} _ {\mathrm{loc}}(U)$ with $0 < \alpha < 1$, then $u \in C^{2,\alpha} _ {\mathrm{loc}}(U)$.

— [`exists_hasW2qBound_and_hasC2AlphaBound_of_strictConvexAt`](MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundAndHasC2AlphaBoundOfStrictConvexAt.lean)

**Theorem 4** (prescribed Gauss curvature).
Let $n \ge 2$, and let $\Gamma$ be compact and convex with $\overline{B} _ 1 \subseteq \Gamma \subseteq \overline{B} _ n$.
Let $f$ be continuous on $\mathbb{R}^n \times S^{n-1}$ with $0 < \lambda_1 \le f \le \lambda_2$.
For a unit vector $e$ let $\psi_e(y) = \max\lbrace t : y + te \in \Gamma\rbrace$, $y \in e^\perp$,
and let $B'$ be the ball of radius $1/2$ about $0$ in $e^\perp$.
Suppose that the Gauss curvature of $\partial\Gamma$ at $X$ is $f(X, \nu)$ in the viscosity sense,
where $\nu$ is the outward unit normal at $X$: for every unit vector $e$, the function $v = -\psi_e$ satisfies

$$
\det D^2v = f(X, \nu) (1 + |\nabla v|^2)^{(n+1)/2}, \quad X = y + \psi_e(y) e, \quad \nu = \frac{\nabla v + e}{(1 + |\nabla v|^2)^{1/2}}
$$

in the unit ball of $e^\perp$, in the viscosity sense, where $\nabla v$ is read as the gradient of the test function.
Then $\psi_e \in W^{2,q} _ {\mathrm{loc}}(B')$ for every $1 \le q < \infty$.
If $f$ is locally $\alpha$-Hölder with $0 < \alpha < 1$, then $\psi_e \in C^{2,\alpha} _ {\mathrm{loc}}(B')$.

— [`exists_hasW2qBound_and_hasC2AlphaBound_of_isViscosityGaussCurvature`](MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundAndHasC2AlphaBoundOfIsViscosityGaussCurvature.lean)

**Theorem 5** (Hölder boundary data).
Let $n \ge 2$ and $1 - 2/n < \alpha \le 1$. Let $\Omega$ be a bounded convex domain with $C^{1,\alpha}$ boundary,
$g \in C^{1,\alpha}$, and $f \in C(\overline\Omega)$ with $f > 0$.
Let $u \in C(\overline\Omega)$ be a convex solution of $\det D^2u = f$ in $\Omega$ with $u = g$ on $\partial\Omega$.
Then $u \in W^{2,q} _ {\mathrm{loc}}(\Omega)$ for every $1 \le q < \infty$.
If $f \in C^{\alpha'} _ {\mathrm{loc}}(\Omega)$ with $0 < \alpha' < 1$, then $u \in C^{2,\alpha'} _ {\mathrm{loc}}(\Omega)$.

— [`exists_hasW2qBound_and_hasC2AlphaBound_of_c1Alpha_boundary_data`](MongeAmpere/Statements/InteriorW2p/ExistsHasW2qBoundAndHasC2AlphaBoundOfC1AlphaBoundaryData.lean)

## Other theorems proved here

The classical theorems that the three papers cite are proved here, not assumed, in the cases that are
needed, together with related regularity theorems from the literature. In particular, only special cases of
the Caffarelli–Nirenberg–Spruck and Evans–Krylov theorems are proved. The [notation](#notation) is the same as above.

### The Dirichlet problem for the Monge–Ampère equation

**Caffarelli–Nirenberg–Spruck theorem, special case** (smooth Dirichlet problem, constant right-hand side).
Let $U \subset \mathbb{R}^n$ be a smooth uniformly convex domain, $\Lambda > 0$ a constant and $g \in C^\infty(\mathbb{R}^n)$.
Then there is a unique convex $w \in C^\infty(\overline U)$ with

$$
\det D^2w = \Lambda\text{ in }U, \quad w = g\text{ on }\partial U.
$$

— [`existsUnique_smooth_dirichlet`](MongeAmpere/Statements/Classical/ExistsUniqueSmoothDirichlet.lean)

Only this special case is proved. The general theorem allows a variable right-hand side, for example
$\det D^2w = f(x)$ with $f > 0$ smooth. In Lean:

```lean
theorem existsUnique_smooth_dirichlet {n : ℕ} [NeZero n] {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsSmoothUniformlyConvexDomain U) {Λ : ℝ} (hΛ : 0 < Λ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ w : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w (closure U) ∧
      ConvexOn ℝ (closure U) w ∧ (∀ x ∈ U, (fderiv ℝ (gradient w) x).det = Λ) ∧
      (∀ x ∈ frontier U, w x = g x) ∧
      ∀ w' : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ ∞ w' (closure U) →
        ConvexOn ℝ (closure U) w' → (∀ x ∈ U, (fderiv ℝ (gradient w') x).det = Λ) →
        (∀ x ∈ frontier U, w' x = g x) → EqOn w' w (closure U)
```

**Alexandrov's theorem** (Dirichlet problem with measure data).
Let $\Omega$ be bounded, open and convex, $\mu$ a Borel measure with $\mu(\Omega) < \infty$,
and $\ell$ an affine function.
Then there is a convex $u \in C(\overline\Omega)$, unique on $\overline\Omega$, that is an Alexandrov solution of

$$
\det D^2u = \mu\text{ in }\Omega, \quad u = \ell\text{ on }\partial\Omega.
$$

— [`existsUnique_dirichlet_isMongeAmpereMeasure`](MongeAmpere/Statements/Cited/ExistsUniqueDirichletIsMongeAmpereMeasure.lean)

**Alexandrov's theorem, unit density**.
Let $U$ be a bounded convex domain.
Then there is a convex $w \in C(\overline U)$, unique on $\overline U$, that is an Alexandrov solution of

$$
\det D^2w = 1\text{ in }U, \quad w = 0\text{ on }\partial U.
$$

— [`existsUnique_alexandrov_dirichlet`](MongeAmpere/Statements/Classical/ExistsUniqueAlexandrovDirichlet.lean)

**Alexandrov maximum principle**.
There is $C(n)$ such that, for every bounded open convex $\Omega$
and every convex $u \in C(\overline\Omega)$ with $u = 0$ on $\partial\Omega$,

$$
|u(x)|^n \le C  \mathrm{diam}(\Omega)^{n-1}  \mathrm{dist}(x, \partial\Omega)  |\partial u(\Omega)|\text{ for all }x \in \Omega.
$$

— [`exists_abs_pow_le_volume_subdifferentialImage`](MongeAmpere/Statements/Cited/ExistsAbsPowLeVolumeSubdifferentialImage.lean)

### Interior regularity for the Monge–Ampère equation

**Pogorelov's interior estimate**.
For $M \ge 1$ there is $C(n, M)$ such that:
Let $U$ be a smooth uniformly convex domain and $v \in C^4(\overline U)$ convex with

$$
\det D^2v = 1\text{ in }U, \quad v = 0\text{ on }\partial U, \quad |v| + |\nabla v| \le M\text{ in }U.
$$

Then $|v(x)|  \Vert D^2v(x)\Vert \le C$ for all $x \in U$.

— [`exists_abs_mul_norm_hessian_le`](MongeAmpere/Statements/Classical/ExistsAbsMulNormHessianLe.lean)

**Pogorelov's interior estimate on general convex sets**.
For every $M$ there is $C(n, M)$ such that:
Let $S$ be bounded, open and convex,
and let $u$ be convex and smooth up to the boundary of $S$, with

$$
\det D^2u = 1\text{ in }S, \quad u = 0\text{ on }\partial S, \quad |\nabla u| \le M\text{ in }S.
$$

Then $-u(x)  D^2u(x)[v, v] \le C |v|^2$ for all $x \in S$ and $v \in \mathbb{R}^n$.

— [`exists_neg_mul_hessian_le_of_det_eq_one`](MongeAmpere/Statements/Cited/ExistsNegMulHessianLeOfDetEqOne.lean)

**Caffarelli's localization theorem**.
Let $0 < \lambda \le \Lambda$, and let $u$ be convex in a bounded open convex $\Omega$ with

$$
\lambda |A| \le |\partial u(A)| \le \Lambda |A|\text{ for all Borel }A \subseteq \Omega.
$$

If the affine function $\ell$ supports $u$ at a point of $\Omega$, then the contact set

$$
\lbrace x \in \Omega : u(x) = \ell(x)\rbrace
$$

is a single point or has no exposed points.

— [`contactSet_eq_singleton_or_exposedPoints_eq_empty`](MongeAmpere/Statements/Cited/ContactSetEqSingletonOrExposedPointsEqEmpty.lean)

**Volume of sections**.
For $0 < \lambda \le \Lambda$ there are $c, C > 0$, depending only on $n, \lambda, \Lambda$, such that:
Let $V \in C^2(G)$ be convex in an open convex $G$ with $\lambda \le \det D^2V \le \Lambda$.
Then

$$
c  t^{n/2} \le |S_t(V, x)| \le C  t^{n/2}
$$

for every section $S_t(V, x)$ that is compactly contained in $G$.

— [`exists_volume_section_bounds`](MongeAmpere/Statements/Cited/ExistsVolumeSectionBounds.lean)

**Setting of the next two theorems**.
$G$ is open and convex with $B_1 \subseteq G \subseteq B_D$, and $V \in C^2(G) \cap C(\overline G)$ is convex with

$$
0 < \lambda \le \det D^2V \le \Lambda\text{ in }G, \quad V = 0\text{ on }\partial G.
$$

**Shrinking of sections**.
There are $\delta \in (0, 1)$ and $t_0 \in (0, 1]$, depending only on $n, \lambda, \Lambda, D$, such that
for $x \in B_{1/2}$ and $0 < t \le t_0$ the closure of $S_t(V, x)$ lies in $G$, and

$$
S_{t/2}(V, x) - x \subseteq (1 - \delta)(S_t(V, x) - x).
$$

— [`exists_section_half_subset_homothety_image`](MongeAmpere/Statements/Cited/ExistsSectionHalfSubsetHomothetyImage.lean)

**Interior gradient Hölder estimate**.
There are $\beta \in (0, 1)$, $r_0 \in (0, 1/4]$ and $C \ge 1$, depending only on $n, \lambda, \Lambda, D$, such that

$$
0 \le V(y) - V(x) - \nabla V(x) \cdot (y - x) \le C |y - x|^{1+\beta}\text{ for }x \in B_{1/2}\text{, }y \in B_{r_0}(x).
$$

— [`exists_interior_c1Alpha_bound`](MongeAmpere/Statements/Cited/ExistsInteriorC1AlphaBound.lean)

**Interior second derivative Hölder estimate**.
Let $0 < \gamma < 1$, $\varrho > 0$, and let $G$ be open and convex with $B_1 \subseteq G \subseteq B_D$.
Let $V \in C(\overline G)$ be a strictly convex Alexandrov solution of

$$
\det D^2V = F\text{ in }G, \quad V = 0\text{ on }\partial G, \quad 0 < \lambda \le F \le \Lambda, \quad \Vert F\Vert _ {C^\gamma(G)} \le K.
$$

Then $V \in C^2(G)$, and with $C = C(n, \lambda, \Lambda, \gamma, D, \varrho, K)$

$$
|D^2V| \le C\text{ and }[D^2V] _ {C^\gamma} \le C\text{ on }\lbrace x \in G : \mathrm{dist}(x, \partial G) > \varrho\rbrace .
$$

— [`exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure`](MongeAmpere/Statements/Cited/ExistsInteriorC2AlphaBoundOfIsMongeAmpereMeasure.lean)

**Interior smoothness**.
Let $\Omega$ be open and convex, $f \in C^\infty(\Omega)$, and $u \in C^2(\Omega)$ with $D^2u > 0$ and $\det D^2u = f$ in $\Omega$.
Then $u \in C^\infty(\Omega)$, and $u$ is strictly convex in $\Omega$.

— [`contDiffOn_infty_and_strictConvexOn_of_det_eq`](MongeAmpere/Statements/Cited/ContDiffOnInftyAndStrictConvexOnOfDetEq.lean)

**Schauder bootstrap**.
Let $\Omega$ be open, $0 < \alpha < 1$, and $u \in C^{2,\alpha} _ {\mathrm{loc}}(\Omega)$ with $D^2u > 0$ and $\det D^2u = 1$ in $\Omega$.
Then $u \in C^\infty(\Omega)$.

— [`contDiffOn_infty_of_det_hessianMatrix_eq_one`](MongeAmpere/Statements/Cited/ContDiffOnInftyOfDetHessianMatrixEqOne.lean)

**Caffarelli–Gutiérrez Harnack inequality**.
Let $n \ge 2$ and $0 < \lambda \le \Lambda$. There is $C(n, \lambda, \Lambda) \ge 1$ such that:
Let $u \in C^2(\Omega)$ be convex in a bounded open convex $\Omega$ with $\lambda \le \det D^2u \le \Lambda$,
and let the closure of $S_{2h}(u, x_0)$ lie in $\Omega$. If $v \in C^2(S_{2h}(u, x_0))$ satisfies

$$
v \ge 0, \quad \mathrm{tr}(\mathrm{cof}(D^2u)  D^2v) = 0\text{ in }S_{2h}(u, x_0),
$$

then

$$
\sup_{S_h(u, x_0)} v \le C \inf_{S_h(u, x_0)} v.
$$

— [`exists_harnack_linearized_mongeAmpere`](MongeAmpere/Statements/Cited/ExistsHarnackLinearizedMongeAmpere.lean)

### Boundary regularity for the Monge–Ampère equation

Both theorems are stated for classical solutions; neither asserts that a solution exists.

**Savin's theorem** (global regularity, zero boundary data).
Let $0 < \alpha < 1$, let $\Omega$ be a bounded uniformly convex domain with $C^{2,\alpha}$ boundary,
and let $f \in C^\alpha(\overline\Omega)$ with $f \ge \lambda > 0$.
Let $u \in C^2(\Omega) \cap C(\overline\Omega)$ be convex with

$$
\det D^2u = f\text{ in }\Omega, \quad u = 0\text{ on }\partial\Omega.
$$

Then $u \in C^{2,\alpha}(\overline\Omega)$.

— [`exists_holderNormLE_two_of_isConvexDirichletSolution`](MongeAmpere/Statements/Cited/ExistsHolderNormLETwoOfIsConvexDirichletSolution.lean)

**Trudinger–Wang theorem** (global estimate).
Let $0 < \alpha < 1$, let $\Omega$ be a bounded uniformly convex domain with $C^3$ boundary,
$\varphi \in C^3(\overline\Omega)$, $\lambda > 0$ and $K \ge 0$. There is $C(n, \alpha, \Omega, \varphi, \lambda, K)$ such that:
Let $f \ge \lambda$ with $\Vert f\Vert _ {C^\alpha(\Omega)} \le K$, and let $u \in C^2(\Omega) \cap C(\overline\Omega)$ be convex with

$$
\det D^2u = f\text{ in }\Omega, \quad u = \varphi\text{ on }\partial\Omega.
$$

Then $\Vert u\Vert _{C^{2,\alpha}(\Omega)} \le C$.

— [`exists_holderNormLE_two_of_contDiffOn_boundaryData`](MongeAmpere/Statements/Cited/ExistsHolderNormLETwoOfContDiffOnBoundaryData.lean)

### Elliptic equations

Only special cases of the Evans–Krylov theorem are proved: equations $F(D^2v) = 0$, where $F$ depends only
on the Hessian and $v$ is already $C^4$, and the equation $\det D^2u = 1$ for $C^2$ solutions. The general
theorem also covers equations $F(D^2v, \nabla v, v, x) = 0$.

**Evans–Krylov theorem, special case** (equations in the Hessian only, $C^4$ solutions).
Let $0 < \lambda \le \Lambda$. There are $\bar\alpha \in (0, 1)$ and $C$, depending only on $n, \lambda, \Lambda$, such that:
Let $F$ be a concave function on the symmetric matrices with

$$
\lambda \Vert P\Vert \le F(A + P) - F(A) \le \Lambda \Vert P\Vert \text{ for all symmetric }A\text{ and all }P \ge 0.
$$

If $v \in C^4(B_1)$ satisfies $F(D^2v) = 0$ and $|v| \le M$ in $B_1$, then

$$
\Vert D^2v(x) - D^2v(y)\Vert \le C (M + |F(0)|)  |x - y|^{\bar\alpha}\text{ for }x, y \in B_{1/2}.
$$

— [`exists_holder_hessian_of_concave_elliptic`](MongeAmpere/Statements/Classical/ExistsHolderHessianOfConcaveElliptic.lean)

**Evans–Krylov theorem, special case** (the equation $\det D^2u = 1$).
Let $0 < \lambda \le \Lambda$. There is $\alpha(n, \lambda, \Lambda) \in (0, 1)$,
and for every $\varrho > 0$ there is $C(n, \lambda, \Lambda, \varrho)$, such that:
Let $u \in C^2(\Omega)$ with $\det D^2u = 1$ and $\lambda I \le D^2u \le \Lambda I$ in an open $\Omega$.
Then $[D^2u] _ {C^\alpha(\Omega')} \le C$ for every $\Omega'$ with $B_\varrho(x) \subseteq \Omega$ for all $x \in \Omega'$.

— [`exists_holderOnWith_hessian_of_det_eq_one`](MongeAmpere/Statements/Cited/ExistsHolderOnWithHessianOfDetEqOne.lean)

**Interior Schauder estimate**.
Let $0 < \alpha < 1$, $\lambda, \varrho > 0$ and $\Lambda \ge 0$. There is $C(n, \alpha, \lambda, \Lambda, \varrho)$ such that:
Let $u \in C^{2,\alpha} _ {\mathrm{loc}}(\Omega)$ be bounded, with $a^{ij} D_{ij}u = f$ in an open $\Omega$, where $f \in C^\alpha(\Omega)$ and

$$
a \ge \lambda I, \quad |a^{ij}| \le \Lambda, \quad [a^{ij}] _ {C^\alpha(\Omega)} \le \Lambda.
$$

Then for every $\Omega'$ with $B_\varrho(x) \subseteq \Omega$ for all $x \in \Omega'$

$$
\Vert u\Vert _ {C^{2,\alpha}(\Omega')} \le C \left( \sup_\Omega |u| + \Vert f\Vert _ {C^\alpha(\Omega)} \right).
$$

— [`exists_holderNormLE_two_interior_of_elliptic`](MongeAmpere/Statements/Cited/ExistsHolderNormLETwoInteriorOfElliptic.lean)

**Interior Schauder estimate on balls**.
Let $0 < \beta < 1$ and $\theta > 0$. There is $C(n, \beta, \theta)$ such that:
Let $a$ be symmetric on $B_{3/4}$ with $\theta I \le a \le \theta^{-1} I$ and $\Vert a^{ij}\Vert _ {C^\beta(B_{3/4})} \le \theta^{-1}$.
If $g \in C^{2,\beta} _ {\mathrm{loc}}(B_{3/4})$ satisfies $a^{ij} D_{ij}g = 0$ and $|g| \le M$ in $B_{3/4}$, then

$$
\Vert g\Vert _ {C^{2,\beta}(B_{1/2})} \le C M.
$$

— [`exists_hasC2AlphaBound_of_nondivergence`](MongeAmpere/Statements/Classical/ExistsHasC2AlphaBoundOfNondivergence.lean)

**Boundary Schauder estimate**.
Let $0 < \alpha < 1$, $\lambda, r > 0$ and $\Lambda \ge 0$. There is $C(n, \alpha, \lambda, \Lambda, r)$ such that:
Let $B_r^+ = B_r \cap \lbrace x_k > 0\rbrace$ for a coordinate $x_k$.
Let $u$ be $C^{2,\alpha}$ in $B_r^+$ up to the flat part $B_r \cap \lbrace x_k = 0\rbrace$, with $u = 0$ there, and

$$
a^{ij} D_{ij}u + b^i D_iu + cu = f\text{ in }B_r^+,
$$

where $a \ge \lambda I$, the coefficients $a^{ij}, b^i, c$ are bounded by $\Lambda$
with $\alpha$-Hölder constant at most $\Lambda$, and $f \in C^\alpha(B_r^+)$. Then

$$
\Vert u\Vert _ {C^{2,\alpha}(B_{r/2}^+)} \le C \left( \sup_{B_r^+} |u| + \Vert f\Vert _ {C^\alpha(B_r^+)} \right).
$$

— [`exists_holderNormLE_two_halfBall_of_elliptic`](MongeAmpere/Statements/Cited/ExistsHolderNormLETwoHalfBallOfElliptic.lean)

**Dirichlet problem for linear elliptic equations**.
Let $\Omega$ be a bounded domain with an exterior sphere at every boundary point.
Let $a \ge \lambda I$ with $\lambda > 0$, and $c \le 0$. Let $a^{ij}, b^i, c, f$ be bounded
and locally $\alpha$-Hölder in $\Omega$, $0 < \alpha < 1$, and let $\varphi \in C(\partial\Omega)$. Then

$$
a^{ij} D_{ij}u + b^i D_iu + cu = f\text{ in }\Omega, \quad u = \varphi\text{ on }\partial\Omega
$$

has a unique solution $u \in C(\overline\Omega) \cap C^{2,\alpha}_{\mathrm{loc}}(\Omega)$.

— [`existsUnique_dirichlet_of_elliptic`](MongeAmpere/Statements/Cited/ExistsUniqueDirichletOfElliptic.lean)

### Analysis

**Morrey's embedding** (local form).
Let $U \subseteq \mathbb{R}^n$ be open, $p > n$ and $v \in W^{2,p} _ {\mathrm{loc}}(U)$.
Then the weak gradient of $v$ has a representative
that is $(1 - n/p)$-Hölder on every compact subset of $U$.

— [`exists_holder_weak_gradient_of_w2p_loc`](MongeAmpere/Statements/Classical/ExistsHolderWeakGradientOfW2pLoc.lean)

**Area bound for Lipschitz maps**.
Let $\Phi : \mathbb{R}^n \to \mathbb{R}^n$ be Lipschitz and $F$ Lebesgue measurable.
Then $\Phi(F)$ is Lebesgue measurable, and

$$
|\Phi(F)| \le \int_F |\det D\Phi|.
$$

— [`nullMeasurableSet_image_and_volume_image_le_of_lipschitzWith`](MongeAmpere/Statements/Classical/NullMeasurableSetImageAndVolumeImageLeOfLipschitzWith.lean)

### Supporting theorems

These are proved in the topic folders. They are not among the frozen statements, so
`scripts/Audit.lean` and `lake comparator` do not check them individually.

**John's ellipsoid theorem**.
Let $K \subset \mathbb{R}^n$ be bounded, open, convex and nonempty.
There are a point $c$ and a positive definite matrix $A$ with

$$
c + A(B_1) \subseteq K \subseteq c + A(B_n).
$$

— [`exists_john_ellipsoid`](MongeAmpere/Convex/JohnEllipsoid/ExistsJohnEllipsoid.lean); version for compact sets: [`exists_john_normalization`](MongeAmpere/Convex/JohnNormalization.lean)

**Blaschke selection theorem**.
Every sequence of nonempty compact convex subsets of a closed ball in $\mathbb{R}^n$
has a subsequence that converges in the Hausdorff distance to a nonempty compact convex set.

— [`blaschke_selection`](MongeAmpere/Convex/Blaschke.lean)

**Straszewicz's theorem**.
The exposed points of a compact convex set in a finite-dimensional Euclidean space
are dense in its extreme points.

— [`extremePoints_subset_closure_exposedPoints`](MongeAmpere/Convex/ExposedPointsDense.lean)

**Comparison principle**.
Let $\Omega$ be bounded and open, and $u, v \in C^2(\Omega) \cap C(\overline\Omega)$ with

$$
D^2v \ge 0\text{ and }\det D^2u \le \det D^2v\text{ in }\Omega, \quad v \le u\text{ on }\partial\Omega.
$$

Then $v \le u$ in $\Omega$.

— [`le_of_det_hessianMatrix_le`](MongeAmpere/Dirichlet/Classical/ComparisonPrinciple.lean)

### Entry modules

`import MongeAmpere.Entry.ClassicalResults` gives the seven results in this table, and
`import MongeAmpere.Entry.CitedResults` gives the other 17 frozen theorems of this section. Each of
the seven can also be imported on its own. The labels (F3)–(F11) are the ones used in the Lean files.

| Result | Module | Lean declaration |
| --- | --- | --- |
| (F3) Area bound for Lipschitz maps | `MongeAmpere.Entry.LipschitzImage` | `nullMeasurableSet_image_and_volume_image_le_of_lipschitzWith` |
| (F7) Caffarelli–Nirenberg–Spruck, special case $\det D^2w = \Lambda$ constant | `MongeAmpere.Entry.SmoothDirichlet` | `existsUnique_smooth_dirichlet` |
| (F8a) Pogorelov | `MongeAmpere.Entry.PogorelovEstimate` | `exists_abs_mul_norm_hessian_le` |
| (F8b) Evans–Krylov, special case $F(D^2v) = 0$ with $v \in C^4$ | `MongeAmpere.Entry.EvansKrylov` | `exists_holder_hessian_of_concave_elliptic` |
| (F8c) Alexandrov, $\det D^2u = 1$ | `MongeAmpere.Entry.AlexandrovDirichlet` | `existsUnique_alexandrov_dirichlet` |
| (F9) Interior Schauder on balls | `MongeAmpere.Entry.InteriorSchauder` | `exists_hasC2AlphaBound_of_nondivergence` |
| (F11) Morrey | `MongeAmpere.Entry.MorreyEmbedding` | `exists_holder_weak_gradient_of_w2p_loc` |

Some declarations have an earlier name, kept as a deprecated alias in `MongeAmpere/Deprecated.lean`.

## Errata and deviations

[docs/ERRATA-AND-DEVIATIONS.md](docs/ERRATA-AND-DEVIATIONS.md) lists where the Lean
statements and proofs differ from the printed papers, and where the printed text is wrong.
No erratum affects a main result.

| Source | Errata | Deviations |
| --- | --- | --- |
| Localization (Ann. of Math. 131 (1990), 129–134) | 3 | 15 |
| Regularity (Comm. Pure Appl. Math. 44 (1991), 965–969) | 1 | 10 |
| $W^{2,p}$ (Ann. of Math. 131 (1990), 135–150) | 9 | 17 |

Headline items:

- **Lemma 7 of the $W^{2,p}$ paper (pp. 141–142).** The ellipsoid normalization $\prod \alpha_i/2 = 1$
  and the bound $|\alpha_i - 2| < C\delta^{1/3}$ should read $\prod \alpha_i = 2^{n/2}$ and $|\alpha_i^2 - 2| < C\delta^{1/3}$;
  the model solution $(|x|^2 - 1)/2$ on the unit ball shows this.
- **Theorem 1 of the $W^{2,p}$ paper** is proved through sections and their engulfing
  property instead of the printed ellipsoids of Lemma 7 and Corollary 2; the constant of
  Theorem 1(b) depends on the bounds $\lambda_1, \lambda_2$ of $f$ as well as on its modulus.
- **Regularity paper, Lemma 1 (p. 966).** The printed comparison $|\inf U^{\ast}| \sim \mu^{\ast}(\Omega^{\ast})$ should
  be $|\inf U^{\ast}| \sim \mu^{\ast}(\Omega^{\ast})^{1/n}$; Theorem 1′ needs one P1 constant for the whole sequence.
- **Localization paper.** Lemma 1 is printed for $n \ge 3$ only, but Theorem 1 and
  Corollaries 1–2, which use it, are stated for every dimension; the formalization uses
  another barrier exponent and proves them for all $n \ge 1$.

## Building

Requirements: `git` and [elan](https://github.com/leanprover/elan) (it installs the Lean
version named in `lean-toolchain`). About 8 GB of disk space.

```bash
git clone https://github.com/aidan-lau/monge-ampere-lean.git
cd monge-ampere-lean
lake exe cache get   # download the compiled Mathlib
lake build
```

Without `lake exe cache get`, `lake build` compiles Mathlib from source, which takes hours.

### Pinned dependencies

- Lean `v4.37.0-rc2` (`lean-toolchain`).
- Mathlib tag `v4.37.0-rc2`, commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`, required in
  `lakefile.toml`. Its commit and those of its dependencies are pinned in `lake-manifest.json`.

Do not run `lake update`: the library is checked only against these pinned versions.

## Checking

```bash
lake env lean --run scripts/Audit.lean   # axioms and statement surface of every public result
python3 scripts/check_frozen_anchors.py  # statement files match frozen-manifest.json
python3 scripts/check_modules.py         # module headers and file length
python3 scripts/make_challenge.py --check  # the comparator files are up to date
```

`scripts/Audit.lean` loads the built library and checks, for each declaration listed in
`frozen-manifest.json`, that it depends only on `propext`, `Classical.choice` and `Quot.sound`,
and that its statement mentions no project definition other than the public definitions. The
geometric helpers in `MongeAmpere/C1Alpha/SectionDefs.lean` (`Space`, `centroidContraction`,
`sectionCone`) are also part of the statement surface of the 1991 results.
`frozen-manifest.json` records a hash of each statement file, and `check_frozen_anchors.py`
verifies them and checks that each proof is a one-line call into the proof folders. The
workflow `.github/workflows/lean_action_ci.yml` runs all four on every push to
`main` that changes a Lean file, the Lake configuration, a manifest or a script. It can also be started by
hand from the Actions tab.

### Independent check with `lake comparator`

`MongeAmpereChallenge.lean` states the 45 public theorems with `sorry` in place of the proofs. It
imports only Mathlib and the definitions, so it can be read without reading any proof. It is
generated from the statement files by `scripts/make_challenge.py`; these are the only `sorry`s in
the repository, and the library does not import the file.

`lake comparator`, which is part of Lean, reads `comparator.json`, rebuilds the library in a
sandbox, and checks that it proves exactly these statements, uses only the three standard axioms
and is accepted by the Lean kernel. It does not check that the statements say what the papers say.
It needs Linux and `bubblewrap`, and a clean checkout:

```bash
lake exe cache get
lake comparator              # add --paranoid to run the other checkers bundled with Lean
```

The workflow `.github/workflows/comparator.yml` runs it when started by hand from the
Actions tab.

## Layout

| Path in `MongeAmpere/` | Content |
| --- | --- |
| `Entry/` | entry modules, one per group of results |
| `Statements/{StrictConvexity,InteriorC1Alpha,InteriorW2p,Classical,Cited}/` | public theorem statements and the definitions of one paper, one per file |
| `Defs/` | shared definitions used in statements |
| `Basic/`, `Analysis/`, `Convex/` | determinant and Hessian calculus, analysis lemmas, convex geometry |
| `Viscosity/`, `AlexandrovMeasure/` | the two notions of weak solution, comparison principles |
| `Section/`, `ModelSolution/` | geometry of sections, comparison with model solutions |
| `StrictConvexity/`, `C1Alpha/`, `W2p/`, `InteriorC2Alpha/`, `Pogorelov/` | interior regularity |
| `LinearizedHarnack/` | Harnack inequality for the linearized equation |
| `Elliptic/` | linear elliptic equations: Schauder estimates, Dirichlet problem; special cases of Evans–Krylov |
| `Dirichlet/` | smooth Dirichlet problem (the special case of Caffarelli–Nirenberg–Spruck), Alexandrov Dirichlet problem |
| `Boundary/` | regularity up to the boundary |
| `Compat/` | bridges between equivalent formulations |

`scripts/` holds the audit, the checks and the generator of the comparator files.

## License

Released under the Apache License, Version 2.0; see [LICENSE](LICENSE).
