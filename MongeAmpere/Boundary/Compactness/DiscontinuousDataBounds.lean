/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Compactness.LimitBoundaryValues
public import MongeAmpere.Boundary.Viscosity.DiscontinuousComparison
public import MongeAmpere.Viscosity.Alexandrov.ViscosityOfAlexandrov
public import MongeAmpere.Statements.Classical.ExistsUniqueAlexandrovDirichlet

/-!
# Boundary barrier and uniform bounds for discontinuous boundary data

Source: O. Savin, JAMS 2013 (arXiv 1101.5436), §2, the bounds implicit in Theorem 2.7 ("`Ω_k`, `φ_k`
uniformly bounded").

* `affine_sub_le_of_bdry`: if `u` is convex, `det D²u ≤ Λ` in `Ω ⊆ B_R` and the boundary part
  of `Ū` lies above the affine function `l`, then `u ≥ l - C dist(·, ∂Ω)^{β_n}` in `Ω`. No
  continuity up to the boundary is assumed: `u` is compared (Prop. 2.2,
  `le_of_detHessianGE_of_detHessianLE`) with `c w + l`, where `w` is the Alexandrov solution of
  `det D²w = 1`, `w = 0` on `∂Ω` (the library's `existsUnique_alexandrov_dirichlet`), which is a
  viscosity solution by the library's Lemma 3(a) and satisfies Lemma 1B.
* `le_of_bdry_mem`: if `(z, M) ∈ Ū` for every `z ∈ ∂Ω`, then `u ≤ M` in `Ω` (convexity of `Ū`).
* `abs_le_of_hasBdryData`: `|u| ≤ M + C (2R)^{β_n}` for `u = φ` on `∂Ω` (Def. 2.5) with
  `|φ| ≤ M`.
-/

public section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace MongeAmpere.BoundaryViscosity

variable {n : ℕ}

/-- The constant of `affine_sub_le_of_bdry`: `max 1 Λ · C_β R^{2-β}` (`β = β_n`). -/
noncomputable def bdryConst (n : ℕ) (R Lam : ℝ) : ℝ :=
  max 1 Lam * (MongeAmpere.holderBarrierConst n (MongeAmpere.betaN n) * R ^
      (2 - MongeAmpere.betaN n) *
    (1 : ℝ) ^ (1 / (n : ℝ)))

theorem bdryConst_nonneg (n : ℕ) {R : ℝ} (hR : 0 ≤ R) (Lam : ℝ) : 0 ≤ bdryConst n R Lam := by
  have h1 := MongeAmpere.holderBarrierConst_pos n (MongeAmpere.betaN_pos n)
      (MongeAmpere.betaN_lt_one n)
  have h2 : 0 ≤ R ^ (2 - MongeAmpere.betaN n) := Real.rpow_nonneg hR _
  have h3 : 0 ≤ max 1 Lam := (zero_le_one).trans (le_max_left _ _)
  unfold bdryConst
  rw [Real.one_rpow]
  positivity

/-- `r ≤ liminf u` at `z` if every `(z, s) ∈ Ū` has `r ≤ s`. -/
theorem coe_le_bdryValue_of_forall {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (h : ∀ s : ℝ, (z, s) ∈ closure (upperGraph Ω u) → r ≤ s) : (r : EReal) ≤ bdryValue Ω u z := by
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  have := h s (mem_closure_upperGraph_iff.2 hs1.le)
  exact absurd (EReal.coe_lt_coe_iff.1 hs2) (not_lt.2 this)

/-- An affine function `x ↦ ⟪q, x⟫ + a` is convex on a convex set. -/
theorem convexOn_affine {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩc : Convex ℝ Ω)
    (q : EuclideanSpace ℝ (Fin n)) (a : ℝ) : ConvexOn ℝ Ω (fun x => ⟪q, x⟫ + a) := by
  refine ⟨hΩc, fun x _ y _ α β _ _ hαβ => le_of_eq ?_⟩
  have e : α * a + β * a = a := by rw [← add_mul, hαβ, one_mul]
  simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
  linear_combination -e

/-- The closed half-space above an affine function is closed and convex, so it contains the closed
convex hull of any subset. -/
theorem closedConvexHull_subset_affine {S : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {q : EuclideanSpace ℝ (Fin n)} {a : ℝ} (hS : ∀ p ∈ S, ⟪q, p.1⟫ + a ≤ p.2) :
    ∀ p ∈ closedConvexHull ℝ S, ⟪q, p.1⟫ + a ≤ p.2 := by
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | ⟪q, p.1⟫ + a ≤ p.2} := by
    intro p hp p' hp' α β hα hβ hαβ
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      inner_add_right, real_inner_smul_right, smul_eq_mul] at hp hp' ⊢
    have e : α * a + β * a = a := by rw [← add_mul, hαβ, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hp hα, mul_le_mul_of_nonneg_left hp' hβ]
  have hcl : IsClosed {p : EuclideanSpace ℝ (Fin n) × ℝ | ⟪q, p.1⟫ + a ≤ p.2} :=
    isClosed_le (by fun_prop) continuous_snd
  exact fun p hp => closedConvexHull_min
    (t := {p : EuclideanSpace ℝ (Fin n) × ℝ | ⟪q, p.1⟫ + a ≤ p.2})
    (fun p hp => hS p hp) hconv hcl hp

/-- For a bounded open convex nonempty set, `∂Ω̄ = ∂Ω`. -/
theorem frontier_closure_eq_of_isOpen_convex {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩne : Ω.Nonempty) :
    frontier (closure Ω) = frontier Ω := by
  have hint := interior_closure_eq_of_isOpen_convex hΩo hΩc hΩne
  have := MongeAmpere.frontier_interior_eq_of_convex isClosed_closure hΩc.closure
    (by rw [hint]; exact hΩne)
  rw [hint] at this
  exact this.symm

/-! ### The barrier -/

/-- **Boundary barrier for boundary values in the sense of Def. 2.1.** Let `Ω ⊆ B_R` be a nonempty
open convex set, `u` convex on `Ω` with `det D²u ≤ Λ` (viscosity), and suppose every point
`(z, s) ∈ Ū` with `z ∈ ∂Ω` has `⟪q, z⟫ + a ≤ s`. Then
`u x ≥ ⟪q, x⟫ + a - C dist(x, ∂Ω)^{β_n}` in `Ω`, `C = bdryConst n R Λ`. -/
theorem affine_sub_le_of_bdry [NeZero n] {R Lam : ℝ} (hR : 0 < R) (hLam : 0 < Lam)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩR : Ω ⊆ ball 0 R) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ConvexOn ℝ Ω u)
    (hLE : MongeAmpere.DetHessianLE Ω u Lam) {q : EuclideanSpace ℝ (Fin n)} {a : ℝ}
    (hbd : ∀ p ∈ closure (upperGraph Ω u), p.1 ∈ frontier Ω → ⟪q, p.1⟫ + a ≤ p.2) :
    ∀ x ∈ Ω, ⟪q, x⟫ + a - bdryConst n R Lam * infDist x (frontier Ω) ^ MongeAmpere.betaN n ≤
      u x := by
  have hΩb : Bornology.IsBounded Ω := isBounded_ball.subset hΩR
  obtain ⟨w, hwc, hwconv, hwA, hw0, -⟩ :=
    MongeAmpere.existsUnique_alexandrov_dirichlet hΩo hΩne hΩc hΩb
  have hMA : ∀ E, MeasurableSet E → E ⊆ Ω →
      volume E = volume (MongeAmpere.subgradientImage Ω w E) := fun E hE hEU => by
    rw [← hwA E hE, Measure.restrict_apply hE, inter_eq_left.2 hEU]
  have hGE1 : MongeAmpere.DetHessianGE Ω w 1 :=
    MongeAmpere.detHessianGE_of_mAMeasureGE hΩo hwconv one_pos
      (fun E hE hEU => by rw [ENNReal.ofReal_one, one_mul, hMA E hE hEU])
  have hLE1 : MongeAmpere.DetHessianLE Ω w 1 :=
    MongeAmpere.detHessianLE_of_mAMeasureLE hΩo hwconv one_pos
      (fun E hE hEU => by rw [ENNReal.ofReal_one, one_mul, hMA E hE hEU])
  have hlow := MongeAmpere.neg_barrierConst_mul_rpow_le hR one_pos hΩo hΩc hΩR hwc hLE1 hw0
  set c := max 1 Lam with hcdef
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc0 : 0 < c := by linarith
  have hcn : Lam ≤ 1 * c ^ n := by
    rw [one_mul]
    exact (le_max_right 1 Lam).trans (le_self_pow₀ hc1 (NeZero.ne n))
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun x => c * w x + (⟪q, x⟫ + a) with hvdef
  have hvGE : MongeAmpere.DetHessianGE Ω v Lam :=
    ((hGE1.const_mul hc0).add_affine q a).mono_const hcn
  have hvconv : ConvexOn ℝ Ω v := by
    refine ⟨hΩc, fun x hx y hy α β hα hβ hαβ => ?_⟩
    have h1 := hwconv.2 hx hy hα hβ hαβ
    have e : α * a + β * a = a := by rw [← add_mul, hαβ, one_mul]
    simp only [hvdef, inner_add_right, real_inner_smul_right, smul_eq_mul] at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h1 hc0.le]
  have hvcont : ContinuousOn v (closure Ω) :=
    (continuousOn_const.mul hwc).add (by fun_prop : Continuous fun x => ⟪q, x⟫ + a).continuousOn
  have hbdLE : BdryLE Ω v u := by
    refine bdryLE_of_continuousOn hvcont fun z hz => coe_le_bdryValue_of_forall fun s hs => ?_
    have := hbd (z, s) hs hz
    simp only [hvdef, hw0 z hz, mul_zero, zero_add]
    exact this
  have hcmp := le_of_detHessianGE_of_detHessianLE hΩo hΩc hΩb hvconv hu hLam le_rfl hvGE hLE hbdLE
  intro x hx
  have h1 := hcmp x hx
  have h2 := mul_le_mul_of_nonneg_left (hlow x hx) hc0.le
  simp only [hvdef] at h1
  unfold bdryConst
  rw [← hcdef]
  nlinarith

/-! ### Uniform bounds -/

/-- **Upper bound by the boundary values**: if `(z, M) ∈ Ū` for every `z ∈ ∂Ω` (`Ω` bounded,
open, convex, `n ≥ 1`) and `u` is convex on `Ω`, then `u ≤ M` in `Ω`. -/
theorem le_of_bdry_mem [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hΩb : Bornology.IsBounded Ω) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ConvexOn ℝ Ω u) {M : ℝ} (hbd : ∀ z ∈ frontier Ω, (z, M) ∈ closure (upperGraph Ω u)) :
    ∀ x ∈ Ω, u x ≤ M := by
  intro x hx
  have hne : Ω.Nonempty := ⟨x, hx⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin n))
  have hK := hΩb.isCompact_closure
  have hfr := frontier_closure_eq_of_isOpen_convex hΩo hΩc hne
  obtain ⟨t₁, ht₁, h₁⟩ := MongeAmpere.exists_nonneg_add_smul_mem_frontier hK (subset_closure hx) hv
  obtain ⟨t₂, ht₂, h₂⟩ :=
    MongeAmpere.exists_nonneg_add_smul_mem_frontier hK (subset_closure hx) (neg_ne_zero.2 hv)
  rw [hfr] at h₁ h₂
  have hxfr : x ∉ frontier Ω := fun h => by
    have := hΩo.inter_frontier_eq.subset ⟨hx, h⟩
    exact this
  have hpos : 0 < t₁ + t₂ := by
    by_contra hle
    push Not at hle
    have ht : t₁ = 0 := by linarith
    rw [ht, zero_smul, add_zero] at h₁
    exact hxfr h₁
  have hconv : Convex ℝ (closure (upperGraph Ω u)) := (convex_upperGraph hu).closure
  have hα : 0 ≤ t₂ / (t₁ + t₂) := div_nonneg ht₂ hpos.le
  have hβ : 0 ≤ t₁ / (t₁ + t₂) := div_nonneg ht₁ hpos.le
  have hαβ : t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂) = 1 := by field_simp; ring
  have hmem := hconv (hbd _ h₁) (hbd _ h₂) hα hβ hαβ
  have heq : (t₂ / (t₁ + t₂)) • ((x + t₁ • v, M) : EuclideanSpace ℝ (Fin n) × ℝ) +
      (t₁ / (t₁ + t₂)) • (x + t₂ • -v, M) = (x, M) := by
    have e1 : t₂ / (t₁ + t₂) * t₁ - t₁ / (t₁ + t₂) * t₂ = 0 := by ring
    have e2 : (t₂ / (t₁ + t₂)) • (x + t₁ • v) + (t₁ / (t₁ + t₂)) • (x + t₂ • -v) =
        (t₂ / (t₁ + t₂) + t₁ / (t₁ + t₂)) • x +
          (t₂ / (t₁ + t₂) * t₁ - t₁ / (t₁ + t₂) * t₂) • v := by module
    ext
    · simp only [Prod.fst_add, Prod.smul_fst]
      rw [e2, hαβ, e1, one_smul, zero_smul, add_zero]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [← add_mul, hαβ, one_mul]
  rw [heq] at hmem
  exact le_of_mem_closure_upperGraph hmem hx (hu.continuousOn hΩo x hx)

/-- Under Definition 2.5 (`u = φ` on `∂Ω`), `Φ ⊆ Ū`. -/
theorem dataGraph_subset_of_hasBdryData {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hφ : HasBdryData Ω u φ) : dataGraph Ω φ ⊆ closure (upperGraph Ω u) := by
  intro p hp
  have : p ∈ envelopeGraph Ω φ := ⟨subset_closedConvexHull hp, hp.1, mem_univ _⟩
  rw [← hφ] at this
  exact this.1

/-- Under Definition 2.5, the boundary part of `Ū` lies in `closedConvexHull Φ`. -/
theorem mem_closedConvexHull_of_hasBdryData {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hφ : HasBdryData Ω u φ) {p : EuclideanSpace ℝ (Fin n) × ℝ}
    (hp : p ∈ closure (upperGraph Ω u)) (hz : p.1 ∈ frontier Ω) :
    p ∈ closedConvexHull ℝ (dataGraph Ω φ) := by
  have : p ∈ bdryGraph Ω u := ⟨hp, hz, mem_univ _⟩
  rw [hφ] at this
  exact this.1

/-- **Uniform bound** (Thm. 2.7, "`Ω_k`, `φ_k` uniformly bounded"): if `Ω ⊆ B_R` is nonempty open
convex, `u` convex with `det D²u ≤ Λ`, `u = φ` on `∂Ω` (Def. 2.5) and `-M ≤ φ ≤ M` on `∂Ω`, then
`|u| ≤ M + C (2R)^{β_n}` in `Ω`. -/
theorem abs_le_of_hasBdryData [NeZero n] {R Lam M : ℝ} (hR : 0 < R) (hLam : 0 < Lam)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hΩne : Ω.Nonempty)
    (hΩR : Ω ⊆ ball 0 R) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ConvexOn ℝ Ω u)
    (hLE : MongeAmpere.DetHessianLE Ω u Lam) {φ : EuclideanSpace ℝ (Fin n) → EReal}
    (hφ : HasBdryData Ω u φ) (hφM : ∀ z ∈ frontier Ω, ((-M : ℝ) : EReal) ≤ φ z ∧ φ z ≤ M) :
    ∀ x ∈ Ω, |u x| ≤ M + bdryConst n R Lam * (2 * R) ^ MongeAmpere.betaN n := by
  have hΩb : Bornology.IsBounded Ω := isBounded_ball.subset hΩR
  have hup := le_of_bdry_mem hΩo hΩc hΩb hu (M := M) fun z hz =>
    dataGraph_subset_of_hasBdryData hφ ⟨hz, (hφM z hz).2⟩
  have hlow := affine_sub_le_of_bdry hR hLam hΩo hΩc hΩne hΩR hu hLE (q := 0) (a := -M)
    fun p hp hz => by
      refine closedConvexHull_subset_affine (fun p' hp' => ?_) p
        (mem_closedConvexHull_of_hasBdryData hφ hp hz)
      rw [inner_zero_left, zero_add]
      exact EReal.coe_le_coe_iff.1 ((hφM p'.1 hp'.1).1.trans hp'.2)
  intro x hx
  have hC := bdryConst_nonneg n hR.le Lam
  obtain ⟨p, hp⟩ := MongeAmpere.frontier_nonempty_of_ne_univ
    (MongeAmpere.ne_univ_of_isBounded hΩb) hx
  have hd : infDist x (frontier Ω) ≤ 2 * R := by
    refine (infDist_le_dist_of_mem hp).trans ?_
    have hx' : ‖x‖ < R := by simpa using hΩR hx
    have hp' : ‖p‖ ≤ R := by
      have : p ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
        closure_minimal (hΩR.trans ball_subset_closedBall) isClosed_closedBall
          (frontier_subset_closure hp)
      simpa using this
    rw [dist_eq_norm]
    linarith [norm_sub_le x p]
  have hdp : infDist x (frontier Ω) ^ MongeAmpere.betaN n ≤ (2 * R) ^ MongeAmpere.betaN n :=
    Real.rpow_le_rpow infDist_nonneg hd (MongeAmpere.betaN_pos n).le
  have h1 := hlow x hx
  have h2 := hup x hx
  rw [inner_zero_left, zero_add] at h1
  have h3 := mul_le_mul_of_nonneg_left hdp hC
  have h4 : 0 ≤ bdryConst n R Lam * (2 * R) ^ MongeAmpere.betaN n :=
    mul_nonneg hC (Real.rpow_nonneg (by linarith) _)
  rw [abs_le]
  constructor <;> linarith

end MongeAmpere.BoundaryViscosity

end
