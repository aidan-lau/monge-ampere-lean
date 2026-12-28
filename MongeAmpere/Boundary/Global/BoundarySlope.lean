/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Global.PointwiseEstimateStatements
public import MongeAmpere.Boundary.Geometry.BoundaryCharts
public import MongeAmpere.Boundary.Geometry.TangentialExpansion
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Setting up Savin's Theorem 7.1 at a boundary point

Ingredients for applying `PointwiseC2Alpha` at every `z ∈ ∂Ω` ([S] p. 27, hypotheses (7.1)–(7.4)):

* `exists_holder_limit`: a bounded `α`-Hölder `f` on `Ω` has a value `f₀` at every `z ∈ Ω̄`
  with `|f(x) - f₀| ≤ K |x - z|^α` (Savin's "`f ∈ C^α` at the origin");
* `exists_boundary_slope`: the boundary slope of [S] (7.3): from one supporting slope `p₀` at
  `z`, the largest `p₀ + s ν` that still supports `u` (`s ≤ L + ‖p₀‖`); no larger tilt
  `+ ε ⟪· - z, ν⟫` supports;
* `sub_eq_inner_smul_of_expansion`: the tangential part of `g - p` vanishes when `p` supports
  `u` at `z` and `g` is the slope of a `C^{2,α}` expansion of `u|_{∂Ω}` at `z` (the boundary
  values are tangent to the supporting plane);
* `hessianMatrix_shift`: the Hessian of `x ↦ u(z + x) - u(z) - ⟪p, x⟫`.
-/

public section

open Set Metric Filter
open scoped NNReal RealInnerProductSpace Topology

namespace MongeAmpere.GlobalRegularity

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- **Value of a Hölder function at a point of the closure.** -/
theorem exists_holder_limit {Ω : Set (E d)} {f : (E d) → ℝ} {K α lo hi : ℝ} (hα : 0 < α)
    (hf : ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ K * ‖x - y‖ ^ α)
    (hb : ∀ x ∈ Ω, lo ≤ f x ∧ f x ≤ hi) {z : E d} (hz : z ∈ closure Ω) :
    ∃ f₀ : ℝ, lo ≤ f₀ ∧ f₀ ≤ hi ∧ ∀ x ∈ Ω, |f x - f₀| ≤ K * ‖x - z‖ ^ α := by
  obtain ⟨xs, hxs, hlim⟩ := mem_closure_iff_seq_limit.1 hz
  obtain ⟨f₀, hf₀, φ, hφ, htend⟩ := (isCompact_Icc (a := lo) (b := hi)).tendsto_subseq
    (x := fun k => f (xs k)) fun k => ⟨(hb _ (hxs k)).1, (hb _ (hxs k)).2⟩
  refine ⟨f₀, hf₀.1, hf₀.2, fun x hx => ?_⟩
  have hl : Tendsto (fun k => xs (φ k)) atTop (𝓝 z) := hlim.comp hφ.tendsto_atTop
  have h1 : Tendsto (fun k => |f x - f (xs (φ k))|) atTop (𝓝 |f x - f₀|) :=
    (tendsto_const_nhds.sub htend).abs
  have h2 : Tendsto (fun k => K * ‖x - xs (φ k)‖ ^ α) atTop (𝓝 (K * ‖x - z‖ ^ α)) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.sub hl).norm.rpow_const (Or.inr hα.le))
  exact le_of_tendsto_of_tendsto' h1 h2 fun k => hf x hx _ (hxs _)

/-- **The boundary slope** ([S] (7.3)): the most tilted supporting slope in the direction
`ν`. -/
theorem exists_boundary_slope {Ω : Set (E d)} {u : (E d) → ℝ} {z ν p₀ : E d} {L τ : ℝ}
    (hτ : 0 < τ) (hν : ‖ν‖ = 1) (hzν : z + τ • ν ∈ closure Ω) (hz : z ∈ closure Ω)
    (hL : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |u y - u x| ≤ L * ‖y - x‖)
    (hp₀ : ∀ y ∈ closure Ω, u z + ⟪p₀, y - z⟫ ≤ u y) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ L + ‖p₀‖ ∧ (∀ y ∈ closure Ω, u z + ⟪p₀ + s • ν, y - z⟫ ≤ u y) ∧
      ∀ ε : ℝ, 0 < ε → ∃ y ∈ closure Ω, u y < u z + ⟪p₀ + s • ν, y - z⟫ + ε * ⟪y - z, ν⟫ := by
  set S : Set ℝ := {s | 0 ≤ s ∧ ∀ y ∈ closure Ω, u z + ⟪p₀ + s • ν, y - z⟫ ≤ u y} with hS
  have hbd : ∀ s ∈ S, s ≤ L + ‖p₀‖ := by
    intro s hs
    have h1 := hs.2 _ hzν
    have h2 := hL z hz _ hzν
    have e1 : z + τ • ν - z = τ • ν := by abel
    rw [e1, inner_add_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hν] at h1
    rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos hτ, hν] at h2
    have h3 : ⟪p₀, ν⟫ ≥ -‖p₀‖ := by
      have := abs_real_inner_le_norm p₀ ν
      rw [hν, mul_one] at this
      linarith [neg_abs_le ⟪p₀, ν⟫]
    have h4 : τ * (s + ⟪p₀, ν⟫) ≤ τ * L := by nlinarith [(abs_le.1 h2).2, h1]
    have h5 := le_of_mul_le_mul_left h4 hτ
    linarith
  have hne : S.Nonempty := ⟨0, le_rfl, fun y hy => by simpa using hp₀ y hy⟩
  have hbdd : BddAbove S := ⟨_, hbd⟩
  have hcl : IsClosed S := by
    have : S = Ici 0 ∩ ⋂ y ∈ closure Ω, {s : ℝ | u z + ⟪p₀ + s • ν, y - z⟫ ≤ u y} := by
      ext s; simp [hS]
    rw [this]
    refine isClosed_Ici.inter (isClosed_biInter fun y _ => isClosed_le ?_ continuous_const)
    fun_prop
  set s := sSup S with hs
  have hsS : s ∈ S := hcl.csSup_mem hne hbdd
  refine ⟨s, hsS.1, hbd s hsS, hsS.2, fun ε hε => ?_⟩
  have hnot : s + ε ∉ S := fun h => by
    have := le_csSup hbdd h
    linarith
  simp only [hS, mem_ofPred_eq, not_and, not_forall, not_le] at hnot
  obtain ⟨y, hy, hlt⟩ := hnot (by linarith [hsS.1])
  refine ⟨y, hy, ?_⟩
  have : ⟪p₀ + (s + ε) • ν, y - z⟫ = ⟪p₀ + s • ν, y - z⟫ + ε * ⟪y - z, ν⟫ := by
    rw [add_smul, ← add_assoc, inner_add_left (p₀ + s • ν), real_inner_smul_left,
      real_inner_comm ν]
  linarith

/-- **The shifted function** `u_z(x) = u(z + x) - u(z) - ⟪p, x⟫` has the Hessian of `u` at
`z + x`, and is `C²` on the shifted set. -/
theorem hasFDerivAt_shift {u : (E d) → ℝ} {U : Set (E d)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (z p : E d) {y : E d} (hy : z + y ∈ U) :
    HasFDerivAt (fun y => u (z + y) - u z - ⟪p, y⟫)
      (fderiv ℝ u (z + y) - innerSL ℝ p) y := by
  have h1 : HasFDerivAt u (fderiv ℝ u (z + y)) (z + y) :=
    (((hu.differentiableOn (by norm_num)) _ hy).differentiableAt
      (hU.mem_nhds hy)).hasFDerivAt
  have h2 : HasFDerivAt (fun y => u (z + y)) (fderiv ℝ u (z + y)) y := by
    exact h1.comp y ((hasFDerivAt_id y).const_add z)
  have h3 : HasFDerivAt (fun y => ⟪p, y⟫) (innerSL ℝ p) y := by
    simpa using (innerSL ℝ p).hasFDerivAt
  exact (h2.sub_const _).sub h3

theorem fderiv_fderiv_shift {u : (E d) → ℝ} {U : Set (E d)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (z p : E d) {x : E d} (hx : z + x ∈ U) :
    fderiv ℝ (fderiv ℝ (fun y => u (z + y) - u z - ⟪p, y⟫)) x =
      fderiv ℝ (fderiv ℝ u) (z + x) := by
  have hO : IsOpen ((fun y => z + y) ⁻¹' U) :=
    (continuous_const.add continuous_id).isOpen_preimage _ hU
  have hev : fderiv ℝ (fun y => u (z + y) - u z - ⟪p, y⟫) =ᶠ[𝓝 x]
      fun y => fderiv ℝ u (z + y) - innerSL ℝ p := by
    filter_upwards [hO.mem_nhds hx] with y hy using (hasFDerivAt_shift hU hu z p hy).fderiv
  rw [hev.fderiv_eq, fderiv_sub_const, fderiv_comp_add_left]

theorem hessianMatrix_shift {u : (E d) → ℝ} {U : Set (E d)} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (z p : E d) {x : E d} (hx : z + x ∈ U) :
    hessianMatrix (fun y => u (z + y) - u z - ⟪p, y⟫) x = hessianMatrix u (z + x) := by
  ext i j
  simp only [hessianMatrix, fderiv_fderiv_shift hU hu z p hx]

theorem contDiffOn_shift {u : (E d) → ℝ} {U : Set (E d)} (hu : ContDiffOn ℝ 2 u U) (z p : E d) :
    ContDiffOn ℝ 2 (fun y => u (z + y) - u z - ⟪p, y⟫) ((fun y => z + y) ⁻¹' U) := by
  have h1 : ContDiffOn ℝ 2 (fun y => u (z + y)) ((fun y => z + y) ⁻¹' U) :=
    hu.comp (contDiff_const.add contDiff_id).contDiffOn fun y hy => hy
  exact (h1.sub contDiffOn_const).sub (ContDiff.inner ℝ contDiff_const contDiff_id).contDiffOn

/-- **Tangential cancellation.** If `p` supports `u` at `z ∈ ∂Ω` and
`|u(x) - u(z) - ⟪g, x - z⟫ - B(x - z, x - z)/2| ≤ M_u |x - z|^{2+α}` on `∂Ω`, then `g - p` is
normal: `g - p = ⟪g - p, ν⟫ ν`. -/
theorem sub_eq_inner_smul_of_expansion {α : ℝ≥0} {Ω : Set (E d)} {μ M : ℝ} {ν : (E d) → E d}
    {Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ} (h :
    BoundaryGeometry.UniformBoundaryGeometry α Ω μ M ν Q)
    {z : E d} (hz : z ∈ frontier Ω) {u : (E d) → ℝ} {p g : E d}
    {B : (E d) →L[ℝ] (E d) →L[ℝ] ℝ} {Mu : ℝ}
    (hsupp : ∀ y ∈ closure Ω, u z + ⟪p, y - z⟫ ≤ u y)
    (hexp : ∀ x ∈ frontier Ω,
      |u x - u z - ⟪g, x - z⟫ - B (x - z) (x - z) / 2| ≤ Mu * ‖x - z‖ ^ (2 + (α : ℝ))) :
    g - p = ⟪g - p, ν z⟫ • ν z := by
  have hμ := h.μ_pos
  have hν := h.norm_normal z hz
  set w := g - p with hw
  set c := ⟪w, ν z⟫ with hc
  set w' := w - c • ν z with hw'
  have hw'ν : ⟪w', ν z⟫ = 0 := by
    rw [hw', inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]; ring
  by_contra hne
  have hw'0 : w' ≠ 0 := fun h0 => hne (by rw [← sub_eq_zero]; exact h0)
  set a := ‖w'‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 hw'0
  set K₁ := |c| / μ + 2 * ‖B‖ + 4 * |Mu| with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set D := 2 * a / μ + 4 * a + K₁ + 1 with hD
  have hD0 : 0 < D := by positivity
  set s := 1 / D with hs
  have hs0 : 0 < s := by positivity
  have hsD : s * D = 1 := by rw [hs]; field_simp
  have hsa1 : s * a * (2 / μ) ≤ 1 := by
    have : s * (2 * a / μ) ≤ s * D := by
      apply mul_le_mul_of_nonneg_left _ hs0.le; rw [hD]; linarith [hK₁0, ha0.le]
    rw [hsD] at this; calc s * a * (2 / μ) = s * (2 * a / μ) := by ring
      _ ≤ 1 := this
  have hsa2 : s * a * 4 ≤ 1 := by
    have : s * (4 * a) ≤ s * D := by
      apply mul_le_mul_of_nonneg_left _ hs0.le; rw [hD]; have : 0 ≤ 2 * a / μ := by positivity
      linarith
    rw [hsD] at this; linarith
  have hsK : s * K₁ < 1 := by
    have : s * (K₁ + 1) ≤ s * D := by
      apply mul_le_mul_of_nonneg_left _ hs0.le; rw [hD]; have : 0 ≤ 2 * a / μ := by positivity
      linarith
    rw [hsD] at this; linarith
  have hsaμ : s * a ≤ μ / 2 := by
    have h' : s * a * 2 ≤ μ := by
      have := hsa1; rw [show s * a * (2 / μ) = s * a * 2 / μ by ring, div_le_one hμ] at this
      exact this
    linarith
  set x' : E d := -s • w' with hx'
  have hnx' : ‖x'‖ = s * a := by rw [hx', norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs0]
  have horth : ⟪x', ν z⟫ = 0 := by rw [hx', real_inner_smul_left, hw'ν, mul_zero]
  obtain ⟨t₀, ht₀l, ht₀u, hfr, -, -⟩ :=
    h.exists_frontier_on_normal_line hz horth (by rw [hnx']; linarith)
  set x := z + x' + t₀ • ν z with hxdef
  have hv : x - z = x' + t₀ • ν z := by rw [hxdef]; abel
  have ht₀0 : 0 ≤ t₀ := le_trans (by positivity) ht₀l
  have ht₀sa : t₀ ≤ (s * a) ^ 2 / μ := by rw [hnx'] at ht₀u; exact ht₀u
  have hnv : ‖x - z‖ ≤ 2 * (s * a) := by
    rw [hv]
    have h1 := norm_add_le x' (t₀ • ν z)
    have ht : ‖t₀ • ν z‖ = t₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀0, hν, mul_one]
    rw [ht, hnx'] at h1
    have h2 : (s * a) ^ 2 / μ ≤ s * a := by
      rw [div_le_iff₀ hμ]; nlinarith [mul_pos hs0 ha0]
    linarith
  have hnv1 : ‖x - z‖ ≤ 1 := by linarith
  have hsupx := hsupp x (frontier_subset_closure hfr)
  have hexpx := (abs_le.1 (hexp x hfr)).2
  have hwv : ⟪g, x - z⟫ - ⟪p, x - z⟫ = -s * a ^ 2 + c * t₀ := by
    rw [← inner_sub_left, ← hw, hv, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    have : ⟪w, w'⟫ = a ^ 2 := by
      have e : w = w' + c • ν z := by rw [hw']; abel
      rw [e, inner_add_left, real_inner_smul_left, real_inner_comm w' (ν z), hw'ν,
        real_inner_self_eq_norm_sq]; ring
    rw [this]; ring
  have hB : B (x - z) (x - z) / 2 ≤ ‖B‖ * ‖x - z‖ ^ 2 / 2 := by
    have := (B (x - z)).le_opNorm (x - z)
    have h2 := (B.le_opNorm (x - z))
    have h3 : B (x - z) (x - z) ≤ ‖B‖ * ‖x - z‖ * ‖x - z‖ :=
      (le_abs_self _).trans (this.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
    nlinarith
  have hR : Mu * ‖x - z‖ ^ (2 + (α : ℝ)) ≤ |Mu| * ‖x - z‖ ^ 2 := by
    have := BoundaryGeometry.rpow_two_add_le_sq (norm_nonneg (x - z)) hnv1 α.coe_nonneg
    calc Mu * ‖x - z‖ ^ (2 + (α : ℝ)) ≤ |Mu| * ‖x - z‖ ^ (2 + (α : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Mu| * ‖x - z‖ ^ 2 := mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have hct : c * t₀ ≤ |c| / μ * (s * a) ^ 2 := by
    calc c * t₀ ≤ |c| * t₀ := mul_le_mul_of_nonneg_right (le_abs_self _) ht₀0
      _ ≤ |c| * ((s * a) ^ 2 / μ) := mul_le_mul_of_nonneg_left ht₀sa (abs_nonneg _)
      _ = |c| / μ * (s * a) ^ 2 := by ring
  have hsq : ‖x - z‖ ^ 2 ≤ 4 * (s * a) ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hnv 2
    rw [mul_pow] at this; linarith
  have key : s * a ^ 2 ≤ K₁ * (s * a) ^ 2 := by
    have hBn : 0 ≤ ‖B‖ := norm_nonneg B
    have e1 : ‖B‖ * ‖x - z‖ ^ 2 / 2 ≤ 2 * ‖B‖ * (s * a) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq hBn; linarith
    have e2 : |Mu| * ‖x - z‖ ^ 2 ≤ 4 * |Mu| * (s * a) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq (abs_nonneg Mu); linarith
    have eK : K₁ * (s * a) ^ 2 =
        |c| / μ * (s * a) ^ 2 + 2 * ‖B‖ * (s * a) ^ 2 + 4 * |Mu| * (s * a) ^ 2 := by
      rw [hK₁]; ring
    rw [eK]
    linarith
  have : 1 ≤ s * K₁ := by
    have hpos : 0 < s * a ^ 2 := by positivity
    have e : K₁ * (s * a) ^ 2 = (s * K₁) * (s * a ^ 2) := by ring
    rw [e] at key
    exact le_of_mul_le_mul_right (by linarith : 1 * (s * a ^ 2) ≤ (s * K₁) * (s * a ^ 2)) hpos
  linarith

end MongeAmpere.GlobalRegularity

end
