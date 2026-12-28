/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Pogorelov.Sections.DetOneAPrioriBounds
public import MongeAmpere.Compat.Hessian
public import MongeAmpere.Statements.Classical.ExistsAbsMulNormHessianLe

/-!
# Interior Pogorelov estimate (Gutiérrez, Lemma 4.1.1) from the `MongeAmpere` library

Adapter for `exists_neg_mul_hessian_le_of_det_eq_one`. The library's Pogorelov estimate
`MongeAmpere.exists_abs_mul_norm_hessian_le` (F8a) needs a smooth uniformly convex domain, `C⁴`
regularity up to the boundary and a bound on `|v| + |∇v|`. We apply it to `v = u + ε` on the
sublevel set `U_ε = {u + ε < 0}`, whose closure lies in `S` (`u = 0` on `∂S`); `u + ε` is a defining
function of `U_ε` on `O = S` (its gradient does not vanish on `{u = -ε}`, which lies above the
minimum, and `D²u` is positive definite). The bound `|u| ≤ 2M²` comes from `abs_le_two_mul_sq`.
Letting `ε → 0` gives `(-u) ‖D²u‖ ≤ C(d, M)`.

* `isSmoothUniformlyConvexDomain_sublevel`: the sublevel sets are admissible domains;
* `pogorelov_interior`: the statement of `exists_neg_mul_hessian_le_of_det_eq_one` (`d = 0` is
  trivial).
-/

public section

open Set Metric Filter
open scoped NNReal ContDiff Topology InnerProductSpace Gradient

namespace MongeAmpere.InteriorPogorelov

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- Adding a constant does not change the gradient. -/
theorem gradient_add_const (u : (E d) → ℝ) (c : ℝ) : ∇ (fun y => u y + c) = ∇ u := by
  funext x
  simp only [gradient, fderiv_add_const]

/-- The sublevel set `{u + ε < 0}` of `S`: its closure lies in `S`, `u + ε = 0` on its frontier,
and it is a smooth uniformly convex domain with defining function `u + ε` on `S`. -/
theorem isSmoothUniformlyConvexDomain_sublevel [NeZero d] {S : Set (E d)} {u : (E d) → ℝ}
    {ε : ℝ} (hS : IsOpen S) (hSb : Bornology.IsBounded S) (hu : ConvexOn ℝ S u)
    (hsm : ContDiffOn ℝ ∞ u (closure S)) (hbd : ∀ x ∈ frontier S, u x = 0)
    (hdet : ∀ x ∈ S, (hessianMatrix u x).det = 1) (hε : 0 < ε) {x₀ : E d} (hx₀ : x₀ ∈ S)
    (hux₀ : u x₀ + ε < 0) :
    closure {y ∈ S | u y + ε < 0} ⊆ S ∧
      (∀ y ∈ frontier {y ∈ S | u y + ε < 0}, u y + ε = 0) ∧
      MongeAmpere.IsSmoothUniformlyConvexDomain {y ∈ S | u y + ε < 0} := by
  set U := {y ∈ S | u y + ε < 0} with hUdef
  have hu2 : ContDiffOn ℝ 2 u S := (hsm.mono subset_closure).of_le
    (WithTop.coe_le_coe.2 le_top)
  have hcont : ContinuousOn u (closure S) := hsm.continuousOn
  have hcontε : ContinuousOn (fun y => u y + ε) (closure S) := hcont.add continuousOn_const
  have hUo : IsOpen U :=
    (hcontε.mono subset_closure).isOpen_inter_preimage hS isOpen_Iio
  have hUcl : closure U ⊆ {y ∈ closure S | u y + ε ≤ 0} :=
    closure_minimal (fun y hy => ⟨subset_closure hy.1, hy.2.le⟩)
      (hcontε.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic)
  have hUS : closure U ⊆ S := by
    intro y hy
    obtain ⟨hyc, hyle⟩ := hUcl hy
    by_contra hyS
    have := hbd y (by rw [hS.frontier_eq]; exact ⟨hyc, hyS⟩)
    linarith
  have hfr : ∀ y ∈ frontier U, u y + ε = 0 := by
    intro y hy
    rw [hUo.frontier_eq] at hy
    obtain ⟨hyc, hyU⟩ := hy
    have hyS := hUS hyc
    have hle := (hUcl hyc).2
    by_contra hne
    exact hyU ⟨hyS, lt_of_le_of_ne hle hne⟩
  have hpd := posDef_hessianMatrix hS hu hu2 hdet
  refine ⟨hUS, hfr, hUo, ⟨x₀, hx₀, hux₀⟩, hSb.subset fun y hy => hy.1,
    (hu.add_const ε).convex_lt 0, S, fun y => u y + ε, hS, hUS,
    (hsm.mono subset_closure).add contDiffOn_const, rfl, fun y hy => ?_⟩
  have hyS : y ∈ S := hUS (frontier_subset_closure hy)
  have hyε := hfr y hy
  have hca : ContDiffAt ℝ 2 u y := hu2.contDiffAt (hS.mem_nhds hyS)
  rw [gradient_add_const]
  refine ⟨fun h0 => ?_, fun v hv _ => ?_⟩
  · have := add_inner_gradient_le_of_convexOn hu hyS hx₀ (hca.differentiableAt (by norm_num))
    rw [h0, inner_zero_left, add_zero] at this
    linarith
  · rw [Compat.inner_fderiv_gradient_apply hca, fderiv_fderiv_apply_eq_dotProduct_hessianMatrix]
    refine (hpd y hyS).dotProduct_mulVec_pos ?_
    intro h0
    apply hv
    rw [← WithLp.ofLp_zero 2] at h0
    exact WithLp.ofLp_injective 2 h0

/-- Gutiérrez, Lemma 4.1.1 (interior Pogorelov estimate): the statement of
`exists_neg_mul_hessian_le_of_det_eq_one`. -/
theorem pogorelov_interior {d : ℕ} (M : ℝ) :
    ∃ C : ℝ, ∀ (S : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
      IsOpen S → Bornology.IsBounded S → Convex ℝ S →
      ConvexOn ℝ S u → ContDiffOn ℝ ∞ u (closure S) → (∀ x ∈ frontier S, u x = 0) →
      (∀ x ∈ S, (hessianMatrix u x).det = 1) → (∀ x ∈ S, ‖fderiv ℝ u x‖ ≤ M) →
      ∀ x ∈ S, ∀ v : EuclideanSpace ℝ (Fin d),
        -u x * fderiv ℝ (fderiv ℝ u) x v v ≤ C * ‖v‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, fun S u _ _ _ _ _ _ _ _ x _ v => ?_⟩
    obtain rfl : v = 0 := Subsingleton.elim _ _
    simp
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨C₁, hC₁⟩ := MongeAmpere.exists_abs_mul_norm_hessian_le (n := d)
    (le_max_left 1 (2 * M ^ 2 + M))
  refine ⟨max C₁ 0, fun S u hS hSb hSc hu hsm hbd hdet hM x hx v => ?_⟩
  have hu2 : ContDiffOn ℝ 2 u S := (hsm.mono subset_closure).of_le
    (WithTop.coe_le_coe.2 le_top)
  have hcont : ContinuousOn u (closure S) := hsm.continuousOn
  have hnonpos := nonpos_of_mem_closure hS hSb hSc hu hu2 hcont hbd hdet
  have habs := abs_le_two_mul_sq hS hSb hSc hu hu2 hcont hbd hdet hM
  have hux := hnonpos x (subset_closure hx)
  have hcax : ContDiffAt ℝ 2 u x := hu2.contDiffAt (hS.mem_nhds hx)
  set N := ‖fderiv ℝ (fderiv ℝ u) x‖ with hN
  have hmain : -u x * N ≤ max C₁ 0 := by
    rcases hux.lt_or_eq with hlt | heq
    · have hε : ∀ ε ∈ Ioo 0 (-u x), (-u x - ε) * N ≤ C₁ := by
        intro ε hε
        have hxε : u x + ε < 0 := by linarith [hε.2]
        obtain ⟨hcl, hfr, hdom⟩ :=
          isSmoothUniformlyConvexDomain_sublevel hS hSb hu hsm hbd hdet hε.1 hx hxε
        have hc4 : ContDiffOn ℝ 4 (fun y => u y + ε) (closure {y ∈ S | u y + ε < 0}) :=
          ((hsm.mono (hcl.trans subset_closure)).of_le
            (WithTop.coe_le_coe.2 le_top)).add
            contDiffOn_const
        have hconv : ConvexOn ℝ (closure {y ∈ S | u y + ε < 0}) (fun y => u y + ε) :=
          (hu.subset hcl hdom.2.2.2.1.closure).add_const ε
        have hdet' : ∀ y ∈ {y ∈ S | u y + ε < 0},
            (fderiv ℝ (gradient fun y => u y + ε) y).det = 1 := by
          intro y hy
          rw [gradient_add_const, Compat.det_fderiv_gradient_eq_det_hessianMatrix hS hu2 hy.1]
          exact hdet y hy.1
        have hbound : ∀ y ∈ {y ∈ S | u y + ε < 0},
            |u y + ε| + ‖gradient (fun y => u y + ε) y‖ ≤ max 1 (2 * M ^ 2 + M) := by
          intro y hy
          rw [gradient_add_const, Compat.norm_gradient, abs_of_neg hy.2]
          have h1 := habs y hy.1
          have h2 := hM y hy.1
          have h3 := neg_le_abs (u y)
          refine le_trans ?_ (le_max_right _ _)
          linarith [hε.1]
        have key := hC₁ _ _ hdom hc4 hconv hdet' hfr hbound x ⟨hx, hxε⟩
        rw [gradient_add_const, Compat.norm_fderiv_gradient hcax, abs_of_neg hxε] at key
        linarith
      have hlim : Tendsto (fun ε : ℝ => (-u x - ε) * N) (𝓝[>] 0) (𝓝 (-u x * N)) := by
        have hc : Continuous fun ε : ℝ => (-u x - ε) * N := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have := le_of_tendsto hlim (by
        filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < -u x)] with ε hε'
        exact hε ε hε')
      exact this.trans (le_max_left _ _)
    · rw [heq]
      simp
  have hv : fderiv ℝ (fderiv ℝ u) x v v ≤ N * ‖v‖ * ‖v‖ :=
    (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans
      (ContinuousLinearMap.le_opNorm₂ _ v v))
  calc -u x * fderiv ℝ (fderiv ℝ u) x v v ≤ -u x * (N * ‖v‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left hv (by linarith)
    _ = (-u x * N) * ‖v‖ ^ 2 := by ring
    _ ≤ max C₁ 0 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hmain (sq_nonneg _)

end MongeAmpere.InteriorPogorelov

end
