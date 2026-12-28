/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.LinearizedHarnack.SupremumBound
public import MongeAmpere.LinearizedHarnack.HarnackChaining

/-!
# The Caffarelli–Gutiérrez Harnack inequality

`exists_harnack_of_closure_section_subset`: the public statement
`exists_harnack_linearized_mongeAmpere` verbatim, conditional on
`exists_abs_pow_le_volume_subdifferentialImage` (`h28`), `exists_volume_section_bounds` (`h46`),
`existsUnique_dirichlet_isMongeAmpereMeasure` (`h213`),
`contactSet_eq_singleton_or_exposedPoints_eq_empty` (`h410`),
`exists_interior_c2Alpha_bound_of_isMongeAmpereMeasure` (`hcaf`),
`exists_section_half_subset_homothety_image` (`h338`), verbatim. Route of [Le] (N. Q. Le,
arXiv:1603.04763) §6, proof of Thm 1.1 (case `h ≤ h₀ = ∞`, `b = c = f = 0`):

* every centre `x ∈ S(x₀, h)` has `S(x, σh) ⋐ S(x₀, 2h)`
  (`exists_section_compact_of_mem`);
* a finite set `F ⊆ S(x₀, h)` with the sections `S(x, ρh)`, `x ∈ F`, pairwise disjoint and of
  maximal cardinality exists, since that cardinality is at most a universal `N`
  (`ncard_mul_le_of_pairwiseDisjoint` and `h46`); by maximality and [Le] Lemma 2.14(i)
  (`Engulfs.subset_of_inter`) the sections `S(x, R)`, `R = 2θ²ρh`, `x ∈ F`, cover `S(x₀, h)`;
* the Harnack inequality on sections (`exists_section_harnack`, on `S(x, 2R)`, with
  `S(x, K̄ 2R) ⋐ S(x₀, 2h)`) holds on each `S(x, R)`;
* chaining over the preconnected (convex) `S(x₀, h)` (`le_pow_mul_of_chain`) gives
  `v y ≤ A^{N+1} v z`, `A = max 1 C_H`.

Deviation from [Le]: a maximal separated family of the open `S(x₀, h)` replaces the finite
Vitali cover of `closure S(x₀, h)` (whose centres on `∂S(x₀, h)` would need `S(x₀, 4h) ⋐ Ω` for
the inclusion), and chaining is by connectedness instead of by a path.
-/

public section

open Matrix Set Metric Filter MeasureTheory
open scoped Topology NNReal ENNReal ContDiff

namespace MongeAmpere.LinearizedHarnack

open MongeAmpere.Compat MongeAmpere.SectionGeometry

set_option linter.unusedVariables false in
/-- **The Caffarelli–Gutiérrez Harnack inequality** (`exists_harnack_linearized_mongeAmpere`),
conditional
on `h28`, `h46`, `h213`, `h410`, `hcaf`, `h338`, verbatim; see the module docstring. -/
theorem exists_harnack_of_closure_section_subset
    (h28 : ∀ {d : ℕ}, 1 ≤ d →
      ∃ C : ℝ, ∀ (Ω : Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen Ω → Bornology.IsBounded Ω → Convex ℝ Ω →
        ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → (∀ x ∈ frontier Ω, u x = 0) →
        ∀ x ∈ Ω, ENNReal.ofReal (|u x| ^ d) ≤
          ENNReal.ofReal (C * Metric.diam Ω ^ (d - 1) * Metric.infDist x (frontier Ω)) *
            volume (subdifferentialImage Ω u Ω))
    (h46 : ∀ {d : ℕ} {lam Λ : ℝ}, 0 < lam → lam ≤ Λ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ)
          (x : EuclideanSpace ℝ (Fin d)) (t : ℝ),
          IsOpen G → Convex ℝ G → ConvexOn ℝ G V → ContDiffOn ℝ 2 V G →
          (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
          x ∈ G → 0 < t → Bornology.IsBounded (mongeAmpereSection G V x t) →
          closure (mongeAmpereSection G V x t) ⊆ G →
          c * t ^ ((d : ℝ) / 2) ≤ (volume (mongeAmpereSection G V x t)).toReal ∧
            (volume (mongeAmpereSection G V x t)).toReal ≤ C * t ^ ((d : ℝ) / 2))
    (h213 : ∀ {d : ℕ} (hd : 1 ≤ d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
      (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_convex : Convex ℝ Ω)
      (μ : Measure (EuclideanSpace ℝ (Fin d))) (hμ : μ Ω < ⊤)
      (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ),
      (∃ u : EuclideanSpace ℝ (Fin d) → ℝ, ConvexOn ℝ Ω u ∧ ContinuousOn u (closure Ω) ∧
        IsMongeAmpereMeasure Ω u μ ∧ ∀ x ∈ frontier Ω, u x = ℓ x) ∧
      ∀ u v : EuclideanSpace ℝ (Fin d) → ℝ,
        ConvexOn ℝ Ω u → ContinuousOn u (closure Ω) → IsMongeAmpereMeasure Ω u μ →
        (∀ x ∈ frontier Ω, u x = ℓ x) →
        ConvexOn ℝ Ω v → ContinuousOn v (closure Ω) → IsMongeAmpereMeasure Ω v μ →
        (∀ x ∈ frontier Ω, v x = ℓ x) →
        EqOn u v (closure Ω))
    (h410 : ∀ {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
      (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_convex : Convex ℝ Ω)
      {u : EuclideanSpace ℝ (Fin d) → ℝ} {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ)
      (hu : ConvexOn ℝ Ω u)
      (hMA : ∀ A ⊆ Ω, MeasurableSet A →
        ENNReal.ofReal lam * volume A ≤ volume (subdifferentialImage Ω u A) ∧
          volume (subdifferentialImage Ω u A) ≤ ENNReal.ofReal Λ * volume A)
      {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ Ω) (ℓ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ)
      (hℓ_le : ∀ y ∈ Ω, ℓ y ≤ u y) (hℓ_eq : ℓ x₀ = u x₀),
      (∃ z, {y | y ∈ Ω ∧ u y = ℓ y} = {z}) ∨
        Set.exposedPoints ℝ {y | y ∈ Ω ∧ u y = ℓ y} = ∅)
    (hcaf : ∀ {d : ℕ} {lam Λ D ϱ : ℝ} {γ K : ℝ≥0}
      (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hγ : γ ∈ Ioo (0 : ℝ≥0) 1) (hϱ : 0 < ϱ),
      ∃ C : ℝ≥0, ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V F : EuclideanSpace ℝ (Fin d) → ℝ),
        IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
        StrictConvexOn ℝ G V → ContinuousOn V (closure G) → (∀ x ∈ frontier G, V x = 0) →
        (∀ x ∈ G, lam ≤ F x ∧ F x ≤ Λ) → HolderNormLE 0 γ G F K →
        IsMongeAmpereMeasure G V (volume.withDensity fun x => ENNReal.ofReal (F x)) →
        ContDiffOn ℝ 2 V G ∧
          (∀ x ∈ G, ϱ < Metric.infDist x (frontier G) → ‖iteratedFDeriv ℝ 2 V x‖ ≤ C) ∧
          HolderOnWith C γ (iteratedFDeriv ℝ 2 V)
            {x | x ∈ G ∧ ϱ < Metric.infDist x (frontier G)})
    (h338 : ∀ {d : ℕ} {lam Λ D : ℝ}, 0 < lam → lam ≤ Λ →
      ∃ δ t_g : ℝ, δ ∈ Ioo 0 1 ∧ t_g ∈ Ioc 0 1 ∧
        ∀ (G : Set (EuclideanSpace ℝ (Fin d))) (V : EuclideanSpace ℝ (Fin d) → ℝ),
          IsOpen G → Convex ℝ G → Metric.ball 0 1 ⊆ G → G ⊆ Metric.ball 0 D →
          ConvexOn ℝ G V → ContDiffOn ℝ 2 V G → ContinuousOn V (closure G) →
          (∀ y ∈ frontier G, V y = 0) →
          (∀ y ∈ G, lam ≤ (hessianMatrix V y).det ∧ (hessianMatrix V y).det ≤ Λ) →
          ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2), ∀ t : ℝ, 0 < t → t ≤ t_g →
            closure (mongeAmpereSection G V x t) ⊆ G ∧
              mongeAmpereSection G V x (t / 2) ⊆
                AffineMap.homothety x (1 - δ) '' mongeAmpereSection G V x t)
    {d : ℕ} (hd : 2 ≤ d) {lam₁ Λ₁ : ℝ} (hlam₁ : 0 < lam₁)
    (hlamΛ₁ : lam₁ ≤ Λ₁) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Ω₀ : Set (EuclideanSpace ℝ (Fin d))) (u v : EuclideanSpace ℝ (Fin d) → ℝ)
        (x₀ : EuclideanSpace ℝ (Fin d)) (h : ℝ),
        IsOpen Ω₀ → Bornology.IsBounded Ω₀ → Convex ℝ Ω₀ →
        ConvexOn ℝ Ω₀ u → ContDiffOn ℝ 2 u Ω₀ →
        (∀ y ∈ Ω₀, lam₁ ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ₁) →
        x₀ ∈ Ω₀ → 0 < h → closure (mongeAmpereSection Ω₀ u x₀ (2 * h)) ⊆ Ω₀ →
        ContDiffOn ℝ 2 v (mongeAmpereSection Ω₀ u x₀ (2 * h)) →
        (∀ y ∈ mongeAmpereSection Ω₀ u x₀ (2 * h), 0 ≤ v y) →
        (∀ y ∈ mongeAmpereSection Ω₀ u x₀ (2 * h),
          ∑ i, ∑ j, (hessianMatrix u y).adjugateᵀ i j * hessianMatrix v y i j = 0) →
        ∀ y ∈ mongeAmpereSection Ω₀ u x₀ h, ∀ z ∈ mongeAmpereSection Ω₀ u x₀ h,
          v y ≤ C * v z := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨θ, hθ, hEng⟩ := exists_engulfing h28 h46 hd1 hlam₁ hlamΛ₁
  obtain ⟨σ, hσ0, hσ1, hcomp⟩ :=
    exists_section_compact_of_mem h28 h46 h338 hd1 hlam₁ hlamΛ₁
  obtain ⟨Kb, CH, hKb, hCH, hHar⟩ :=
    exists_section_harnack h28 h46 h213 h410 hcaf h338 hd1 hlam₁ hlamΛ₁
  obtain ⟨ccnt, hccnt, hcnt⟩ := ncard_mul_le_of_pairwiseDisjoint h46 hlam₁ hlamΛ₁
  obtain ⟨c, C, hc, hC, hvol⟩ := h46 (d := d) hlam₁ hlamΛ₁
  have hθ0 : 0 < θ := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = max 2 (4 * θ / σ) := ⟨_, rfl⟩
  have hQ2 : 2 ≤ Q := hQ ▸ le_max_left _ _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = σ / (4 * Kb * θ ^ 2 * Q) := ⟨_, rfl⟩
  have hK4 : 1 ≤ 4 * Kb * θ ^ 2 := by nlinarith
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρeq : ρ * (4 * Kb * θ ^ 2 * Q) = σ := by rw [hρ]; field_simp
  set N₀ : ℝ := C * 2 ^ ((d : ℝ) / 2) / (ccnt * ρ ^ ((d : ℝ) / 2)) with hN₀
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max 1 CH := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ le_max_left _ _
  refine ⟨max 1 (A ^ (⌊N₀⌋₊ + 1)), le_max_left _ _, ?_⟩
  intro Ω₀ u v x₀ h hΩo hΩb hΩc hu hu2 hdet hx₀ hh hcl hv2 hv0 hL y hy z hz
  have huc : ContinuousOn u Ω₀ := hu2.continuousOn
  have hb2 : Bornology.IsBounded (mongeAmpereSection Ω₀ u x₀ (2 * h)) :=
    hΩb.subset (mongeAmpereSection_subset _ _ _ _)
  -- centres in `S(x₀, h)`: `S(x, σh) ⋐ S(x₀, 2h)`
  have hmax2 : max 2 (σ / σ) * h = 2 * h := by rw [div_self hσ0.ne']; norm_num
  have hcx : ∀ x ∈ mongeAmpereSection Ω₀ u x₀ h, ∀ s, s ≤ σ * h →
      Bornology.IsBounded (mongeAmpereSection Ω₀ u x s) ∧
        closure (mongeAmpereSection Ω₀ u x s) ⊆ mongeAmpereSection Ω₀ u x₀ (2 * h) := by
    intro x hx s hs
    have := hcomp σ hσ0 Ω₀ u x₀ h hΩo hΩc hu hu2 hdet hx₀ hh (by rwa [hmax2])
      (by rwa [hmax2]) x hx
    rw [hmax2] at this
    have hsub := mongeAmpereSection_mono (G := Ω₀) (V := u) (x := x) hs
    exact ⟨this.1.subset hsub, (closure_mono hsub).trans this.2⟩
  have hS2Ω : mongeAmpereSection Ω₀ u x₀ (2 * h) ⊆ Ω₀ := mongeAmpereSection_subset _ _ _ _
  -- the scales
  obtain ⟨t', ht'⟩ : ∃ t' : ℝ, t' = ρ * h := ⟨_, rfl⟩
  have ht'0 : 0 < t' := by rw [ht']; positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 2 * θ ^ 2 * t' := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; positivity
  have hσh : 0 ≤ σ * h := by positivity
  have hKR : Kb * (2 * R) ≤ σ * h := by
    rw [show Kb * (2 * R) = σ * h / Q by rw [hR, ht', ← hρeq]; field_simp; ring]
    exact div_le_self hσh (by linarith)
  have hQt : Q * t' ≤ σ * h := by
    rw [show Q * t' = σ * h / (4 * Kb * θ ^ 2) by rw [ht', ← hρeq]; field_simp]
    exact div_le_self hσh hK4
  have h2t : 2 * t' ≤ σ * h := le_trans (by nlinarith) hQt
  have ht'σ : t' ≤ σ * h := by linarith
  have hΩcx : ∀ x ∈ mongeAmpereSection Ω₀ u x₀ h, ∀ s, s ≤ σ * h →
      Bornology.IsBounded (mongeAmpereSection Ω₀ u x s) ∧
        closure (mongeAmpereSection Ω₀ u x s) ⊆ Ω₀ := fun x hx s hs =>
    ⟨(hcx x hx s hs).1, (hcx x hx s hs).2.trans hS2Ω⟩
  -- separated families
  set good : Set (EuclideanSpace ℝ (Fin d)) → Prop := fun s =>
    s.Finite ∧ s ⊆ mongeAmpereSection Ω₀ u x₀ h ∧
      s.PairwiseDisjoint (fun x => mongeAmpereSection Ω₀ u x t') with hgood
  have hcard : ∀ s, good s → s.ncard ≤ ⌊N₀⌋₊ := by
    intro s ⟨hsf, hsS, hsd⟩
    have hcn := hcnt Ω₀ u hΩo hΩc hu hu2 hdet s t' (mongeAmpereSection Ω₀ u x₀ (2 * h)) hsf
      (fun x hx => (hsS hx).1) ht'0 hsd (fun x hx => (hΩcx x (hsS hx) t' ht'σ).1)
      (fun x hx => (hΩcx x (hsS hx) t' ht'σ).2)
      (fun x hx => subset_closure.trans (hcx x (hsS hx) t' ht'σ).2)
    have hup := (hvol Ω₀ u x₀ (2 * h) hΩo hΩc hu hu2 hdet hx₀ (by positivity) hb2 hcl).2
    rw [← ENNReal.ofReal_toReal hb2.measure_lt_top.ne] at hcn
    have hreal := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 hcn
    rw [ht'] at hreal
    exact Nat.le_floor (le_div_of_mul_rpow_le hccnt hρ0 hh (hreal.trans hup))
  -- a separated family of maximal cardinality
  obtain ⟨F, ⟨hFf, hFS, hFd⟩, hFmax⟩ := exists_max_ncard good ⌊N₀⌋₊
    ⟨finite_empty, empty_subset _, pairwiseDisjoint_empty⟩ hcard
  have hE := hEng Ω₀ u hΩo hΩc hu hu2 hdet
  -- the sections `S(x, R)`, `x ∈ F`, cover `S(x₀, h)`
  have hcov : ∀ y ∈ mongeAmpereSection Ω₀ u x₀ h, ∃ x ∈ F, y ∈ mongeAmpereSection Ω₀ u x R := by
    intro y hy
    by_cases hyF : y ∈ F
    · exact ⟨y, hyF, mem_mongeAmpereSection_self hy.1 hR0⟩
    by_cases hmeet : ∃ x ∈ F,
        (mongeAmpereSection Ω₀ u x t' ∩ mongeAmpereSection Ω₀ u y t').Nonempty
    · obtain ⟨x, hxF, w, hw₁, hw₂⟩ := hmeet
      have hx := hFS hxF
      have hQx := hΩcx x hx (Q * t') hQt
      have hw := hcomp (4 * θ) (by positivity) Ω₀ u x t' hΩo hΩc hu hu2 hdet hx.1 ht'0
        (by rw [← hQ]; exact hQx.1) (by rw [← hQ]; exact hQx.2) w hw₁
      rw [← hQ] at hw
      have h4 : 2 * (2 * θ * t') = 4 * θ * t' := by ring
      have hsub := hE.subset_of_inter hθ0 hx.1 hy.1 ht'0 ht'0 (by linarith)
        (hΩcx x hx _ h2t).1 (hΩcx x hx _ h2t).2 (hΩcx y hy _ h2t).1 (hΩcx y hy _ h2t).2
        (by rw [h4]; exact hw.1) (by rw [h4]; exact hw.2.trans (subset_closure.trans hQx.2)) hw₁ hw₂
      exact ⟨x, hxF, by rw [hR]; exact hsub (mem_mongeAmpereSection_self hy.1 ht'0)⟩
    · push Not at hmeet
      exfalso
      have hgood' : good (insert y F) := by
        refine ⟨hFf.insert y, insert_subset hy hFS, hFd.insert fun x hxF _ => ?_⟩
        rw [disjoint_iff_inter_eq_empty, inter_comm]
        exact hmeet x hxF
      have := hFmax _ hgood'
      rw [ncard_insert_of_notMem hyF hFf] at this
      omega
  -- the local Harnack inequality on each `S(x, R)`
  have hloc : ∀ x ∈ F, ∀ y ∈ mongeAmpereSection Ω₀ u x (2 * R / 2),
      y ∈ mongeAmpereSection Ω₀ u x₀ h → ∀ w ∈ mongeAmpereSection Ω₀ u x (2 * R / 2),
      w ∈ mongeAmpereSection Ω₀ u x₀ h → v y ≤ A * v w := by
    intro x hxF y hy _ w hw hwS
    have hx := hFS hxF
    have hc := hcx x hx _ hKR
    have hsub := subset_closure.trans hc.2
    have h1 := hHar Ω₀ u v x (2 * R) hΩo hΩc hu hu2 hdet hx.1 (by positivity) hc.1
      (hc.2.trans hS2Ω) (hv2.mono hsub) (fun y hy => hv0 y (hsub hy))
      (fun y hy => hL y (hsub hy)) y hy w hw
    have hvw : 0 ≤ v w := hv0 w (mongeAmpereSection_mono (by linarith) hwS)
    calc v y ≤ CH * v w := h1
      _ ≤ A * v w := mul_le_mul_of_nonneg_right (hA ▸ le_max_right _ _) hvw
  have hchain := le_pow_mul_of_chain (convex_mongeAmpereSection hu x₀ h).isPreconnected hFf
    (B := fun x => mongeAmpereSection Ω₀ u x (2 * R / 2))
    (fun x => isOpen_mongeAmpereSection hΩo huc x _)
    (fun y hy => by
      obtain ⟨x, hxF, hyx⟩ := hcov y hy
      exact mem_iUnion₂.2 ⟨x, hxF, mongeAmpereSection_mono (by linarith) hyx⟩)
    hA1 (fun w hw => hv0 w (mongeAmpereSection_mono (by linarith) hw)) hloc y hy z hz
  have hvz : 0 ≤ v z := hv0 z (mongeAmpereSection_mono (by linarith) hz)
  have hFN : F.ncard ≤ ⌊N₀⌋₊ := hcard F ⟨hFf, hFS, hFd⟩
  calc v y ≤ A ^ (F.ncard + 1) * v z := hchain
    _ ≤ A ^ (⌊N₀⌋₊ + 1) * v z :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 (by omega)) hvz
    _ ≤ max 1 (A ^ (⌊N₀⌋₊ + 1)) * v z := mul_le_mul_of_nonneg_right (le_max_right _ _) hvz

end MongeAmpere.LinearizedHarnack

end
