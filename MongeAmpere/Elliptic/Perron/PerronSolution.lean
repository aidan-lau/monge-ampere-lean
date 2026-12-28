/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Perron.PerronLocalSolution

/-!
# Perron's method for `existsUnique_dirichlet_of_elliptic`: assembly

* `perronFn_solution`: under `PerronHyp`, the Perron function `u` lies in `C(Ω̄) ∩ C²(Ω)`, has
  locally `α`-Hölder `D²u`, solves `L u = f` in `Ω` and equals `φ` on `∂Ω`.
* `existsUnique_linear_dirichlet_of_perron`: the statement of `existsUnique_dirichlet_of_elliptic`,
  conditional on the premises `PerronComparison` (P1), `PerronBallSolvable` (P2),
  `PerronInteriorLipschitz` (P2') and `PerronBarrier` (P3); uniqueness is (P1) on `Ω`.
-/

@[expose] public section

open Set Metric Filter Matrix
open scoped NNReal ContDiff Topology

namespace MongeAmpere.LinearDirichlet.Perron

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

variable {α : ℝ≥0} {Ω : Set (E d)} {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d}
  {c f φ : (E d) → ℝ}

/-- **Perron's method** ([GT, §6.3]): the Perron function solves the Dirichlet problem. -/
theorem perronFn_solution (H : PerronHyp α Ω a b c f φ) (hα : 0 < α) :
    ContinuousOn (perronFn Ω a b c f φ) (closure Ω) ∧ ContDiffOn ℝ 2 (perronFn Ω a b c f φ) Ω ∧
      IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 (perronFn Ω a b c f φ)) ∧
      (∀ x ∈ Ω, perronOp a b c (perronFn Ω a b c f φ) x = f x) ∧
      ∀ x ∈ frontier Ω, perronFn Ω a b c f φ x = φ x := by
  set u := perronFn Ω a b c f φ with hu
  -- local data at interior points
  have hloc : ∀ x ∈ Ω, ∃ s > 0, ∃ Z : (E d) → ℝ, ContDiffOn ℝ 2 Z (ball x s) ∧
      IsLocallyHolderOn α (ball x s) (iteratedFDeriv ℝ 2 Z) ∧
      (∀ y ∈ ball x s, perronOp a b c Z y = f y) ∧ EqOn u Z (ball x s) := by
    intro x hx
    obtain ⟨s, hs, -, Z, h1, h2, h3, h4⟩ := exists_local_rep H hx
    exact ⟨s, hs, Z, h1, h2, h3, h4⟩
  have hcd : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x := by
    intro x hx
    obtain ⟨s, hs, Z, hZd, -, -, hEq⟩ := hloc x hx
    exact (hZd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hs))).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hs)) hEq)
  refine ⟨fun x hx => ?_, fun x hx => (hcd x hx).contDiffWithinAt, ?_, fun x hx => ?_,
    fun x hx => (perronFn_frontier H hx).1⟩
  · by_cases hxΩ : x ∈ Ω
    · exact (hcd x hxΩ).continuousAt.continuousWithinAt
    · have hxf : x ∈ frontier Ω := by rw [H.isOpen.frontier_eq]; exact ⟨hx, hxΩ⟩
      exact (perronFn_frontier H hxf).2
  · intro K hK hKc
    refine exists_holderOnWith_of_locally hKc hα fun x hx => ?_
    obtain ⟨s, hs, Z, -, hZh, -, hEq⟩ := hloc x (hK hx)
    obtain ⟨C, hC⟩ := hZh (closedBall x (s / 2)) (closedBall_subset_ball (half_lt_self hs))
      (isCompact_closedBall x (s / 2))
    have hsub : ball x (s / 2) ⊆ ball x s := ball_subset_ball (half_le_self hs.le)
    have hit : ∀ y ∈ ball x (s / 2), iteratedFDeriv ℝ 2 u y = iteratedFDeriv ℝ 2 Z y :=
      fun y hy => (Filter.EventuallyEq.iteratedFDeriv ℝ
        (eventually_of_mem (isOpen_ball.mem_nhds (hsub hy)) hEq : u =ᶠ[𝓝 y] Z)
        2).eq_of_nhds
    refine ⟨s / 2, half_pos hs, C, fun y hy z hz => ?_⟩
    rw [hit y hy, hit z hz]
    exact hC y (ball_subset_closedBall hy) z (ball_subset_closedBall hz)
  · obtain ⟨s, hs, Z, -, -, hZL, hEq⟩ := hloc x hx
    rw [perronOp_congr a b c (eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hs)) hEq)]
    exact hZL x (mem_ball_self hs)

/-- **`existsUnique_linear_dirichlet` conditional on (P1), (P2), (P2'), (P3)**, in the form of the
public statement. The hypotheses `hext`, `hlam`, `hell`, `ha`, `hb`, `hcα`, `hf` are not used here:
they are what the premises are proved from. -/
theorem existsUnique_linear_dirichlet_of_perron (d : ℕ) (hd : 0 < d) (α : ℝ≥0)
    (hα : α ∈ Ioo (0 : ℝ≥0) 1)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (c f φ : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (hΩo : IsOpen Ω) (hΩc : IsConnected Ω) (hΩb : Bornology.IsBounded Ω)
    (_hext : ∀ y ∈ frontier Ω, ∃ z, ∃ R > 0, closedBall z R ∩ closure Ω = {y})
    (_hlam : 0 < lam) (_hell : ∀ x ∈ Ω, ∀ ξ : Fin d → ℝ, lam * (ξ ⬝ᵥ ξ) ≤ ξ ⬝ᵥ (a x *ᵥ ξ))
    (hc : ∀ x ∈ Ω, c x ≤ 0)
    (hbdd : ∃ K : ℝ, ∀ x ∈ Ω,
      (∀ i j, |a x i j| ≤ K) ∧ (∀ i, |b x i| ≤ K) ∧ |c x| ≤ K ∧ |f x| ≤ K)
    (_ha : ∀ i j, IsLocallyHolderOn α Ω (fun x => a x i j))
    (_hb : ∀ i, IsLocallyHolderOn α Ω (fun x => b x i))
    (_hcα : IsLocallyHolderOn α Ω c) (_hf : IsLocallyHolderOn α Ω f)
    (hφ : ContinuousOn φ (frontier Ω))
    (hP1 : PerronComparison Ω a b c) (hP2 : PerronBallSolvable α Ω a b c f)
    (hP2' : PerronInteriorLipschitz α Ω a b c f) (hP3 : PerronBarrier Ω a b c) :
    ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
      (ContinuousOn u (closure Ω) ∧ ContDiffOn ℝ 2 u Ω ∧
        IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 u) ∧
        (∀ x ∈ Ω, ∑ i, ∑ j, a x i j * hessianMatrix u x i j +
          ∑ i, b x i * fderiv ℝ u x (EuclideanSpace.single i 1) + c x * u x = f x) ∧
        ∀ x ∈ frontier Ω, u x = φ x) ∧
      ∀ w : EuclideanSpace ℝ (Fin d) → ℝ,
        ContinuousOn w (closure Ω) → ContDiffOn ℝ 2 w Ω →
        IsLocallyHolderOn α Ω (iteratedFDeriv ℝ 2 w) →
        (∀ x ∈ Ω, ∑ i, ∑ j, a x i j * hessianMatrix w x i j +
          ∑ i, b x i * fderiv ℝ w x (EuclideanSpace.single i 1) + c x * w x = f x) →
        (∀ x ∈ frontier Ω, w x = φ x) → EqOn w u (closure Ω) := by
  have H : PerronHyp α Ω a b c f φ :=
    { pos := hd
      isOpen := hΩo
      nonempty := hΩc.nonempty
      isBounded := hΩb
      c_nonpos := hc
      bound := by
        obtain ⟨K, hK⟩ := hbdd
        exact ⟨K, fun x hx => ⟨(hK x hx).2.2.1, (hK x hx).2.2.2⟩⟩
      contφ := hφ
      comparison := hP1
      ballSolvable := hP2
      lipschitz := hP2'
      barrier := hP3 }
  obtain ⟨huc, hud, huh, huL, hub⟩ := perronFn_solution H hα.1
  refine ⟨perronFn Ω a b c f φ, ⟨huc, hud, huh, fun x hx => ?_, hub⟩,
    fun w hwc hwd _ hwL hwb x hx => le_antisymm ?_ ?_⟩
  · rw [← perronOp_eq]; exact huL x hx
  · refine hP1 Ω hΩo le_rfl w _ hwc hwd huc hud (fun y hy => ?_) (fun y hy => ?_) x hx
    · rw [huL y hy, perronOp_eq, hwL y hy]
    · rw [hwb y hy, hub y hy]
  · refine hP1 Ω hΩo le_rfl _ w huc hud hwc hwd (fun y hy => ?_) (fun y hy => ?_) x hx
    · rw [huL y hy, perronOp_eq, hwL y hy]
    · rw [hwb y hy, hub y hy]

end MongeAmpere.LinearDirichlet.Perron

end
