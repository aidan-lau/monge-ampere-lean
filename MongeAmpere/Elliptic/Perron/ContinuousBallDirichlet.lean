/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Elliptic.Perron.InteriorBallEstimate
public import MongeAmpere.Dirichlet.Smooth.Continuity.C2AlphaCompactness
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Premise (P2): the Dirichlet problem on balls with continuous data

Part of the proof of `existsUnique_dirichlet_of_elliptic`. For `B̄_r(x₀) ⊆ Ω` and `g ∈ C(∂B_r(x₀))`
([GT, Thm 6.13] on a ball):

1. `exists_smooth_approx`: `g` is a uniform limit on the sphere of `C³` functions `G_n`
   (Stone–Weierstrass for the subalgebra `smoothSubalg` of restrictions of `C³` functions).
2. `exists_dirichlet_ball_scaled` solves `L v_n = f`, `v_n = G_n` on the sphere.
3. By the maximum principle (`abs_le_of_abs_ellOp_le`), `|v_n - v_m| ≤ ε_n + ε_m` on `B̄_r(x₀)`:
   `v_n → V` uniformly on `B̄_r(x₀)`, so `V ∈ C(B̄_r(x₀))` and `V = g` on the sphere.
4. `limit_regular`: the interior estimate `exists_interior_ball` bounds `v_n` in `C^{2,α}` on
   small balls uniformly in `n`; Arzelà–Ascoli in `C^{2,α}` (`exists_limit_of_hasC2AlphaBound`)
   gives `V ∈ C^{2,α}` there and `L V = f`.

* `perronBallSolvable_of_hyp`: premise (P2) of Perron's method under the hypotheses of
  `existsUnique_dirichlet_of_elliptic`.
-/

@[expose] public section

open Set Metric Filter Topology
open MongeAmpere
open scoped NNReal ContDiff

namespace MongeAmpere.LinearDirichlet

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-! ### Smooth approximation of boundary data -/

/-- Restrictions to `S` of `C³` functions on `ℝ^d`, as a subalgebra of `C(S, ℝ)`. -/
def smoothSubalg (S : Set (E d)) : Subalgebra ℝ C(S, ℝ) where
  carrier := {F | ∃ G : (E d) → ℝ, ContDiff ℝ 3 G ∧ ∀ x : S, F x = G x}
  mul_mem' := by
    rintro F₁ F₂ ⟨G₁, h1, e1⟩ ⟨G₂, h2, e2⟩
    exact ⟨fun x => G₁ x * G₂ x, h1.mul h2, fun x => by simp [e1, e2]⟩
  add_mem' := by
    rintro F₁ F₂ ⟨G₁, h1, e1⟩ ⟨G₂, h2, e2⟩
    exact ⟨fun x => G₁ x + G₂ x, h1.add h2, fun x => by simp [e1, e2]⟩
  algebraMap_mem' := fun t => ⟨fun _ => t, contDiff_const, fun x => by simp⟩

theorem smoothSubalg_separatesPoints (S : Set (E d)) : (smoothSubalg S).SeparatesPoints := by
  intro x y hxy
  set v : E d := (x : E d) - y with hv
  let F : C(S, ℝ) := ⟨fun z => inner ℝ v (z : E d), by fun_prop⟩
  refine ⟨F, ⟨F, ⟨fun z => inner ℝ v z, ?_, fun z => rfl⟩, rfl⟩, ?_⟩
  · exact contDiff_const.inner ℝ contDiff_id
  · intro h
    change inner ℝ v (x : E d) = inner ℝ v (y : E d) at h
    have h1 : inner ℝ v v = (0 : ℝ) := by
      rw [hv, inner_sub_right, ← hv, h, sub_self]
    rw [real_inner_self_eq_norm_sq] at h1
    have h2 : v = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    exact hxy (Subtype.ext (sub_eq_zero.1 h2))

/-- A continuous function on a sphere is uniformly approximated there by `C³` functions. -/
theorem exists_smooth_approx {x₀ : E d} {r : ℝ} {g : (E d) → ℝ}
    (hg : ContinuousOn g (sphere x₀ r)) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : (E d) → ℝ, ContDiff ℝ 3 G ∧ ∀ x ∈ sphere x₀ r, |G x - g x| < ε := by
  have : CompactSpace (sphere x₀ r) := isCompact_iff_compactSpace.mp (isCompact_sphere x₀ r)
  obtain ⟨⟨F, hFm⟩, hF⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (smoothSubalg (sphere x₀ r)) (smoothSubalg_separatesPoints _)
    (fun x : sphere x₀ r => g x) (continuousOn_iff_continuous_domRestrict.1 hg) ε hε
  obtain ⟨G, hG, hFG⟩ := hFm
  refine ⟨G, hG, fun x hx => ?_⟩
  have := hF ⟨x, hx⟩
  rw [Real.norm_eq_abs] at this
  simpa [hFG] using this

/-- A `C³` function is `C^{2,α}` on every ball. -/
theorem exists_hasC2AlphaBound_of_contDiff {G : (E d) → ℝ} (hG : ContDiff ℝ 3 G) {α : ℝ≥0}
    (hα : α ≤ 1) (x₀ : E d) (r : ℝ) :
    ∃ A, MongeAmpere.HasC2AlphaBound (ball x₀ r) G α A := by
  have hloc : IsLocallyHolderOn α univ (iteratedFDeriv ℝ 2 G) := by
    intro K _ hKc
    obtain ⟨R, hR⟩ := hKc.isBounded.subset_closedBall 0
    have h2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ G)) :=
      (hG.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
    obtain ⟨L, hL⟩ := (h2.contDiffOn (s := closedBall (0 : E d) R)).exists_lipschitzOnWith
      one_ne_zero (convex_closedBall _ _) (isCompact_closedBall _ _)
    have hH := (hL.mono hR).holderOnWith.of_le (D := (2 * max R 0).toNNReal)
      (fun x hx y hy => by
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        have hx' := mem_closedBall_zero_iff.1 (hR hx)
        have hy' := mem_closedBall_zero_iff.1 (hR hy)
        rw [dist_eq_norm]
        calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
          _ ≤ 2 * max R 0 := by linarith [le_max_left R 0]) hα
    exact ⟨_, Compat.holderOnWith_iteratedFDeriv_two_iff.2 hH⟩
  exact Compat.exists_hasC2AlphaBound_ball_of_ball_subset isOpen_univ
    (hG.contDiffOn.of_le (by norm_num)) hloc
    (subset_univ _) (lt_add_one r)

/-! ### Interior regularity of limits of solutions -/

variable {α : ℝ≥0} {Ω : Set (E d)} {a : (E d) → Matrix (Fin d) (Fin d) ℝ} {b : (E d) → E d}
  {c f : (E d) → ℝ} {lam : ℝ}

/-- A pointwise limit `V` on `B_r(x₀)` of uniformly bounded `C^{2,α}(B_r(x₀))` solutions of
`L v_n = f` is a classical solution with locally `α`-Hölder `D²V` (interior estimate and
compactness in `C^{2,α}` on small balls). -/
theorem limit_regular (H : BallHyp α Ω a b c f lam) {x₀ : E d} {r : ℝ}
    (hB : closedBall x₀ r ⊆ Ω) {v : ℕ → (E d) → ℝ} {V : (E d) → ℝ} {Mv : ℝ}
    (hvA : ∀ n, ∃ A, MongeAmpere.HasC2AlphaBound (ball x₀ r) (v n) α A)
    (hvL : ∀ n, ∀ x ∈ ball x₀ r, Perron.perronOp a b c (v n) x = f x)
    (hvM : ∀ n, ∀ x ∈ ball x₀ r, |v n x| ≤ Mv)
    (hV : ∀ x ∈ ball x₀ r, Tendsto (fun n => v n x) atTop (𝓝 (V x))) :
    ContDiffOn ℝ 2 V (ball x₀ r) ∧ IsLocallyHolderOn α (ball x₀ r) (iteratedFDeriv ℝ 2 V) ∧
      ∀ x ∈ ball x₀ r, Perron.perronOp a b c V x = f x := by
  have hloc : ∀ z ∈ ball x₀ r, ∃ ρ > (0 : ℝ),
      (∃ A, MongeAmpere.HasC2AlphaBound (ball z ρ) V α A) ∧
        Perron.perronOp a b c V z = f z := by
    intro z hz
    set s := r - dist z x₀ with hs
    have hs0 : 0 < s := by rw [mem_ball] at hz; linarith
    have hzs : ball z s ⊆ ball x₀ r := fun y hy => by
      rw [mem_ball] at hy ⊢; linarith [dist_triangle y z x₀]
    have hcl : closedBall z (s / 2) ⊆ ball x₀ r := (closedBall_subset_ball (by linarith)).trans hzs
    have hclΩ : closedBall z (s / 2) ⊆ Ω := hcl.trans (ball_subset_closedBall.trans hB)
    obtain ⟨Λ, -, -, -, -, hf⟩ := H.exists_coeff (isCompact_closedBall z (s / 2)) hclΩ
    obtain ⟨D, -, hD⟩ := exists_interior_ball H (by positivity : 0 < s / 2) hclΩ
    have hsub : ball z (s / 2) ⊆ ball x₀ r := ball_subset_closedBall.trans hcl
    have hw : ∀ n, MongeAmpere.HasC2AlphaBound (ball z (s / 2 / 2)) (v n) α
        (D * (Mv + Λ)) := fun n => by
      obtain ⟨A, hA⟩ := hvA n
      have hA' := hasC2AlphaBound_mono_set hA isOpen_ball hsub
      exact hD (v n) f Mv Λ hA'.2.1 (isLocallyHolderOn_of_hasC2AlphaBound hA')
        (fun x hx => hvL n x (hsub hx)) (hf.mono_set ball_subset_closedBall)
        (fun x hx => hvM n x (hsub hx))
    have hUsub : ball z (s / 2 / 2) ⊆ ball x₀ r := (ball_subset_ball (by linarith)).trans hsub
    have hUcl : closure (ball z (s / 2 / 2)) ⊆ ball x₀ r :=
      closure_ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hcl)
    obtain ⟨φ, hφ, w, -, hwA, hunif, hder⟩ := exists_limit_of_hasC2AlphaBound isBounded_ball
      (convex_ball z (s / 2 / 2)) H.α_pos (w := v)
      (fun k => by obtain ⟨A, hA⟩ := hvA k; exact hA.2.1.continuousOn.mono hUcl) hw
    have hwV : EqOn w V (ball z (s / 2 / 2)) := fun x hx =>
      tendsto_nhds_unique (hunif.tendsto_at (subset_closure hx))
        ((hV x (hUsub hx)).comp hφ.tendsto_atTop)
    have hzU : z ∈ ball z (s / 2 / 2) := mem_ball_self (by positivity)
    refine ⟨s / 2 / 2, by positivity, ⟨_, hasC2AlphaBound_congr hwA hwV⟩, ?_⟩
    have hev : V =ᶠ[𝓝 z] w := by
      filter_upwards [isOpen_ball.mem_nhds hzU] with y hy
      exact (hwV hy).symm
    rw [Perron.perronOp_congr a b c hev]
    have h1 := (tendsto_linOp a b (hder z hzU).1 (hder z hzU).2).add
      ((hunif.tendsto_at (subset_closure hzU)).const_mul (c z))
    have e : (fun k => linOp a b (v (φ k)) z + c z * v (φ k) z) = fun _ => f z :=
      funext fun k => hvL (φ k) z hz
    rw [e] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  choose ρ hρ hA hL using hloc
  refine ⟨contDiffOn_of_locally_contDiffOn fun z hz => ?_, fun K hK hKc => ?_, hL⟩
  · obtain ⟨A, hA⟩ := hA z hz
    exact ⟨ball z (ρ z hz), isOpen_ball, mem_ball_self (hρ z hz), hA.2.1.mono inter_subset_right⟩
  · refine Perron.exists_holderOnWith_of_locally hKc H.hα.1 fun x hx => ?_
    obtain ⟨A, hA⟩ := hA x (hK hx)
    exact ⟨ρ x (hK hx), hρ x (hK hx), _, (Compat.holderNormLE_of_hasC2AlphaBound hA).2.2⟩

/-! ### Premise (P2) -/

/-- **(P2)** under the hypotheses of `existsUnique_linear_dirichlet`: the Dirichlet problem `L h =
f` on a ball
`B̄_r(x₀) ⊆ Ω` with continuous boundary data has a solution `h ∈ C(B̄) ∩ C²(B)` with locally
`α`-Hölder `D²h`. -/
theorem perronBallSolvable_of_hyp (H : BallHyp α Ω a b c f lam) :
    Perron.PerronBallSolvable α Ω a b c f := by
  intro x₀ r hr hB g hg
  have : NeZero d := ⟨H.pos.ne'⟩
  obtain ⟨Λ, hΛ0, ha, hb, hc, hf⟩ := H.exists_coeff (isCompact_closedBall x₀ r) hB
  obtain ⟨Mg, hMg⟩ := (isCompact_sphere x₀ r).exists_bound_of_continuousOn hg
  have hBc : ball x₀ r ⊆ closedBall x₀ r := ball_subset_closedBall
  have hcl : closure (ball x₀ r) = closedBall x₀ r := closure_ball x₀ hr.ne'
  have hfr : frontier (ball x₀ r) = sphere x₀ r := frontier_ball x₀ hr.ne'
  choose G hG hGg using fun n : ℕ =>
    exists_smooth_approx hg (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hsolve := fun n => exists_dirichlet_ball_scaled (d := d) (φ := G n) H.α_pos H.α_lt_one
    H.lam_pos hr (fun x hx ξ => sum_mul_mul_of_dotProduct (H.ell x (hB hx)) ξ) ha hb
    (hc.mono_set hBc) (fun x hx => H.c_nonpos x (hB (hBc hx))) (hf.mono_set hBc)
    (hG n).continuous.continuousOn (exists_hasC2AlphaBound_of_contDiff (hG n) H.hα.2.le x₀ r)
  choose v hvc hvA hvbd hvL using hsolve
  have hvC : ∀ n, ContDiffOn ℝ 2 (v n) (ball x₀ r) := fun n => by
    obtain ⟨A, hA⟩ := hvA n; exact hA.2.1
  have hell : ∀ x ∈ ball x₀ r, ∀ ξ : E d, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j :=
    fun x hx ξ => sum_mul_mul_of_dotProduct (H.ell x (hB (hBc hx))) ξ
  have hbB : ∀ x ∈ ball x₀ r, ∀ i, |b x i| ≤ Λ := fun x hx i => (hb i).abs_le (hBc hx)
  have hc0 : ∀ x ∈ ball x₀ r, c x ≤ 0 := fun x hx => H.c_nonpos x (hB (hBc hx))
  -- the maximum principle: Cauchy property and uniform bound
  have hdiff : ∀ n m, ∀ x ∈ closedBall x₀ r,
      |v n x - v m x| ≤ 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by
    intro n m x hx
    have := abs_le_of_abs_ellOp_le (U := ball x₀ r) (c₀ := x₀) (R := r) (F := 0)
      (M := 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) (u := fun y => v n y - v m y) isOpen_ball
      H.lam_pos le_rfl (by positivity) hBc hell hbB hc0
      (by rw [hcl]; exact (hvc n).sub (hvc m)) ((hvC n).sub (hvC m))
      (fun y hy => by
        rw [ellOp_sub a b c ((hvC n).contDiffAt (isOpen_ball.mem_nhds hy))
          ((hvC m).contDiffAt (isOpen_ball.mem_nhds hy)), hvL n y hy, hvL m y hy, sub_self,
          abs_zero])
      (fun y hy => by
        rw [hfr] at hy
        rw [hvbd n y hy, hvbd m y hy]
        have h1 := hGg n y hy
        have h2 := hGg m y hy
        rw [abs_lt] at h1 h2
        rw [abs_le]
        constructor <;> linarith)
      x (by rw [hcl]; exact hx)
    simpa using this
  set Mv := (max Mg 0 + 1) + Λ / lam * Real.exp (2 * (|Λ| / lam + 1) * r) with hMv
  have hbound : ∀ n, ∀ x ∈ ball x₀ r, |v n x| ≤ Mv := by
    intro n x hx
    refine abs_le_of_abs_ellOp_le (U := ball x₀ r) (c₀ := x₀) (R := r) (F := Λ)
      (M := max Mg 0 + 1) (u := v n) isOpen_ball H.lam_pos hΛ0 (by positivity) hBc hell hbB
      hc0 (by rw [hcl]; exact hvc n) (hvC n)
      (fun y hy => by rw [hvL n y hy]; exact hf.abs_le (hBc hy))
      (fun y hy => by
        rw [hfr] at hy
        rw [hvbd n y hy]
        have h1 := hGg n y hy
        have h2 := hMg y hy
        rw [Real.norm_eq_abs] at h2
        have h3 : 1 / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have h4 := le_max_left Mg 0
        rw [abs_lt] at h1
        rw [abs_le] at h2 ⊢
        constructor <;> linarith)
      x (subset_closure hx)
  -- the uniform limit
  have hcs : ∀ x ∈ closedBall x₀ r, CauchySeq fun n => v n x := by
    intro x hx
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 := hdiff n N x hx
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h3 : 2 < N * ε := (div_lt_iff₀ hε).1 hN
    have h4 : 2 / ((N : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    have e : 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) = 2 / ((N : ℝ) + 1) := by ring
    linarith
  set V : (E d) → ℝ := fun x => limUnder atTop fun n => v n x with hVdef
  have hVt : ∀ x ∈ closedBall x₀ r, Tendsto (fun n => v n x) atTop (𝓝 (V x)) := fun x hx =>
    (hcs x hx).tendsto_limUnder
  have hVn : ∀ n, ∀ x ∈ closedBall x₀ r, |v n x - V x| ≤ 1 / ((n : ℝ) + 1) := by
    intro n x hx
    have h1 : Tendsto (fun m => |v n x - v m x|) atTop (𝓝 |v n x - V x|) :=
      ((hVt x hx).const_sub (v n x)).abs
    have h2 : Tendsto (fun m : ℕ => 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) atTop
        (𝓝 (1 / ((n : ℝ) + 1) + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto' h1 h2 fun m => hdiff n m x hx
  have hunif : TendstoUniformlyOn v V atTop (closedBall x₀ r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)]
      with n hn x hx
    rw [Real.dist_eq, abs_sub_comm]
    exact (hVn n x hx).trans_lt hn
  obtain ⟨hVC, hVH, hVL⟩ := limit_regular H hB hvA hvL hbound
    (fun x hx => hVt x (hBc hx))
  refine ⟨V, hunif.continuousOn (Frequently.of_forall hvc), hVC, hVH, hVL, fun x hx => ?_⟩
  have h2 : Tendsto (fun n => v n x) atTop (𝓝 (g x)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.dist_eq, hvbd n x hx]
    exact (hGg n x hx).le
  exact tendsto_nhds_unique (hVt x (sphere_subset_closedBall hx)) h2

end MongeAmpere.LinearDirichlet

end
