/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.C1Alpha.SectionDefs
public import MongeAmpere.Convex.Blaschke
import MongeAmpere.Convex.ConvexGeometry
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Interior margins under Hausdorff convergence

Separation quantifies how much of an interior ball survives Hausdorff
perturbation. This yields stable domains for the normalized cone argument.
-/

public section

namespace MongeAmpere

open Filter Metric Set
open scoped InnerProductSpace NNReal Topology

variable {n : ℕ} {S K : Set (Space n)}

private theorem exists_unit_separating_open (hS : IsOpen S) (hSc : Convex ℝ S)
    (hne : S.Nonempty) {z : Space n} (hz : z ∉ S) :
    ∃ e : Space n, ‖e‖ = 1 ∧ ∀ x ∈ closure S, ⟪e, x - z⟫_ℝ ≤ 0 := by
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hSc hS hz
  let q := (InnerProductSpace.toDual ℝ (Space n)).symm f
  have hq : (InnerProductSpace.toDual ℝ (Space n)) q = f :=
    (InnerProductSpace.toDual ℝ (Space n)).apply_symm_apply f
  have hq₀ : q ≠ 0 := by
    intro heq
    obtain ⟨a, ha⟩ := hne
    have hfa := hf a ha
    rw [← hq, heq, map_zero] at hfa
    exact (lt_irrefl _) hfa
  have hqnorm := norm_pos_iff.mpr hq₀
  let e := ‖q‖⁻¹ • q
  have he : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hqnorm.le), inv_mul_cancel₀ hqnorm.ne']
  refine ⟨e, he, ?_⟩
  have hcont : Continuous fun a : Space n ↦ ⟪e, a - z⟫_ℝ :=
    continuous_const.inner (continuous_id.sub continuous_const)
  exact (isClosed_le hcont continuous_const).closure_subset_iff.mpr (fun a ha ↦ by
    have hlt := hf a ha
    rw [← hq] at hlt
    change ⟪q, a⟫_ℝ < ⟪q, z⟫_ℝ at hlt
    change ⟪e, a - z⟫_ℝ ≤ 0
    dsimp only [e]
    rw [real_inner_smul_left, inner_sub_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hqnorm.le) (sub_nonpos.mpr hlt.le))

/-- A ball contained in the Hausdorff target persists in a nearby open convex
set after its radius is reduced by more than the Hausdorff distance. -/
theorem closedBall_subset_openConvex_of_hausdorffDist_lt (hS : IsOpen S)
    (hSc : Convex ℝ S) (hSne : S.Nonempty) (hScompact : IsCompact (closure S))
    (hK : IsCompact K) {x : Space n} {r ρ : ℝ}
    (hball : closedBall x (r + ρ) ⊆ K)
    (hclose : hausdorffDist (closure S) K < ρ) :
    closedBall x r ⊆ S := by
  intro y hy
  by_contra hyS
  have hρ : 0 < ρ := hausdorffDist_nonneg.trans_lt hclose
  obtain ⟨e, he, hsep⟩ := exists_unit_separating_open hS hSc hSne hyS
  let z := y + ρ • e
  have hzdist : dist z y = ρ := by
    rw [dist_eq_norm]
    dsimp only [z]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le, he, mul_one]
  have hzK : z ∈ K := hball (by
    rw [mem_closedBall]
    have htri := dist_triangle z y x
    rw [hzdist] at htri
    have hy' : dist y x ≤ r := hy
    linarith only [htri, hy'])
  have hKne : K.Nonempty := ⟨z, hzK⟩
  have hfin := MongeAmpere.hausdorffEDist_ne_top_of_isCompact
    (hSne.mono subset_closure) hScompact hKne hK
  obtain ⟨w, hw, hwz⟩ := exists_dist_lt_of_hausdorffDist_lt' hzK hclose hfin
  have hq : ‖z - w‖ < ρ := by rwa [← dist_eq_norm, dist_comm]
  have hproj := real_inner_le_norm e (z - w)
  rw [he, one_mul] at hproj
  have hshift : ⟪e, z - w⟫_ℝ = ρ - ⟪e, w - y⟫_ℝ := by
    have hzw : z - w = ρ • e - (w - y) := by dsimp only [z]; abel
    rw [hzw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
      one_pow, mul_one]
  linarith only [hproj, hq, hshift, hsep w hw]

/-- Compact subsets of the interior of the Hausdorff limit have a uniform
positive interior margin in all sufficiently late domains. -/
theorem eventually_closedBall_subset_of_compact_interior {Sseq : ℕ → Set (Space n)}
    (hSopen : ∀ j, IsOpen (Sseq j)) (hSconv : ∀ j, Convex ℝ (Sseq j))
    (hSne : ∀ j, (Sseq j).Nonempty) (hScompact : ∀ j, IsCompact (closure (Sseq j)))
    (hK : IsCompact K)
    (hlim : Tendsto (fun j ↦ hausdorffDist (closure (Sseq j)) K) atTop (𝓝 0))
    {F : Set (Space n)} (hF : IsCompact F) (hFK : F ⊆ interior K) :
    ∃ r > 0, ∀ᶠ j in atTop, ∀ x ∈ F, closedBall x r ⊆ Sseq j := by
  obtain ⟨R, hR, hthick⟩ := hF.exists_cthickening_subset_open isOpen_interior hFK
  let r := R / 2
  have hr : 0 < r := half_pos hR
  refine ⟨r, hr, ?_⟩
  filter_upwards [(tendsto_order.mp hlim).2 r hr] with j hj
  intro x hx
  apply closedBall_subset_openConvex_of_hausdorffDist_lt
    (hSopen j) (hSconv j) (hSne j) (hScompact j) hK _ hj
  have hrr : r + r = R := by dsimp only [r]; ring
  rw [hrr]
  exact (closedBall_subset_cthickening hx R).trans (hthick.trans interior_subset)

/-- A point that eventually belongs to the approximating bodies belongs
to their closed Hausdorff limit. -/
theorem mem_of_eventually_mem_hausdorffLimit {Kseq : ℕ → Set (Space n)}
    (hKne : K.Nonempty) (hK : IsCompact K)
    (hcomp : ∀ j, IsCompact (Kseq j))
    (hlim : Tendsto (fun j ↦ hausdorffDist (Kseq j) K) atTop (𝓝 0))
    {x : Space n} (hx : ∀ᶠ j in atTop, x ∈ Kseq j) : x ∈ K := by
  have hdist : infDist x K ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [hx] with j hj
    exact infDist_le_hausdorffDist_of_mem hj
      (MongeAmpere.hausdorffEDist_ne_top_of_isCompact ⟨x, hj⟩ (hcomp j) hKne hK)
  exact (hK.isClosed.mem_iff_infDist_zero hKne).mpr (le_antisymm hdist infDist_nonneg)

/-- Interior balls with converging centers persist inside the limit body. -/
theorem ball_subset_of_tendsto_centers_hausdorff {Kseq : ℕ → Set (Space n)}
    (hKne : K.Nonempty) (hK : IsCompact K)
    (hcomp : ∀ j, IsCompact (Kseq j))
    (hlim : Tendsto (fun j ↦ hausdorffDist (Kseq j) K) atTop (𝓝 0))
    {xseq : ℕ → Space n} {x : Space n} (hx : Tendsto xseq atTop (𝓝 x))
    {r : ℝ} (hball : ∀ᶠ j in atTop, ball (xseq j) r ⊆ Kseq j) :
    ball x r ⊆ interior K := by
  apply interior_maximal _ isOpen_ball
  intro y hy
  apply mem_of_eventually_mem_hausdorffLimit hKne hK hcomp hlim
  have hd := hx.dist tendsto_const_nhds (b := y)
  filter_upwards [hball, (tendsto_order.mp hd).2 r (by
    rw [dist_comm]; exact hy)] with j hj hjdist
  exact hj (mem_ball.mpr (by rwa [dist_comm]))

private theorem dist_le_of_unit_bounded_convex_ball {f : Space n → ℝ}
    {x y : Space n} {r : ℝ} (hr : 0 < r)
    (hf : ConvexOn ℝ (ball x r) f)
    (hb : ∀ z ∈ ball x r, f z ∈ Icc (0 : ℝ) 1)
    (hy : dist y x < r / 2) :
    dist (f x) (f y) ≤ (4 / r) * dist x y := by
  have hLip := hf.lipschitzOnWith_of_abs_le (half_pos hr) (M := 1)
    (fun z hz ↦ by
      have hz' := hb z hz
      rw [abs_of_nonneg hz'.1]
      exact hz'.2)
  have hxy : y ∈ ball x (r - r / 2) := by
    rw [mem_ball]
    linarith only [hy]
  have hxx : x ∈ ball x (r - r / 2) := mem_ball_self (by linarith only [hr])
  have hbd := hLip.dist_le_mul x hxx y hxy
  have hcoef : 2 * (1 : ℝ) / (r / 2) = 4 / r := by ring
  simpa only [hcoef, Real.coe_toNNReal _ (show 0 ≤ 4 / r by positivity)] using hbd

/-- Eventual interior margins and bounded convexity yield a subsequence
converging uniformly on every compact subset of the limiting domain. A
countable dense set and finite covers implement the diagonal extraction. -/
theorem exists_locallyUniform_subseq_of_eventually_closedBall
    {D : Set (Space n)} {Sseq : ℕ → Set (Space n)} {f : ℕ → Space n → ℝ}
    (hDne : D.Nonempty)
    (hmargin : ∀ F ⊆ D, IsCompact F →
      ∃ r > 0, ∀ᶠ j in atTop, ∀ x ∈ F, closedBall x r ⊆ Sseq j)
    (hconv : ∀ j, ConvexOn ℝ (Sseq j) (f j))
    (hbound : ∀ j, ∀ x ∈ Sseq j, f j x ∈ Icc (0 : ℝ) 1) :
    ∃ (φ : ℕ → ℕ) (U : Space n → ℝ), StrictMono φ ∧
      ∀ F ⊆ D, IsCompact F → TendstoUniformlyOn (fun j ↦ f (φ j)) U atTop F := by
  classical
  let : Nonempty D := hDne.to_subtype
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq D
  let test : ℕ → ℕ → ℝ := fun j i ↦ max 0 (min 1 (f j (d i)))
  let Q : Set (ℕ → ℝ) := univ.pi (fun _ ↦ Icc 0 1)
  have hQ : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have htest : ∀ j, test j ∈ Q := by
    intro j
    apply Set.mem_pi.mpr
    intro i _
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨b, _, φ, hφ, hb⟩ := hQ.tendsto_subseq htest
  have htend : ∀ i, Tendsto (fun j ↦ f (φ j) (d i)) atTop (𝓝 (b i)) := by
    intro i
    obtain ⟨r, hr, hri⟩ := hmargin {(d i : Space n)}
      (singleton_subset_iff.mpr (d i).property) isCompact_singleton
    have hri' := hφ.tendsto_atTop.eventually hri
    have hbi := tendsto_pi_nhds.mp hb i
    apply hbi.congr'
    filter_upwards [hri'] with j hj
    have hi : (d i : Space n) ∈ Sseq (φ j) :=
      hj _ (mem_singleton _) (mem_closedBall_self hr.le)
    have hi' := hbound (φ j) _ hi
    change max 0 (min 1 (f (φ j) (d i))) = _
    rw [min_eq_right hi'.2, max_eq_right hi'.1]
  have hCauchy : ∀ F ⊆ D, IsCompact F →
      UniformCauchySeqOn (fun j ↦ f (φ j)) atTop F := by
    intro F hFD hF
    obtain ⟨r, hr, hFmargin⟩ := hmargin F hFD hF
    have hFmargin' := hφ.tendsto_atTop.eventually hFmargin
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    let L : ℝ := 4 / r
    have hL : 0 < L := by dsimp only [L]; positivity
    let δ := min (r / 2) (ε / (4 * L))
    have hδ : 0 < δ := lt_min (half_pos hr) (div_pos hε (mul_pos (by norm_num) hL))
    have hcover : F ⊆ ⋃ i, ball (d i : Space n) δ := by
      intro x hx
      let xD : D := ⟨x, hFD hx⟩
      obtain ⟨z, ⟨i, rfl⟩, hi⟩ := Metric.mem_closure_iff.mp (hd xD) δ hδ
      exact mem_iUnion.mpr ⟨i, hi⟩
    obtain ⟨I, hI⟩ := hF.elim_finite_subcover _ (fun _ ↦ isOpen_ball) hcover
    have htestCauchy : ∀ i, ∃ N : ℕ, ∀ j ≥ N, ∀ l ≥ N,
        dist (f (φ j) (d i)) (f (φ l) (d i)) < ε / 2 :=
      fun i ↦ Metric.cauchySeq_iff.mp ((htend i).cauchySeq) _ (half_pos hε)
    choose N hN using htestCauchy
    have hnevent : ∀ᶠ j in atTop, ∀ i ∈ I, N i ≤ j :=
      I.eventually_all.mpr (fun i _ ↦ eventually_ge_atTop (N i))
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hFmargin'.and hnevent)
    refine ⟨k, fun j hj l hl x hx ↦ ?_⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI hx)
    have hdist : dist x (d i) < δ := hxi
    have hd' : dist (d i : Space n) x < r / 2 := by
      rw [dist_comm]
      exact hdist.trans_le (min_le_left _ _)
    have hstep (q : ℕ) (hq : k ≤ q) :
        dist (f (φ q) x) (f (φ q) (d i)) < ε / 4 := by
      have hball := (hk q hq).1 x hx
      have hball' := ball_subset_closedBall.trans hball
      have hloc := dist_le_of_unit_bounded_convex_ball hr
        ((hconv (φ q)).subset hball' (convex_ball x r))
        (fun z hz ↦ hbound (φ q) z (hball' hz)) hd'
      have hmul := mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hL
      have hscalar : L * (ε / (4 * L)) = ε / 4 := by field_simp
      rw [hscalar] at hmul
      exact hloc.trans_lt hmul
    have hm := hN i j ((hk j hj).2 i hi) l ((hk l hl).2 i hi)
    have hjstep := hstep j hj
    have hlstep := hstep l hl
    have htri₁ := dist_triangle (f (φ j) x) (f (φ j) (d i)) (f (φ l) x)
    have htri₂ := dist_triangle (f (φ j) (d i)) (f (φ l) (d i)) (f (φ l) x)
    rw [dist_comm (f (φ l) (d i)) (f (φ l) x)] at htri₂
    linarith only [hm, hjstep, hlstep, htri₁, htri₂]
  let U : Space n → ℝ := fun x ↦ limUnder atTop (fun j ↦ f (φ j) x)
  refine ⟨φ, U, hφ, fun F hFD hF ↦ ?_⟩
  have hc := hCauchy F hFD hF
  apply hc.tendstoUniformlyOn_of_tendsto
  intro x hx
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hc.cauchySeq hx))

/-- For interior points common to two compactly bounded open convex
sets, the signed difference of their distances to the frontier is bounded
by the Hausdorff distance of the closures. -/
theorem infDist_frontier_le_add_hausdorffDist [NeZero n] {T : Set (Space n)}
    (hS : IsOpen S) (hScpt : IsCompact (closure S))
    (hT : IsOpen T) (hTc : Convex ℝ T) (hTcpt : IsCompact (closure T))
    {x : Space n} (hxS : x ∈ S) (hxT : x ∈ T) :
    infDist x (frontier S) ≤ infDist x (frontier T) +
      hausdorffDist (closure T) (closure S) := by
  let dS := infDist x (frontier S)
  let dT := infDist x (frontier T)
  let Δ := hausdorffDist (closure T) (closure S)
  change dS ≤ dT + Δ
  by_contra! h
  let b := (dS - dT - Δ) / 3
  have hb : 0 < b := by dsimp only [b]; linarith only [h]
  let r := dT + b
  let ρ := Δ + b
  have htotal : r + ρ < dS := by
    dsimp only [r, ρ]
    have heq : 3 * b = dS - dT - Δ := by dsimp only [b]; ring
    linarith only [heq, hb]
  have hSproper : S ≠ univ :=
    MongeAmpere.ne_univ_of_isBounded (hScpt.isBounded.subset subset_closure)
  have hTproper : T ≠ univ :=
    MongeAmpere.ne_univ_of_isBounded (hTcpt.isBounded.subset subset_closure)
  have hinner : closedBall x (r + ρ) ⊆ closure S :=
    (closedBall_subset_ball htotal).trans
      ((MongeAmpere.ball_infDist_frontier_subset hS hSproper hxS).trans subset_closure)
  have hball : closedBall x r ⊆ T :=
    closedBall_subset_openConvex_of_hausdorffDist_lt hT hTc ⟨x, hxT⟩ hTcpt hScpt
      hinner (lt_add_of_pos_right _ hb)
  have hle : r ≤ dT := (le_infDist (MongeAmpere.frontier_nonempty_of_ne_univ hTproper hxT)).mpr
    (fun y hy ↦ by
      rw [dist_comm]
      apply le_of_not_ge
      intro hdy
      have hyT := hball (mem_closedBall.mpr hdy)
      rw [hT.frontier_eq] at hy
      exact hy.2 hyT)
  dsimp only [r] at hle
  linarith only [hle, hb]

end MongeAmpere
