/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.C1Alpha.ConeLimitContradiction
public import MongeAmpere.Convex.Blaschke
public import MongeAmpere.Statements.InteriorC1Alpha.HasSectionDoubling
import MongeAmpere.C1Alpha.HausdorffInteriorMargin
import MongeAmpere.Statements.InteriorC1Alpha.HasContactSetAlternativeOfTendstoUniformlyOn
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Topology

/-!
# Passage to a degenerate cone limit
-/

public section

namespace MongeAmpere

open Filter Set Metric
open scoped Topology

variable {n : ℕ}

theorem mem_of_tendsto_of_eventually_mem_hausdorff {K : Set (Space n)}
    {S : ℕ → Set (Space n)} {xseq : ℕ → Space n} {x : Space n}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hS : ∀ j, IsCompact (S j)) (hSne : ∀ j, (S j).Nonempty)
    (hd : Tendsto (fun j ↦ hausdorffDist (S j) K) atTop (𝓝 0))
    (hx : Tendsto xseq atTop (𝓝 x)) (hm : ∀ᶠ j in atTop, xseq j ∈ S j) : x ∈ K := by
  have hlim := (continuous_infDist_pt (s := K)).continuousAt.tendsto.comp hx
  have hle : infDist x K ≤ 0 := by
    apply le_of_tendsto_of_tendsto hlim hd
    filter_upwards [hm] with j hj
    exact infDist_le_hausdorffDist_of_mem hj
      (MongeAmpere.hausdorffEDist_ne_top_of_isCompact (hSne j) (hS j) hKne hK)
  exact (hK.isClosed.mem_iff_infDist_zero hKne).mpr (le_antisymm hle infDist_nonneg)

private theorem ball_subset_of_tendsto_hausdorff {K : Set (Space n)}
    {S : ℕ → Set (Space n)} {xseq : ℕ → Space n} {x : Space n} {ρ : ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty)
    (hS : ∀ j, IsCompact (closure (S j))) (hSne : ∀ j, (closure (S j)).Nonempty)
    (hd : Tendsto (fun j ↦ hausdorffDist (closure (S j)) K) atTop (𝓝 0))
    (hx : Tendsto xseq atTop (𝓝 x)) (hm : ∀ᶠ j in atTop, ball (xseq j) ρ ⊆ S j) :
    ball x ρ ⊆ K := by
  intro y hy
  apply mem_of_tendsto_of_eventually_mem_hausdorff hK hKne hS hSne hd
    (xseq := fun j ↦ xseq j + (y - x))
  · simpa using hx.add (tendsto_const_nhds (x := y - x))
  · filter_upwards [hm] with j hj
    apply subset_closure (hj ?_)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact mem_ball_iff_norm.1 hy

/-- Uniform convergence on compact sets allows the evaluation point to vary
as long as its limit lies in the open domain. -/
theorem tendsto_apply_of_locallyUniform_of_tendsto {D : Set (Space n)}
    {U : Space n → ℝ} {useq : ℕ → Space n → ℝ}
    (hD : IsOpen D) (hU : ContinuousOn U D)
    (hu : ∀ Q ⊆ D, IsCompact Q → TendstoUniformlyOn useq U atTop Q)
    {xseq : ℕ → Space n} {x : Space n} (hx : x ∈ D)
    (ht : Tendsto xseq atTop (𝓝 x)) :
    Tendsto (fun j ↦ useq j (xseq j)) atTop (𝓝 (U x)) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD x hx
  have hclosed : closedBall x (r / 2) ⊆ D :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  have hpt : ∀ᶠ j in atTop, xseq j ∈ closedBall x (r / 2) :=
    ht.eventually (closedBall_mem_nhds _ (half_pos hr))
  have hUx := ((hU x hx).continuousAt (hD.mem_nhds hx)).tendsto.comp ht
  rw [Metric.tendsto_nhds] at hUx ⊢
  intro ε hε
  have hhalf := half_pos hε
  have hunif := Metric.tendstoUniformlyOn_iff.1
    (hu _ hclosed (isCompact_closedBall _ _)) (ε / 2) hhalf
  filter_upwards [hpt, hunif, hUx (ε / 2) hhalf] with j hj huj hc
  have hh := huj _ hj
  rw [dist_comm] at hh
  have hc' : dist (U (xseq j)) (U x) < ε / 2 := hc
  exact (dist_triangle (useq j (xseq j)) (U (xseq j)) (U x)).trans_lt (by linarith)

private theorem isCompact_limit_zeroSet {K : Set (Space n)} {S : ℕ → Set (Space n)}
    {U : Space n → ℝ} {useq : ℕ → Space n → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hK : IsCompact K) (hKne : K.Nonempty) (hS : ∀ j, IsCompact (closure (S j)))
    (hSne : ∀ j, (closure (S j)).Nonempty)
    (hd : Tendsto (fun j ↦ hausdorffDist (closure (S j)) K) atTop (𝓝 0))
    (hU : ContinuousOn U (interior K))
    (hlim : ∀ Q ⊆ interior K, IsCompact Q → TendstoUniformlyOn useq U atTop Q)
    (hcov : ∀ Q ⊆ interior K, IsCompact Q → ∀ᶠ j in atTop, Q ⊆ S j)
    (hmargin : ∀ j, ∀ z ∈ S j, useq j z ≤ 1 / 2 → ball z ρ ⊆ S j) :
    IsCompact {z ∈ interior K | U z = 0} := by
  let E : Set (Space n) := ⋂ v ∈ ball (0 : Space n) ρ, {z | z + v ∈ K}
  have hEclosed : IsClosed E := by
    refine isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ ?_
    exact hK.isClosed.preimage (continuous_id.add continuous_const)
  have hballE (z : Space n) (hz : z ∈ E) : ball z ρ ⊆ K := by
    intro y hy
    have hv : y - z ∈ ball (0 : Space n) ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hh := mem_iInter.1 (mem_iInter.1 hz (y - z)) hv
    change z + (y - z) ∈ K at hh
    simpa [add_comm z] using hh
  have hEsub : E ⊆ interior K := by
    intro z hz
    exact interior_maximal (hballE z hz) isOpen_ball (mem_ball_self hρ)
  have hEcompact := hK.of_isClosed_subset hEclosed (hEsub.trans interior_subset)
  have hzeroE : {z ∈ interior K | U z = 0} ⊆ E := by
    intro z hz
    have hs : ({z} : Set (Space n)) ⊆ interior K := singleton_subset_iff.2 hz.1
    have hzlim := (hlim _ hs isCompact_singleton).tendsto_at (mem_singleton z)
    have hzsmall : ∀ᶠ j in atTop, useq j z < 1 / 2 :=
      hzlim.eventually_lt_const (by rw [hz.2]; norm_num)
    have hstay : ∀ᶠ j in atTop, ball z ρ ⊆ S j := by
      filter_upwards [hcov _ hs isCompact_singleton, hzsmall] with j hj hsmall
      exact hmargin j z (hj (mem_singleton z)) hsmall.le
    have hzball := ball_subset_of_tendsto_hausdorff hK hKne hS hSne hd
      (xseq := fun _ ↦ z) tendsto_const_nhds hstay
    refine mem_iInter.2 fun v ↦ mem_iInter.2 fun hv ↦ hzball ?_
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    simpa [Metric.mem_ball, dist_eq_norm] using hv
  have heq : {z ∈ interior K | U z = 0} = {z ∈ E | U z = 0} := by
    ext z
    exact ⟨fun hz ↦ ⟨hzeroE hz, hz.2⟩, fun hz ↦ ⟨hEsub hz.1, hz.2⟩⟩
  rw [heq]
  have hcl : IsClosed (E ∩ U ⁻¹' {0}) :=
    (hU.mono hEsub).preimage_isClosed_of_isClosed hEclosed isClosed_singleton
  exact hEcompact.of_isClosed_subset hcl (fun _ hz ↦ hz.1)

/-- Excludes simultaneous convergence of the full and half ray radii to
`R` and `R / 2` on a varying sequence of normalized sections. -/
theorem cone_limit_data_absurd {K : Set (Space n)} {S : ℕ → Set (Space n)}
    {U : Space n → ℝ} {useq : ℕ → Space n → ℝ}
    {xseq eseq : ℕ → Space n} {Rseq rseq : ℕ → ℝ}
    {x e : Space n} {R ρ : ℝ}
    (hK : IsCompact K) (hKne : K.Nonempty) (hKconv : Convex ℝ K)
    (hS : ∀ j, IsCompact (closure (S j))) (hSne : ∀ j, (closure (S j)).Nonempty)
    (hd : Tendsto (fun j ↦ hausdorffDist (closure (S j)) K) atTop (𝓝 0))
    (hlim : ∀ Q ⊆ interior K, IsCompact Q → TendstoUniformlyOn useq U atTop Q)
    (hcov : ∀ Q ⊆ interior K, IsCompact Q → ∀ᶠ j in atTop, Q ⊆ S j)
    (hU : ConvexOn ℝ (interior K) U) (hcontact : HasContactSetAlternative (interior K) U)
    (hρ : 0 < ρ) (hmargin : ∀ j, ∀ z ∈ S j, useq j z ≤ 1 / 2 → ball z ρ ⊆ S j)
    (huseq₀ : ∀ j, ∀ z ∈ S j, 0 ≤ useq j z)
    (hxlim : Tendsto xseq atTop (𝓝 x)) (helim : Tendsto eseq atTop (𝓝 e))
    (hRlim : Tendsto Rseq atTop (𝓝 R)) (hrlim : Tendsto rseq atTop (𝓝 (R / 2)))
    (hR : 0 < R) (he : ‖e‖ = 1)
    (hxseq : ∀ j, xseq j ∈ S j ∧ useq j (xseq j) = 0)
    (hends : ∀ j, xseq j + Rseq j • eseq j ∈ closure (S j))
    (hhalf : ∀ j, xseq j + rseq j • eseq j ∈ S j ∧
      useq j (xseq j + rseq j • eseq j) = 1 / 2)
    (hchord : ∀ j, ∀ t ∈ Icc 0 (Rseq j), useq j (xseq j + t • eseq j) ≤ t / Rseq j) :
    False := by
  have hxo := ball_subset_of_tendsto_hausdorff hK hKne hS hSne hd hxlim
    (Eventually.of_forall fun j ↦ hmargin j _ (hxseq j).1 (by rw [(hxseq j).2]; norm_num))
  have hx : x ∈ interior K := interior_maximal hxo isOpen_ball (mem_ball_self hρ)
  have hKend : x + R • e ∈ K :=
    mem_of_tendsto_of_eventually_mem_hausdorff hK hKne hS hSne hd
      (hxlim.add (hRlim.smul helim)) (Eventually.of_forall hends)
  have hcont := hU.continuousOn isOpen_interior
  have hxval := tendsto_apply_of_locallyUniform_of_tendsto isOpen_interior hcont hlim hx hxlim
  have hxzero : U x = 0 :=
    tendsto_nhds_unique hxval (by simpa only [(hxseq _).2] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)))
  have hU₀ (z : Space n) (hz : z ∈ interior K) : 0 ≤ U z := by
    have hs : ({z} : Set (Space n)) ⊆ interior K := singleton_subset_iff.2 hz
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      ((hlim _ hs isCompact_singleton).tendsto_at (mem_singleton z))
    filter_upwards [hcov _ hs isCompact_singleton] with j hj
    exact huseq₀ j z (hj (mem_singleton z))
  have hzero := isCompact_limit_zeroSet hρ hK hKne hS hSne hd hcont hlim hcov hmargin
  have hmem (t : ℝ) (ht : t ∈ Ico (0 : ℝ) R) : x + t • e ∈ interior K := by
    have hcombo := hKconv.combo_interior_closure_mem_interior hx (subset_closure hKend)
      (a := 1 - t / R) (b := t / R) (sub_pos.mpr ((div_lt_one hR).mpr ht.2))
      (div_nonneg ht.1 hR.le) (by ring)
    have heq : (1 - t / R) • x + (t / R) • (x + R • e) = x + t • e := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hR.ne']
      module
    rwa [heq] at hcombo
  have hray (t : ℝ) (ht : t ∈ Ico (0 : ℝ) R) :
      x + t • e ∈ interior K ∧ U (x + t • e) ≤ t / R := by
    have htmem := hmem t ht
    refine ⟨htmem, ?_⟩
    apply le_of_tendsto_of_tendsto
      (tendsto_apply_of_locallyUniform_of_tendsto isOpen_interior hcont hlim htmem
        (hxlim.add (tendsto_const_nhds.smul helim)))
      (tendsto_const_nhds.div hRlim hR.ne')
    filter_upwards [hRlim.eventually_const_lt ht.2] with j hj
    exact hchord j t ⟨ht.1, hj.le⟩
  have hhalfmem := hmem (R / 2) ⟨by positivity, by linarith⟩
  have hhalfval := tendsto_apply_of_locallyUniform_of_tendsto isOpen_interior hcont hlim hhalfmem
    (hxlim.add (hrlim.smul helim))
  have hhalfEq : U (x + (R / 2) • e) = 1 / 2 :=
    tendsto_nhds_unique hhalfval
      (tendsto_const_nhds.congr' (Eventually.of_forall fun j ↦ (hhalf j).2.symm))
  exact (no_half_ray_equality_of_contactAlternative isOpen_interior hU hU₀ hzero
    hcontact hx hxzero he hR hray).ne hhalfEq

/-- Compactness step of `srp:lem:2`. A sequence of normalized sections with a
common doubling constant and a common interior margin at half height cannot
have half-height ray radii asymptotic to half of the full ray radii. Blaschke
selection, compactness of the ray parameters and the locally uniform
subsequence produce the data excluded by `cone_limit_data_absurd`; the limit
satisfies the contact-set alternative by `srp:thm:1prime`. -/
theorem cone_sequence_absurd [NeZero n] {A ρ : ℝ}
    {S : ℕ → Set (Space n)} {useq : ℕ → Space n → ℝ}
    {xseq eseq : ℕ → Space n} {Rseq rseq : ℕ → ℝ}
    (hSopen : ∀ j, IsOpen (S j)) (hSconv : ∀ j, Convex ℝ (S j))
    (hSin : ∀ j, ball 0 1 ⊆ S j) (hSout : ∀ j, S j ⊆ ball 0 (n : ℝ))
    (hconv : ∀ j, ConvexOn ℝ (S j) (useq j))
    (hP : ∀ j, HasSectionDoubling (S j) (useq j) A)
    (hrange : ∀ j, ∀ z ∈ S j, useq j z ∈ Icc (0 : ℝ) 1)
    (hρ : 0 < ρ) (hmargin : ∀ j, ∀ z ∈ S j, useq j z ≤ 1 / 2 → ball z ρ ⊆ S j)
    (he : ∀ j, ‖eseq j‖ = 1) (hR : ∀ j, Rseq j ∈ Icc ρ (2 * (n : ℝ)))
    (hratio : Tendsto (fun j ↦ rseq j / Rseq j) atTop (𝓝 (1 / 2)))
    (hxseq : ∀ j, xseq j ∈ S j ∧ useq j (xseq j) = 0)
    (hends : ∀ j, xseq j + Rseq j • eseq j ∈ closure (S j))
    (hhalf : ∀ j, xseq j + rseq j • eseq j ∈ S j ∧
      useq j (xseq j + rseq j • eseq j) = 1 / 2)
    (hchord : ∀ j, ∀ t ∈ Icc 0 (Rseq j), useq j (xseq j + t • eseq j) ≤ t / Rseq j) :
    False := by
  have hclsub : ∀ j, closure (S j) ⊆ closedBall (0 : Space n) n := fun j ↦
    closure_minimal ((hSout j).trans ball_subset_closedBall) isClosed_closedBall
  have hScpt : ∀ j, IsCompact (closure (S j)) := fun j ↦
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (hclsub j)
  have hSne : ∀ j, (S j).Nonempty := fun j ↦ ⟨xseq j, (hxseq j).1⟩
  have hclne : ∀ j, (closure (S j)).Nonempty := fun j ↦ (hSne j).closure
  obtain ⟨K, φ₁, hφ₁, hKne, hK, hKconv, -, hd₁⟩ := MongeAmpere.blaschke_selection
    (fun j ↦ closure (S j)) hclne hScpt (fun j ↦ (hSconv j).closure) hclsub
  let Q : Set (Space n × Space n × ℝ) :=
    closedBall 0 (n : ℝ) ×ˢ sphere 0 1 ×ˢ Icc ρ (2 * (n : ℝ))
  have hQ : IsCompact Q :=
    (isCompact_closedBall _ _).prod ((isCompact_sphere _ _).prod isCompact_Icc)
  have hmemQ : ∀ j, (xseq (φ₁ j), eseq (φ₁ j), Rseq (φ₁ j)) ∈ Q := fun j ↦
    ⟨ball_subset_closedBall (hSout _ (hxseq _).1), mem_sphere_zero_iff_norm.mpr (he _), hR _⟩
  obtain ⟨⟨x, e, R⟩, hlimQ, φ₂, hφ₂, hlim₂⟩ := hQ.tendsto_subseq hmemQ
  have hd₂ : Tendsto (fun j ↦ hausdorffDist (closure (S (φ₁ (φ₂ j)))) K) atTop (𝓝 0) :=
    hd₁.comp hφ₂.tendsto_atTop
  have hmarginK : ∀ F ⊆ interior K, IsCompact F →
      ∃ r > 0, ∀ᶠ j in atTop, ∀ y ∈ F, closedBall y r ⊆ S (φ₁ (φ₂ j)) :=
    fun F hFK hF ↦ eventually_closedBall_subset_of_compact_interior
      (Sseq := fun j ↦ S (φ₁ (φ₂ j))) (fun _ ↦ hSopen _) (fun _ ↦ hSconv _)
      (fun _ ↦ hSne _) (fun _ ↦ hScpt _) hK hd₂ hF hFK
  have h0 : ball (0 : Space n) 1 ⊆ K := fun y hy ↦
    mem_of_eventually_mem_hausdorffLimit hKne hK (fun j ↦ hScpt (φ₁ j)) hd₁
      (Eventually.of_forall fun j ↦ subset_closure (hSin _ hy))
  have hDne : (interior K).Nonempty :=
    ⟨0, interior_maximal h0 isOpen_ball (mem_ball_self one_pos)⟩
  obtain ⟨φ₃, U, hφ₃, hunif⟩ := exists_locallyUniform_subseq_of_eventually_closedBall
    (Sseq := fun j ↦ S (φ₁ (φ₂ j))) (f := fun j ↦ useq (φ₁ (φ₂ j)))
    hDne hmarginK (fun _ ↦ hconv _) (fun _ ↦ hrange _)
  let ψ : ℕ → ℕ := fun j ↦ φ₁ (φ₂ (φ₃ j))
  have hψ : Tendsto ψ atTop atTop :=
    hφ₁.tendsto_atTop.comp (hφ₂.tendsto_atTop.comp hφ₃.tendsto_atTop)
  have hcov : ∀ F ⊆ interior K, IsCompact F → ∀ᶠ j in atTop, F ⊆ S (ψ j) := by
    intro F hFK hF
    obtain ⟨r, hr, hev⟩ := hmarginK F hFK hF
    filter_upwards [hφ₃.tendsto_atTop.eventually hev] with j hj
    exact fun y hy ↦ hj y hy (mem_closedBall_self hr.le)
  obtain ⟨hUconv, hcontact⟩ := hasContactSetAlternative_of_tendstoUniformlyOn (A := A)
    (Dseq := fun j ↦ S (ψ j)) (useq := fun j ↦ useq (ψ j)) isOpen_interior hDne
    hKconv.interior (fun _ ↦ ⟨hSopen _, hSne _⟩) (fun _ ↦ ⟨hconv _, hP _⟩) hcov hunif
  have hlim₃ := hlim₂.comp hφ₃.tendsto_atTop
  have hx : Tendsto (fun j ↦ xseq (ψ j)) atTop (𝓝 x) :=
    (continuous_fst.tendsto _).comp hlim₃
  have he' : Tendsto (fun j ↦ eseq (ψ j)) atTop (𝓝 e) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim₃
  have hRl : Tendsto (fun j ↦ Rseq (ψ j)) atTop (𝓝 R) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim₃
  have hRpos : 0 < R := hρ.trans_le hlimQ.2.2.1
  have henorm : ‖e‖ = 1 := mem_sphere_zero_iff_norm.mp hlimQ.2.1
  have hrl : Tendsto (fun j ↦ rseq (ψ j)) atTop (𝓝 (R / 2)) := by
    have h := (hratio.comp hψ).mul hRl
    have hval : (1 / 2 : ℝ) * R = R / 2 := by ring
    rw [hval] at h
    refine h.congr fun j ↦ ?_
    exact div_mul_cancel₀ _ (hρ.trans_le (hR (ψ j)).1).ne'
  exact cone_limit_data_absurd (S := fun j ↦ S (ψ j)) (useq := fun j ↦ useq (ψ j))
    (xseq := fun j ↦ xseq (ψ j)) (eseq := fun j ↦ eseq (ψ j))
    (Rseq := fun j ↦ Rseq (ψ j)) (rseq := fun j ↦ rseq (ψ j))
    hK hKne hKconv (fun _ ↦ hScpt _) (fun _ ↦ hclne _) (hd₂.comp hφ₃.tendsto_atTop)
    hunif hcov hUconv hcontact hρ (fun _ ↦ hmargin _) (fun _ z hz ↦ (hrange _ z hz).1)
    hx he' hRl hrl hRpos henorm (fun _ ↦ hxseq _) (fun _ ↦ hends _) (fun _ ↦ hhalf _)
    (fun _ ↦ hchord _)

end MongeAmpere
