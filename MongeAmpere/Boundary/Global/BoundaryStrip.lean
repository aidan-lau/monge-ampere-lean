/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Boundary.Global.QuadraticForms
public import MongeAmpere.Boundary.Global.ExpansionAtBoundaryPoints

/-!
# The boundary strip ([S] Cor 7.2 and p. 37)

From the pointwise expansions `|u - P_z| ≤ C |x - z|^{2+α}` at boundary points `z`
(`exists_boundary_expansion`):

* `inner_nonneg_of_expansion`: `D²P_z` is positive semidefinite (convexity of `u`, second
  differences at `z + τ ν(z)`, `τ → 0`);
* `norm_opForm_sub_le`: `‖D²P_{z₀} - D²P_{z₁}‖ ≤ 864 |C| s^α` for `|z₀ - z₁| ≤ s` small
  (comparison of the two polynomials on a ball of radius `s/2` inside `Ω`);
* `strip_estimate`: at `y ∈ Ω` with `B_t(y) ⊆ Ω`, `|y - z| ≤ t` small, the premise
  `InteriorPerturbativeC2Alpha` at scale `t` gives `‖D²u - D²P_z‖ ≤ C₂ t^α` and
  `[D²u]_{α, B_{t/2}(y)} ≤ C₂` ([S] Rem 7.7 as used for Cor 7.2).
-/

public section

open Set Metric Filter
open scoped NNReal RealInnerProductSpace Topology

namespace MongeAmpere.GlobalRegularity

variable {d : ℕ}

local notation "E" d => EuclideanSpace ℝ (Fin d)

/-- `a ≤ k s`, `k ≥ 1`, `0 ≤ α ≤ 1` give `a^{2+α} ≤ k³ s² s^α`. -/
theorem rpow_two_add_le_mul {a k s α : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hk : 1 ≤ k)
    (hak : a ≤ k * s) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    a ^ (2 + α) ≤ k ^ 3 * (s ^ 2 * s ^ α) := by
  have h1 : a ^ (2 + α) ≤ (k * s) ^ (2 + α) := Real.rpow_le_rpow ha hak (by linarith)
  rw [Real.mul_rpow (by linarith) hs] at h1
  have h2 : k ^ (2 + α) ≤ k ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk (by linarith)
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
  rw [← BoundaryGeometry.rpow_two_add_eq hs hα0]
  calc a ^ (2 + α) ≤ k ^ (2 + α) * s ^ (2 + α) := h1
    _ ≤ k ^ 3 * s ^ (2 + α) := mul_le_mul_of_nonneg_right h2 (by positivity)

/-- The quadratic polynomial `P(x) = c + ⟪b, x - z⟫ + ⟪A (x - z), x - z⟫ / 2`. -/
@[expose] noncomputable def quadAt (c : ℝ) (b z : E d) (A : (E d) →L[ℝ] E d) (x : E d) : ℝ :=
  c + ⟪b, x - z⟫ + ⟪A (x - z), x - z⟫ / 2

/-- Second differences of a function `ε`-close to a quadratic polynomial. -/
theorem abs_secondDiff_sub_le {A : (E d) →L[ℝ] E d} (hAs : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫)
    {c : ℝ} {b z y h : E d} {u : (E d) → ℝ} {ε : ℝ}
    (h1 : |u (y + h) - quadAt c b z A (y + h)| ≤ ε)
    (h2 : |u (y - h) - quadAt c b z A (y - h)| ≤ ε) (h3 : |u y - quadAt c b z A y| ≤ ε) :
    |u (y + h) + u (y - h) - 2 * u y - ⟪A h, h⟫| ≤ 4 * ε := by
  have hq := secondDiff_quad hAs c b z y h
  simp only [quadAt] at h1 h2 h3
  rw [← hq]
  have e : u (y + h) + u (y - h) - 2 * u y -
      ((c + ⟪b, y + h - z⟫ + ⟪A (y + h - z), y + h - z⟫ / 2) +
        (c + ⟪b, y - h - z⟫ + ⟪A (y - h - z), y - h - z⟫ / 2) -
          2 * (c + ⟪b, y - z⟫ + ⟪A (y - z), y - z⟫ / 2)) =
      (u (y + h) - (c + ⟪b, y + h - z⟫ + ⟪A (y + h - z), y + h - z⟫ / 2)) +
        (u (y - h) - (c + ⟪b, y - h - z⟫ + ⟪A (y - h - z), y - h - z⟫ / 2)) -
          2 * (u y - (c + ⟪b, y - z⟫ + ⟪A (y - z), y - z⟫ / 2)) := by ring
  rw [e]
  have := abs_sub (u (y + h) - (c + ⟪b, y + h - z⟫ + ⟪A (y + h - z), y + h - z⟫ / 2) +
        (u (y - h) - (c + ⟪b, y - h - z⟫ + ⟪A (y - h - z), y - h - z⟫ / 2)))
      (2 * (u y - (c + ⟪b, y - z⟫ + ⟪A (y - z), y - z⟫ / 2)))
  have h4 := abs_add_le (u (y + h) - (c + ⟪b, y + h - z⟫ + ⟪A (y + h - z), y + h - z⟫ / 2))
        (u (y - h) - (c + ⟪b, y - h - z⟫ + ⟪A (y - h - z), y - h - z⟫ / 2))
  rw [abs_mul, abs_two] at this
  linarith

/-- Points `z + τ ν ± h` with `‖h‖ ≤ τ/2`, `τ ≤ μ`, lie in `Ω` and within `3τ/2` of `z`. -/
theorem mem_of_normal_point {α : ℝ≥0} {Ω : Set (E d)} {μ M : ℝ} {ν : (E d) → E d}
    {Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ} (h :
    BoundaryGeometry.UniformBoundaryGeometry α Ω μ M ν Q)
    {z : E d} (hz : z ∈ frontier Ω) {τ : ℝ} (hτ : 0 < τ) (hτμ : τ ≤ μ) {k : E d}
    (hk : ‖k‖ ≤ τ / 2) : z + τ • ν z + k ∈ Ω ∧ ‖z + τ • ν z + k - z‖ ≤ 3 / 2 * τ := by
  have hν := h.norm_normal z hz
  refine ⟨h.ball_subset z hz ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm]
    have e : z + τ • ν z + k - (z + μ • ν z) = (τ - μ) • ν z + k := by rw [sub_smul]; abel
    rw [e]
    calc ‖(τ - μ) • ν z + k‖ ≤ ‖(τ - μ) • ν z‖ + ‖k‖ := norm_add_le _ _
      _ ≤ (μ - τ) + τ / 2 := by
        rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
      _ < μ := by linarith
  · have e : z + τ • ν z + k - z = τ • ν z + k := by abel
    rw [e]
    calc ‖τ • ν z + k‖ ≤ ‖τ • ν z‖ + ‖k‖ := norm_add_le _ _
      _ ≤ τ + τ / 2 := by rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos hτ]; linarith
      _ = 3 / 2 * τ := by ring

/-- `‖(s/(2‖v‖)) v‖ = s/2`. -/
theorem norm_scaled {v : E d} (hv : v ≠ 0) {s : ℝ} (hs : 0 ≤ s) :
    ‖(s / (2 * ‖v‖)) • v‖ = s / 2 := by
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

theorem inner_scaled (A : (E d) →L[ℝ] E d) {v : E d} (s : ℝ) :
    ⟪A ((s / (2 * ‖v‖)) • v), (s / (2 * ‖v‖)) • v⟫ = (s / (2 * ‖v‖)) ^ 2 * ⟪A v, v⟫ := by
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring

/-- **Positive semidefiniteness of `D²P_z`** at a boundary point. -/
theorem inner_nonneg_of_expansion {α : ℝ≥0} (hα0 : 0 < α) (hα1 : (α : ℝ) ≤ 1) {Ω : Set (E d)}
    {μ M : ℝ} {ν : (E d) → E d} {Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ}
    (h : BoundaryGeometry.UniformBoundaryGeometry α Ω μ M ν Q) {z : E d} (hz : z ∈ frontier Ω)
    {u : (E d) → ℝ} (hu : ConvexOn ℝ (closure Ω) u) {c : ℝ} {b : E d} {A : (E d) →L[ℝ] E d}
    (hAs : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) {C r : ℝ} (hr : 0 < r)
    (hexp : ∀ x ∈ Ω, ‖x - z‖ < r →
      |u x - quadAt c b z A x| ≤ C * ‖x - z‖ ^ (2 + (α : ℝ))) :
    ∀ v, 0 ≤ ⟪A v, v⟫ := by
  intro v
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hμ := h.μ_pos
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  set τ₀ := min μ (r / 2) with hτ₀
  have hτ₀0 : 0 < τ₀ := lt_min hμ (by linarith)
  -- the bound at every scale `τ ≤ τ₀`
  have key : ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
      -(54 * |C| * ‖v‖ ^ 2 * τ ^ (α : ℝ)) ≤ ⟪A v, v⟫ := by
    intro τ hτ hττ₀
    have hτμ : τ ≤ μ := hττ₀.trans (min_le_left _ _)
    have hτr : τ ≤ r / 2 := hττ₀.trans (min_le_right _ _)
    set hh := (τ / (2 * ‖v‖)) • v with hhh
    have hnh : ‖hh‖ = τ / 2 := norm_scaled hv hτ.le
    set y := z + τ • ν z with hy
    have hbound : ∀ k : E d, ‖k‖ ≤ τ / 2 → z + τ • ν z + k ∈ Ω ∧
        |u (z + τ • ν z + k) - quadAt c b z A (z + τ • ν z + k)| ≤
          |C| * (27 / 8 * (τ ^ 2 * τ ^ (α : ℝ))) := by
      intro k hk
      obtain ⟨hmem, hdist⟩ := mem_of_normal_point h hz hτ hτμ hk
      refine ⟨hmem, (hexp _ hmem (by linarith)).trans ?_⟩
      have h1 := rpow_two_add_le_mul (norm_nonneg _) hτ.le (by norm_num : (1 : ℝ) ≤ 3 / 2)
        hdist α.coe_nonneg hα1
      calc C * ‖z + τ • ν z + k - z‖ ^ (2 + (α : ℝ))
          ≤ |C| * ‖z + τ • ν z + k - z‖ ^ (2 + (α : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C| * ((3 / 2) ^ 3 * (τ ^ 2 * τ ^ (α : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |C| * (27 / 8 * (τ ^ 2 * τ ^ (α : ℝ))) := by norm_num
    obtain ⟨hp, ep⟩ := hbound hh hnh.le
    obtain ⟨hm, em⟩ := hbound (-hh) (by rw [norm_neg]; exact hnh.le)
    obtain ⟨h0, e0⟩ := hbound 0 (by simp; positivity)
    simp only [add_zero] at h0 e0
    rw [← sub_eq_add_neg] at hm em
    have hsd := abs_secondDiff_sub_le hAs ep em e0
    -- convexity: the second difference of `u` is nonnegative
    have hconv : 2 * u y ≤ u (y + hh) + u (y - hh) := by
      have := hu.2 (subset_closure hp) (subset_closure hm) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have e : (1 / 2 : ℝ) • (y + hh) + (1 / 2 : ℝ) • (y - hh) = y := by
        rw [smul_add, smul_sub, add_add_sub_cancel, ← add_smul]; norm_num
      rw [e, smul_eq_mul, smul_eq_mul] at this
      linarith
    have hAh := inner_scaled A (v := v) τ
    rw [← hhh] at hAh
    have hlow : -(4 * (|C| * (27 / 8 * (τ ^ 2 * τ ^ (α : ℝ))))) ≤ ⟪A hh, hh⟫ := by
      have := (abs_le.1 hsd).2; linarith
    rw [hAh] at hlow
    have hfac : (τ / (2 * ‖v‖)) ^ 2 = τ ^ 2 / (4 * ‖v‖ ^ 2) := by ring
    rw [hfac] at hlow
    have hpos : 0 < τ ^ 2 / (4 * ‖v‖ ^ 2) := by positivity
    have e2 : 4 * (|C| * (27 / 8 * (τ ^ 2 * τ ^ (α : ℝ)))) =
        τ ^ 2 / (4 * ‖v‖ ^ 2) * (54 * |C| * ‖v‖ ^ 2 * τ ^ (α : ℝ)) := by
      have hv2 : ‖v‖ ^ 2 ≠ 0 := by positivity
      have e3 : τ ^ 2 / (4 * ‖v‖ ^ 2) * (54 * |C| * ‖v‖ ^ 2 * τ ^ (α : ℝ)) =
          27 / 2 * |C| * τ ^ 2 * τ ^ (α : ℝ) * (‖v‖ ^ 2 / ‖v‖ ^ 2) := by ring
      rw [e3, div_self hv2]; ring
    rw [e2, ← mul_neg] at hlow
    exact le_of_mul_le_mul_left hlow hpos
  -- let `τ → 0`
  have hlim : Tendsto (fun n : ℕ => -(54 * |C| * ‖v‖ ^ 2 * (τ₀ / (n + 1)) ^ (α : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => τ₀ / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul τ₀
      simpa [div_eq_mul_inv] using this
    have h2 := h1.rpow_const (p := (α : ℝ)) (Or.inr α.coe_nonneg)
    rw [Real.zero_rpow (by exact_mod_cast hα0.ne')] at h2
    simpa using (h2.const_mul (54 * |C| * ‖v‖ ^ 2)).neg
  have hn1 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  refine le_of_tendsto hlim (Eventually.of_forall fun n => key _ (div_pos hτ₀0 (hn1 n)) ?_)
  rw [div_le_iff₀ (hn1 n)]
  nlinarith [hτ₀0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem opForm_symm {A : (E d) →L[ℝ] E d} (hAs : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (v w : E d) :
    opForm A v w = opForm A w v := by
  rw [opForm_apply, opForm_apply, hAs, real_inner_comm]

/-- `‖opForm A₀ - opForm A₁‖ ≤ k` from the quadratic forms. -/
theorem norm_opForm_sub_le_of {A₀ A₁ : (E d) →L[ℝ] E d} (hA₀ : ∀ v w, ⟪A₀ v, w⟫ = ⟪v, A₀ w⟫)
    (hA₁ : ∀ v w, ⟪A₁ v, w⟫ = ⟪v, A₁ w⟫) {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ v, |⟪A₀ v, v⟫ - ⟪A₁ v, v⟫| ≤ k * ‖v‖ ^ 2) : ‖opForm A₀ - opForm A₁‖ ≤ k := by
  refine norm_le_of_abs_apply_self_le (fun v w => ?_) hk (fun v => ?_)
  · simp only [sub_apply]
    rw [opForm_symm hA₀ v w, opForm_symm hA₁ v w]
  · simp only [sub_apply, opForm_apply]
    exact h v

/-- **Hölder continuity of `D²P_z` along `∂Ω`.** If `u` is `C|x - z_i|^{2+α}`-close to `P_i`
near `z_0, z_1 ∈ ∂Ω` and `|z_0 - z_1| ≤ τ`, then `‖D²P_0 - D²P_1‖ ≤ 500 |C| τ^α`
(compare on `B_{τ/2}(z_0 + τ ν(z_0)) ⊆ Ω`). -/
theorem norm_opForm_sub_le {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {Ω : Set (E d)}
    {μ M : ℝ} {ν : (E d) → E d} {Q : (E d) → (E d) →L[ℝ] (E d) →L[ℝ] ℝ}
    (h : BoundaryGeometry.UniformBoundaryGeometry α Ω μ M ν Q) {z₀ z₁ : E d} (hz₀ : z₀ ∈ frontier Ω)
    {u : (E d) → ℝ} {c₀ c₁ : ℝ} {b₀ b₁ : E d} {A₀ A₁ : (E d) →L[ℝ] E d}
    (hA₀ : ∀ v w, ⟪A₀ v, w⟫ = ⟪v, A₀ w⟫) (hA₁ : ∀ v w, ⟪A₁ v, w⟫ = ⟪v, A₁ w⟫) {C r : ℝ}
    (hexp₀ : ∀ x ∈ Ω, ‖x - z₀‖ < r →
      |u x - quadAt c₀ b₀ z₀ A₀ x| ≤ C * ‖x - z₀‖ ^ (2 + (α : ℝ)))
    (hexp₁ : ∀ x ∈ Ω, ‖x - z₁‖ < r →
      |u x - quadAt c₁ b₁ z₁ A₁ x| ≤ C * ‖x - z₁‖ ^ (2 + (α : ℝ)))
    {τ : ℝ} (hτ : 0 < τ) (hτμ : τ ≤ μ) (hτr : 5 / 2 * τ < r) (hzτ : ‖z₀ - z₁‖ ≤ τ) :
    ‖opForm A₀ - opForm A₁‖ ≤ 500 * |C| * τ ^ (α : ℝ) := by
  have hε : ∀ k : E d, ‖k‖ ≤ τ / 2 → z₀ + τ • ν z₀ + k ∈ Ω ∧
      |u (z₀ + τ • ν z₀ + k) - quadAt c₀ b₀ z₀ A₀ (z₀ + τ • ν z₀ + k)| ≤
        |C| * (125 / 8 * (τ ^ 2 * τ ^ (α : ℝ))) ∧
      |u (z₀ + τ • ν z₀ + k) - quadAt c₁ b₁ z₁ A₁ (z₀ + τ • ν z₀ + k)| ≤
        |C| * (125 / 8 * (τ ^ 2 * τ ^ (α : ℝ))) := by
    intro k hk
    obtain ⟨hmem, hdist⟩ := mem_of_normal_point h hz₀ hτ hτμ hk
    have hd₁ : ‖z₀ + τ • ν z₀ + k - z₁‖ ≤ 5 / 2 * τ := by
      have e : z₀ + τ • ν z₀ + k - z₁ = (z₀ + τ • ν z₀ + k - z₀) + (z₀ - z₁) := by abel
      rw [e]
      calc _ ≤ ‖z₀ + τ • ν z₀ + k - z₀‖ + ‖z₀ - z₁‖ := norm_add_le _ _
        _ ≤ 3 / 2 * τ + τ := add_le_add hdist hzτ
        _ = 5 / 2 * τ := by ring
    have hd₀ : ‖z₀ + τ • ν z₀ + k - z₀‖ ≤ 5 / 2 * τ := by linarith
    have bnd : ∀ a : ℝ, 0 ≤ a → a ≤ 5 / 2 * τ →
        C * a ^ (2 + (α : ℝ)) ≤ |C| * (125 / 8 * (τ ^ 2 * τ ^ (α : ℝ))) := by
      intro a ha haτ
      have h1 := rpow_two_add_le_mul ha hτ.le (by norm_num : (1 : ℝ) ≤ 5 / 2) haτ
        α.coe_nonneg hα1
      calc C * a ^ (2 + (α : ℝ)) ≤ |C| * a ^ (2 + (α : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |C| * ((5 / 2) ^ 3 * (τ ^ 2 * τ ^ (α : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = |C| * (125 / 8 * (τ ^ 2 * τ ^ (α : ℝ))) := by norm_num
    exact ⟨hmem, (hexp₀ _ hmem (by linarith)).trans (bnd _ (norm_nonneg _) hd₀),
      (hexp₁ _ hmem (by linarith)).trans (bnd _ (norm_nonneg _) hd₁)⟩
  refine norm_opForm_sub_le_of hA₀ hA₁ (by positivity) (fun v => ?_)
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  set hh := (τ / (2 * ‖v‖)) • v with hhh
  have hnh : ‖hh‖ = τ / 2 := norm_scaled hv hτ.le
  obtain ⟨-, ep₀, ep₁⟩ := hε hh hnh.le
  obtain ⟨-, em₀, em₁⟩ := hε (-hh) (by rw [norm_neg]; exact hnh.le)
  obtain ⟨-, e0₀, e0₁⟩ := hε 0 (by simp; positivity)
  simp only [add_zero] at e0₀ e0₁
  rw [← sub_eq_add_neg] at em₀ em₁
  have s₀ := abs_secondDiff_sub_le hA₀ ep₀ em₀ e0₀
  have s₁ := abs_secondDiff_sub_le hA₁ ep₁ em₁ e0₁
  have hdiff : |⟪A₀ hh, hh⟫ - ⟪A₁ hh, hh⟫| ≤ 8 * (|C| * (125 / 8 * (τ ^ 2 * τ ^ (α : ℝ)))) := by
    rw [abs_le] at s₀ s₁ ⊢; constructor <;> linarith
  rw [inner_scaled A₀ τ, inner_scaled A₁ τ, ← mul_sub, abs_mul,
    abs_of_nonneg (sq_nonneg _)] at hdiff
  have hpos : 0 < (τ / (2 * ‖v‖)) ^ 2 := by positivity
  have e2 : 8 * (|C| * (125 / 8 * (τ ^ 2 * τ ^ (α : ℝ)))) =
      (τ / (2 * ‖v‖)) ^ 2 * (500 * |C| * τ ^ (α : ℝ) * ‖v‖ ^ 2) := by
    have hv2 : ‖v‖ ^ 2 ≠ 0 := by positivity
    have e3 : (τ / (2 * ‖v‖)) ^ 2 * (500 * |C| * τ ^ (α : ℝ) * ‖v‖ ^ 2) =
        125 * |C| * τ ^ 2 * τ ^ (α : ℝ) * (‖v‖ ^ 2 / ‖v‖ ^ 2) := by ring
    rw [e3, div_self hv2]; ring
  rw [e2] at hdiff
  exact le_of_mul_le_mul_left hdiff hpos

/-- **The strip estimate** ([S] Cor 7.2 via Rem 7.7): at `y` with `B_t(y) ⊆ Ω`, close to a
boundary point `z` with expansion `P_z`, the perturbative interior estimate at scale `t`
with `ε = (8|C| + 2K) t^α`. -/
theorem strip_estimate {α : ℝ≥0} (hα1 : (α : ℝ) ≤ 1) {lam Λ ε₀ C₂ : ℝ}
    (hPB : PerturbBound d α lam Λ ε₀ C₂) {Ω : Set (E d)} {u f : (E d) → ℝ}
    (hu : ConvexOn ℝ (closure Ω) u) (hC2 : ContDiffOn ℝ 2 u Ω)
    (hdet : ∀ x ∈ Ω, (hessianMatrix u x).det = f x) {K : ℝ}
    (hfK : ∀ x ∈ Ω, ∀ x' ∈ Ω, |f x - f x'| ≤ K * ‖x - x'‖ ^ (α : ℝ))
    {z : E d} {c f₀ : ℝ} {b : E d} {A : (E d) →L[ℝ] E d}
    (hAs : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hApos : ∀ v, 0 ≤ ⟪A v, v⟫) (hAn : ‖A‖ ≤ Λ)
    (hAdet : A.det = f₀) (hlam : lam ≤ f₀) (hf₀ : ∀ x ∈ Ω, |f x - f₀| ≤ K * ‖x - z‖ ^ (α : ℝ))
    {C r : ℝ} (hexp : ∀ x ∈ Ω, ‖x - z‖ < r →
      |u x - quadAt c b z A x| ≤ C * ‖x - z‖ ^ (2 + (α : ℝ)))
    {y : E d} {t : ℝ} (ht : 0 < t) (hball : ball y t ⊆ Ω) (hyz : ‖y - z‖ ≤ t) (htr : 2 * t < r)
    (hK : 0 ≤ K) (hsmall : (8 * |C| + 2 * K) * t ^ (α : ℝ) ≤ ε₀) :
    ∀ x ∈ ball y (t / 2),
      ‖fderiv ℝ (fderiv ℝ u) x - opForm A‖ ≤ C₂ * ((8 * |C| + 2 * K) * t ^ (α : ℝ)) ∧
      ∀ x' ∈ ball y (t / 2), ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) x'‖ ≤
        C₂ * (8 * |C| + 2 * K) * ‖x - x'‖ ^ (α : ℝ) := by
  set ε := (8 * |C| + 2 * K) * t ^ (α : ℝ) with hεdef
  have htα : 0 < t ^ (α : ℝ) := Real.rpow_pos_of_pos ht _
  have hxz : ∀ x ∈ ball y t, ‖x - z‖ ≤ 2 * t := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    have e : x - z = (x - y) + (y - z) := by abel
    rw [e]; linarith [norm_add_le (x - y) (y - z)]
  have h2α : (2 * t) ^ (α : ℝ) ≤ 2 * t ^ (α : ℝ) := by
    rw [Real.mul_rpow (by norm_num) ht.le]
    have : (2 : ℝ) ^ (α : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (α : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
        _ = 2 := Real.rpow_one 2
    exact mul_le_mul_of_nonneg_right this htα.le
  have hP := hPB z y t ε c b A u f ht (by positivity) hsmall hAs hApos hAn (hAdet ▸ hlam)
    (hu.subset (hball.trans subset_closure) (convex_ball y t)) (hC2.mono hball)
    (fun x hx => hdet x (hball hx))
    (fun x hx => by
      rw [hAdet]
      have h1 := hf₀ x (hball hx)
      have h2 : K * ‖x - z‖ ^ (α : ℝ) ≤ K * (2 * t) ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hxz x hx) α.coe_nonneg) hK
      have h3 : K * (2 * t) ^ (α : ℝ) ≤ K * (2 * t ^ (α : ℝ)) := mul_le_mul_of_nonneg_left h2α hK
      have h4 : 0 ≤ 8 * |C| * t ^ (α : ℝ) := by positivity
      have e : ε = 8 * |C| * t ^ (α : ℝ) + K * (2 * t ^ (α : ℝ)) := by rw [hεdef]; ring
      linarith)
    (fun x hx x' hx' => by
      have h1 := hfK x (hball hx) x' (hball hx')
      have e : ‖x - x'‖ ^ (α : ℝ) = t ^ (α : ℝ) * (‖x - x'‖ / t) ^ (α : ℝ) := by
        rw [Real.div_rpow (norm_nonneg _) ht.le]; field_simp
      have h2 : K ≤ 8 * |C| + 2 * K := by have := abs_nonneg C; linarith
      rw [e] at h1
      calc |f x - f x'| ≤ K * (t ^ (α : ℝ) * (‖x - x'‖ / t) ^ (α : ℝ)) := h1
        _ ≤ (8 * |C| + 2 * K) * (t ^ (α : ℝ) * (‖x - x'‖ / t) ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ε * (‖x - x'‖ / t) ^ (α : ℝ) := by rw [hεdef]; ring)
    (fun x hx => by
      have h1 := hexp x (hball hx) (by linarith [hxz x hx])
      have h2 := rpow_two_add_le_mul (norm_nonneg _) ht.le (by norm_num : (1 : ℝ) ≤ 2)
        (hxz x hx) α.coe_nonneg hα1
      have h3 : C * ‖x - z‖ ^ (2 + (α : ℝ)) ≤ |C| * (2 ^ 3 * (t ^ 2 * t ^ (α : ℝ))) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      have h4 : 0 ≤ 2 * K * t ^ (α : ℝ) * t ^ 2 := by positivity
      have e : ε * t ^ 2 = |C| * (2 ^ 3 * (t ^ 2 * t ^ (α : ℝ))) + 2 * K * t ^ (α : ℝ) * t ^ 2 := by
        rw [hεdef]; ring
      simp only [quadAt] at h1
      linarith)
  intro x hx
  refine ⟨(hP x hx).1, fun x' hx' => ?_⟩
  have h1 := (hP x hx).2 x' hx'
  have e : C₂ * ε * (‖x - x'‖ / t) ^ (α : ℝ) = C₂ * (8 * |C| + 2 * K) * ‖x - x'‖ ^ (α : ℝ) := by
    rw [Real.div_rpow (norm_nonneg _) ht.le, hεdef]; field_simp
  rwa [e] at h1

end MongeAmpere.GlobalRegularity

end
