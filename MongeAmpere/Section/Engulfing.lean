/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import MongeAmpere.Section.SectionNormalization

/-!
# Engulfing property of interior sections

The engulfing property ([Le] Thm 2.10, [G] Thm 3.3.7), with its corollaries. Standing setting: `Ω`
open convex, `u` convex and `C²` on `Ω`, `λ ≤ det D²u ≤ Λ`; `S(y, t) = mongeAmpereSection Ω u y t`.

* `Engulfs Ω u θ` (no premises): the engulfing property with constant `θ`: if `S(y, 2t)` is
  bounded with `closure S(y, 2t) ⊆ Ω` and `x ∈ S(y, t)`, then `S(y, t) ⊆ S(x, θ t)`;
* `fderiv_normalizedFn_apply` (no premises): `DŴ(z) w = t⁻¹ (Du(Φ z) - Du(x)) (A w)`;
* `exists_engulfing` (premises `h28` = `exists_abs_pow_le_volume_subdifferentialImage`, `h46` =
  `exists_volume_section_bounds`, both verbatim): a universal `θ₀ > 2` (depending only on `d, λ, Λ`)
  with `Engulfs Ω u θ₀` for every `(Ω, u)` of the standing setting. Proof: normalize `S(y, 2t)`;
  `Φ⁻¹ x` has depth `≥ c₁ 2^{-d}` (`exists_depth_section`), so `|DŴ(Φ⁻¹ x)| ≤ 2^d / c₁`
  (`norm_fderiv_normalizedFn_mul_infDist_le`), and for `z ∈ S(y, t)`
  `u z - ℓ_x(z) = (u - ℓ_y)(z) - (u - ℓ_y)(x) - (Du(x) - Du(y))(z - x) < t + 2t (2^d / c₁) 2d`;
* the corollaries, all premise-free consequences of `Engulfs Ω u θ`:
  `Engulfs.mem_of_mem` (quasi-symmetry: `x ∈ S(y, t) ⇒ y ∈ S(x, θ t)`),
  `Engulfs.mem_of_mem_of_mem` (quasi-triangle: `z ∈ S(x, h)`, `y ∈ S(z, h)` ⇒ `y ∈ S(x, θ² h)`),
  `Engulfs.subset_of_inter` ([Le] Lemma 2.14(i), `K = 2θ²`).

**Deviation in [Le] Lemma 2.14(i).** [Le]'s proof applies the engulfing property to the section
`S(z, 2θ₀h₁)` centred at a point `z` of `S(x₁, h₁) ∩ S(x₂, h₂)`, which needs
`closure S(z, 4θ₀h₁) ⊆ Ω`; the hypotheses `S(xᵢ, 40hᵢ) ⋐ Ω` do not give this without the inclusion
property ([Le] Thm 2.12). `Engulfs.subset_of_inter` therefore takes the compact containment (and
boundedness) of `S(z, 4θh₁)` as a hypothesis, proved in `Section/InclusionOfSections.lean`.
-/

public section

open Set Metric MeasureTheory

namespace MongeAmpere.SectionGeometry

open MongeAmpere.Compat

variable {d : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin d)

set_option hygiene false in
local notation "Mat" => Matrix (Fin d) (Fin d) ℝ

set_option hygiene false in
local notation "toE" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)

/-- **Engulfing property** of the sections of `u` in `Ω` with constant `θ`: whenever `S(y, 2t)` is
bounded and compactly contained in `Ω` and `x ∈ S(y, t)`, `S(y, t) ⊆ S(x, θ t)`. -/
@[expose] def Engulfs (Ω : Set E) (u : E → ℝ) (θ : ℝ) : Prop :=
  ∀ (y : E) (t : ℝ), y ∈ Ω → 0 < t →
    Bornology.IsBounded (mongeAmpereSection Ω u y (2 * t)) →
    closure (mongeAmpereSection Ω u y (2 * t)) ⊆ Ω →
    ∀ x ∈ mongeAmpereSection Ω u y t,
      mongeAmpereSection Ω u y t ⊆ mongeAmpereSection Ω u x (θ * t)

/-- **Derivative of the normalized function**: `DŴ(z) w = t⁻¹ (Du(Φ z) - Du(x)) (A w)`. -/
theorem fderiv_normalizedFn_apply (u : E → ℝ) (x : E) (t : ℝ) (c : E) (A : Mat) {z : E}
    (huz : DifferentiableAt ℝ u (johnMap c A z)) (w : E) :
    fderiv ℝ (normalizedFn u x t c A) z w =
      t⁻¹ * (fderiv ℝ u (johnMap c A z) (toE A w) - fderiv ℝ u x (toE A w)) := by
  have hℓ : HasFDerivAt (fun y => u x + fderiv ℝ u x (y - x) + t) (fderiv ℝ u x)
      (johnMap c A z) := by
    have h : (fun y => u x + fderiv ℝ u x (y - x) + t) =
        fun y => fderiv ℝ u x y + (u x - fderiv ℝ u x x + t) := by
      funext y; rw [map_sub]; ring
    rw [h]
    exact (fderiv ℝ u x).hasFDerivAt.add_const _
  have hg : HasFDerivAt (fun y => t⁻¹ * (u y - (u x + fderiv ℝ u x (y - x) + t)))
      (t⁻¹ • (fderiv ℝ u (johnMap c A z) - fderiv ℝ u x)) (johnMap c A z) :=
    (huz.hasFDerivAt.sub hℓ).const_mul t⁻¹
  have hW := hg.comp z (hasFDerivAt_johnMap c A z)
  rw [normalizedFn_eq_comp, hW.fderiv]
  simp [smul_eq_mul]

/-- **Engulfing property** ([Le] Thm 2.10, [G] Thm 3.3.7), conditional on
`exists_abs_pow_le_volume_subdifferentialImage`
(`h28`) and `exists_volume_section_bounds` (`h46`), both verbatim: there is `θ₀ > 2`, depending only
on
`d, λ, Λ`, such that `Engulfs Ω u θ₀` for every open convex `Ω` and every convex `C²` function
`u` on `Ω` with `λ ≤ det D²u ≤ Λ`. -/
theorem exists_engulfing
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
    (hd : 1 ≤ d) {lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) :
    ∃ θ₀ : ℝ, 2 < θ₀ ∧
      ∀ (Ω : Set E) (u : E → ℝ),
        IsOpen Ω → Convex ℝ Ω → ConvexOn ℝ Ω u → ContDiffOn ℝ 2 u Ω →
        (∀ y ∈ Ω, lam ≤ (hessianMatrix u y).det ∧ (hessianMatrix u y).det ≤ Λ) →
        Engulfs Ω u θ₀ := by
  obtain ⟨c₁, hc₁, hdepth⟩ := exists_depth_section h28 h46 hd hlam hlamΛ
  have hd0 : 0 < d := hd
  set K : ℝ := 4 * d * 2 ^ d / c₁ with hKdef
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hK : 0 < K := by positivity
  refine ⟨2 + K, by linarith, fun Ω u hΩo hΩc hu hu2 hdet y t hy ht hSb hScl x hx z hz => ?_⟩
  have hdiff : ∀ w ∈ Ω, DifferentiableAt ℝ u w := fun w hw =>
    (hu2.differentiableOn (by norm_num)).differentiableAt (hΩo.mem_nhds hw)
  have hxΩ : x ∈ Ω := hx.1
  have hzΩ : z ∈ Ω := hz.1
  -- the gradient term, in the normalized coordinates of `S(y, 2t)`
  have hkey : |fderiv ℝ u x (z - x) - fderiv ℝ u y (z - x)| ≤ K * t := by
    have h2t : 0 < 2 * t := by linarith
    obtain ⟨c, A, hJ⟩ :=
      exists_isJohnNormalization_section hd0 hΩo hu hu2.continuousOn hy h2t hSb
    have hA := hJ.det_ne_zero
    set G := johnMap c A ⁻¹' mongeAmpereSection Ω u y (2 * t) with hGdef
    have hsub : mongeAmpereSection Ω u y t ⊆ mongeAmpereSection Ω u y (2 * t) :=
      mongeAmpereSection_mono (by linarith)
    have hξx : johnMap c A (johnCenter c A x) = x := johnMap_johnCenter c hA x
    have hζz : johnMap c A (johnCenter c A z) = z := johnMap_johnCenter c hA z
    have hξ' : johnCenter c A x ∈
        johnMap c A ⁻¹' mongeAmpereSection Ω u y ((1 / 2) * (2 * t)) := by
      rw [mem_preimage, hξx, show (1 / 2 : ℝ) * (2 * t) = t by ring]; exact hx
    have hξG : johnCenter c A x ∈ G := by rw [hGdef, mem_preimage, hξx]; exact hsub hx
    have hζG : johnCenter c A z ∈ G := by rw [hGdef, mem_preimage, hζz]; exact hsub hz
    have hdep := (hdepth Ω u y (2 * t) c A hΩo hΩc hu hu2 hdet hy h2t hSb hScl hJ).2 (1 / 2)
      (by norm_num) (by norm_num) _ hξ'
    have hdx : DifferentiableAt ℝ u (johnMap c A (johnCenter c A x)) := by
      rw [hξx]; exact hdiff x hxΩ
    have hgrad := norm_fderiv_normalizedFn_mul_infDist_le hu hy (hdiff y hy) h2t hξG hdx
    set N := ‖fderiv ℝ (normalizedFn u y (2 * t) c A) (johnCenter c A x)‖ with hNdef
    have hN0 : 0 ≤ N := norm_nonneg _
    -- `N ≤ 2^d / c₁`
    have hnorm : N ≤ 2 ^ d / c₁ := by
      have h1 : N * (c₁ * (1 - 1 / 2) ^ d) ≤ 1 :=
        (mul_le_mul_of_nonneg_left hdep hN0).trans hgrad
      have h2 : (1 - 1 / 2 : ℝ) ^ d * 2 ^ d = 1 := by
        rw [← mul_pow]; norm_num
      rw [le_div_iff₀ hc₁]
      calc N * c₁ = N * (c₁ * (1 - 1 / 2) ^ d) * 2 ^ d := by
            rw [mul_assoc N, mul_assoc c₁, h2, mul_one]
        _ ≤ 1 * 2 ^ d := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 ^ d := one_mul _
    -- `‖ζ - ξ‖ ≤ 2d`
    have hζξ : ‖johnCenter c A z - johnCenter c A x‖ ≤ 2 * d := by
      have h1 := mem_ball_zero_iff.1 (hJ.2.2 hζG)
      have h2 := mem_ball_zero_iff.1 (hJ.2.2 hξG)
      calc ‖johnCenter c A z - johnCenter c A x‖
          ≤ ‖johnCenter c A z‖ + ‖johnCenter c A x‖ := norm_sub_le _ _
        _ ≤ 2 * d := by linarith
    have hid := fderiv_normalizedFn_apply u y (2 * t) c A hdx
      (johnCenter c A z - johnCenter c A x)
    have hAζξ : toE A (johnCenter c A z - johnCenter c A x) = z - x := by
      rw [← johnMap_sub, hξx, hζz]
    rw [hξx, hAζξ] at hid
    have hbound : |fderiv ℝ (normalizedFn u y (2 * t) c A) (johnCenter c A x)
        (johnCenter c A z - johnCenter c A x)| ≤ 2 ^ d / c₁ * (2 * d) := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hnorm hζξ (norm_nonneg _) (by positivity))
    rw [hid, abs_mul, abs_of_pos (inv_pos.2 h2t)] at hbound
    have hfin := (inv_mul_le_iff₀ h2t).1 hbound
    calc |fderiv ℝ u x (z - x) - fderiv ℝ u y (z - x)| ≤ 2 * t * (2 ^ d / c₁ * (2 * d)) := hfin
      _ = K * t := by rw [hKdef]; ring
  -- the decomposition `u z - ℓ_x(z) = (u - ℓ_y)(z) - (u - ℓ_y)(x) - (Du(x) - Du(y))(z - x)`
  refine ⟨hzΩ, ?_⟩
  have hz2 := hz.2
  have hconv := add_fderiv_le_of_convexOn hu hy hxΩ (hdiff y hy)
  have hlin : fderiv ℝ u y (z - y) = fderiv ℝ u y (z - x) + fderiv ℝ u y (x - y) := by
    rw [← map_add]; congr 1; abel
  have habs := (abs_le.1 hkey).1
  nlinarith

/-! ### Corollaries (no premises) -/

variable {Ω : Set E} {u : E → ℝ} {θ : ℝ}

/-- **Quasi-symmetry**: `x ∈ S(y, t) ⇒ y ∈ S(x, θ t)`, when `S(y, 2t)` is bounded and
compactly contained in `Ω`. -/
theorem Engulfs.mem_of_mem (hE : Engulfs Ω u θ) {y : E} {t : ℝ} (hy : y ∈ Ω) (ht : 0 < t)
    (hb : Bornology.IsBounded (mongeAmpereSection Ω u y (2 * t)))
    (hcl : closure (mongeAmpereSection Ω u y (2 * t)) ⊆ Ω) {x : E}
    (hx : x ∈ mongeAmpereSection Ω u y t) : y ∈ mongeAmpereSection Ω u x (θ * t) :=
  hE y t hy ht hb hcl x hx (mem_mongeAmpereSection_self hy ht)

/-- **Quasi-triangle inequality**: `z ∈ S(x, h)` and `y ∈ S(z, h)` give `y ∈ S(x, θ² h)`, when
`S(x, 2h)` and `S(z, 2θh)` are bounded and compactly contained in `Ω` and `θ ≥ 1`. -/
theorem Engulfs.mem_of_mem_of_mem (hE : Engulfs Ω u θ) (hθ : 1 ≤ θ) {x z y : E} {h : ℝ}
    (hx : x ∈ Ω) (hh : 0 < h)
    (hbx : Bornology.IsBounded (mongeAmpereSection Ω u x (2 * h)))
    (hclx : closure (mongeAmpereSection Ω u x (2 * h)) ⊆ Ω)
    (hbz : Bornology.IsBounded (mongeAmpereSection Ω u z (2 * (θ * h))))
    (hclz : closure (mongeAmpereSection Ω u z (2 * (θ * h))) ⊆ Ω)
    (hz : z ∈ mongeAmpereSection Ω u x h) (hy : y ∈ mongeAmpereSection Ω u z h) :
    y ∈ mongeAmpereSection Ω u x (θ ^ 2 * h) := by
  have hzΩ : z ∈ Ω := hz.1
  have hθh : 0 < θ * h := by positivity
  -- `x ∈ S(z, θ h)` (quasi-symmetry at `x`)
  have hxz : x ∈ mongeAmpereSection Ω u z (θ * h) := hE.mem_of_mem hx hh hbx hclx hz
  -- `y ∈ S(z, θ h)`
  have hyz : y ∈ mongeAmpereSection Ω u z (θ * h) :=
    mongeAmpereSection_mono (by nlinarith) hy
  have h := hE z (θ * h) hzΩ hθh hbz hclz x hxz hyz
  rwa [← mul_assoc, ← sq] at h

/-- **[Le] Lemma 2.14(i)**, with `K = 2θ²`: if `z ∈ S(x₁, h₁) ∩ S(x₂, h₂)` and `h₂ ≤ 2h₁`, then
`S(x₂, h₂) ⊆ S(x₁, 2θ² h₁)`. Hypotheses: `S(x₁, 2h₁)`, `S(x₂, 2h₂)` and `S(z, 4θh₁)` bounded and
compactly contained in `Ω`. The last one is not among [Le]'s hypotheses (`S(xᵢ, 40hᵢ) ⋐ Ω`) but
is used by [Le]'s proof (engulfing for `S(z, 2θh₁)`); see the module docstring. -/
theorem Engulfs.subset_of_inter (hE : Engulfs Ω u θ) (hθ : 0 < θ) {x₁ x₂ z : E} {h₁ h₂ : ℝ}
    (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (h21 : h₂ ≤ 2 * h₁)
    (hb₁ : Bornology.IsBounded (mongeAmpereSection Ω u x₁ (2 * h₁)))
    (hcl₁ : closure (mongeAmpereSection Ω u x₁ (2 * h₁)) ⊆ Ω)
    (hb₂ : Bornology.IsBounded (mongeAmpereSection Ω u x₂ (2 * h₂)))
    (hcl₂ : closure (mongeAmpereSection Ω u x₂ (2 * h₂)) ⊆ Ω)
    (hbz : Bornology.IsBounded (mongeAmpereSection Ω u z (2 * (2 * θ * h₁))))
    (hclz : closure (mongeAmpereSection Ω u z (2 * (2 * θ * h₁))) ⊆ Ω)
    (hz₁ : z ∈ mongeAmpereSection Ω u x₁ h₁) (hz₂ : z ∈ mongeAmpereSection Ω u x₂ h₂) :
    mongeAmpereSection Ω u x₂ h₂ ⊆ mongeAmpereSection Ω u x₁ (2 * θ ^ 2 * h₁) := by
  have hzΩ : z ∈ Ω := hz₁.1
  -- `S(x₂, h₂) ⊆ S(z, θ h₂) ⊆ S(z, 2θ h₁)`
  have hA : mongeAmpereSection Ω u x₂ h₂ ⊆ mongeAmpereSection Ω u z (2 * θ * h₁) :=
    (hE x₂ h₂ hx₂ hh₂ hb₂ hcl₂ z hz₂).trans (mongeAmpereSection_mono (by nlinarith))
  -- `x₁ ∈ S(z, θ h₁) ⊆ S(z, 2θ h₁)`
  have hB : x₁ ∈ mongeAmpereSection Ω u z (2 * θ * h₁) :=
    mongeAmpereSection_mono (by nlinarith) (hE.mem_of_mem hx₁ hh₁ hb₁ hcl₁ hz₁)
  have hpos : 0 < 2 * θ * h₁ := by positivity
  have h := hE z (2 * θ * h₁) hzΩ hpos hbz hclz x₁ hB
  refine hA.trans (h.trans (mongeAmpereSection_mono (le_of_eq (by ring))))

end MongeAmpere.SectionGeometry

end
