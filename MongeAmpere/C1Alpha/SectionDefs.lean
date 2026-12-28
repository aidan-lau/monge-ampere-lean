/-
Copyright (c) 2026 Aidan Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aidan Lau, Claude
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence

public section

namespace MongeAmpere

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

@[expose] abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

@[expose] noncomputable def centroidContraction (s : Set (Space n)) (a : ℝ) :
    Set (Space n) :=
  let b := ((volume s).toReal)⁻¹ • (∫ x in s, x ∂volume)
  (fun x ↦ b + a • (x - b)) '' s

@[expose] noncomputable def sectionCone (S : Set (Space n)) (u : Space n → ℝ)
    (x₀ : Space n) (t : ℝ) (w : Space n) : ℝ :=
  t * gauge ((fun x ↦ x - x₀) '' {x ∈ S | u x < t}) w

end MongeAmpere
