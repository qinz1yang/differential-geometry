/-
Copyright (c) 2026 Zhengyang Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhengyang Zhang
-/
module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Topology.Algebra.Support

@[expose] public section

open Function Set
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis.GeometricMeasure.Currents

noncomputable section

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Covector (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E [⋀^Fin n]→L[ℝ] ℝ

abbrev EuclideanForm (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :=
  E → Covector E n

def IsSmoothForm {n : ℕ} (omega : EuclideanForm E n) : Prop :=
  ContDiff ℝ ∞ omega

def IsTestForm {n : ℕ} (omega : EuclideanForm E n) : Prop :=
  IsSmoothForm omega ∧ HasCompactSupport omega

abbrev SmoothFormOn (U : Set E) (n : ℕ) :=
  {omega : EuclideanForm E n // ContDiffOn ℝ ∞ omega U}

def pullbackForm {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (U : Set E) (f : E → F) (omega : EuclideanForm F n) :
    EuclideanForm E n :=
  fun x ↦ (omega (f x)).compContinuousLinearMap (fderivWithin ℝ f U x)

end

end DifferentialGeometry.Analysis.GeometricMeasure.Currents
