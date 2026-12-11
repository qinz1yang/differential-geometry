module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import DifferentialGeometry.Geometry.Coordinates.Fields.Scalar
public import DifferentialGeometry.Geometry.Coordinates.Fields.Vector

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry.Geometry.Operator.DirectionalDerivative



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

export DifferentialGeometry.Geometry.Coordinates.Fields.Vector (chartCoeff chartCoeffOnE)
export DifferentialGeometry.Geometry.Coordinates.Fields (chartCoeff_contMDiffOn chartCoeff_def chartCoeff_recompose chartCoeffOnE_contDiffOn scalarOnE scalarOnE_contDiffOn scalarOnE_contDiffWithinAt scalarOnE_def scalarOnE_extChartAt)
export DifferentialGeometry.Geometry.Coordinates.Frame (extChartAt_source_eq_chartAt_source trivializationAt_baseSet_eq_chartAt_source)

def tangentSectionAction
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : M → ℝ) : M → ℝ :=
  fun x => mfderiv I 𝓘(ℝ) f x (X x)

def chartPullZero (α : M) (f : M → ℝ) : E → ℝ :=
  (extChartAt I α).target.indicator (scalarOnE (I := I) α f)



end DifferentialGeometry.Geometry.Operator.DirectionalDerivative
