module

public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import DifferentialGeometry.External.TauCeti.Geometry.Manifold.MFDeriv.Curve
public import DifferentialGeometry.Topology.Compactness.FiniteSubcover

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology.Ehresmann

variable {E F H Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  [I.Boundaryless] [T2Space Y] [SigmaCompactSpace Y]

end DifferentialGeometry.Topology.Ehresmann
