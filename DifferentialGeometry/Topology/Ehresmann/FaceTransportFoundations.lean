import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import DifferentialGeometry.Topology.Ehresmann.FaceTransportField
import DifferentialGeometry.Topology.Ehresmann.FaceTransportInvariance
import DifferentialGeometry.Topology.Ehresmann.FaceTransportNeighborhoods
import DifferentialGeometry.Topology.Morse.FaceTransport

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
