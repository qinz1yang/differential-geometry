import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import DifferentialGeometry.Geometry.Bundle.RightInverse
import DifferentialGeometry.Topology.Ehresmann.HorizontalLift
import DifferentialGeometry.Geometry.Submersion.VectorFieldLift

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold Topology
open Bundle

namespace DifferentialGeometry.Topology.Ehresmann

variable {E E' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I ∞ M] [IsManifold J ∞ N]

end DifferentialGeometry.Topology.Ehresmann
