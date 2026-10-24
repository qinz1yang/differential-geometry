import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactClassification
import DifferentialGeometry.Geometry.Metric.Approximation.NonnegativeSectionalCarrier

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private instance finrankThreeNeZero' : NeZero (Module.finrank ℝ E3) := ⟨by simp⟩

end DifferentialGeometry.Geometry.Collapse
