module

public import DifferentialGeometry.Geometry.Metric.SolutionBasic.Defs
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Topology.MetricSpace.CompactUniformity
public import DifferentialGeometry.Geometry.Metric.Family.Defs
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]

namespace RicciAtFamily

end RicciAtFamily

namespace RicciSectionFamily

end RicciSectionFamily

variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

namespace SolutionFamily

omit [SigmaCompactSpace M] in
@[simp] theorem ricci_apply
    (G : SolutionFamily (I := I) (M := M))
    (t : Real) (x : M) :
    G.ricci t x = G.ricciAt t x := by
  exact metricRicci_apply (G.metric t) x

end SolutionFamily

namespace SolutionFamily
end SolutionFamily
namespace SolutionFamily
end SolutionFamily
namespace ScalarContinuousOn

end ScalarContinuousOn

namespace CanonicalScalarRegularOn

end CanonicalScalarRegularOn

namespace CanonicalRicciRegularOn

end CanonicalRicciRegularOn

namespace SolutionFamily
end SolutionFamily
namespace CompleteBoundedCurvatureSolutionOn

end CompleteBoundedCurvatureSolutionOn

end DifferentialGeometry.RicciFlow

section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Connection
open Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
namespace RicciFlow

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
variable [BoundarylessManifold I M]
variable [IsManifold I 1 M]

end RicciFlow

end DifferentialGeometry

end
