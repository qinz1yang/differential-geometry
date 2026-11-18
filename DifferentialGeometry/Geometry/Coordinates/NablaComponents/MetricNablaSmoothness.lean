module

public import DifferentialGeometry.Geometry.Coordinates.NablaComponents.Regularity
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Operator.CovariantTensor
public import DifferentialGeometry.Geometry.TensorField.Field

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry

open _root_.Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold _root_.Topology ContDiff BigOperators

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

end DifferentialGeometry.Geometry
