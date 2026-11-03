module

public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import DifferentialGeometry.Analysis.Calculus.Seminorm.Radial
public import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit.Basic
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Chart

@[expose] public section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Calculus
  (angular_hasDerivAt_zero image_radialDist_le_intervalIntegral_of_slope_le psd_sqrt_lipschitz)

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun (x : M) ↦ TangentSpace I x)]

section

variable [I.Boundaryless] [CompleteSpace E] [T2Space (TangentBundle I M)]

end

end Riemannian
end Geometry
end DifferentialGeometry
