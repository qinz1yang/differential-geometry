module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedVolumeNormalization
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.GaussianMass
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ShrinkerMass
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.ShrinkerMassRigidity

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff
open DifferentialGeometry.Geometry.Metric.RicciSoliton
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M]

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
