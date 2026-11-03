module

public import DifferentialGeometry.Geometry.Comparison.BonnetMyers.RicciBound
public import DifferentialGeometry.Geometry.Comparison.NormalCoordinates.Basic
public import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Gram
public import DifferentialGeometry.Geometry.Curvature.Bounds.RiemannTensorOperator
public import DifferentialGeometry.Geometry.Exponential.ChartFlow.Orbit.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs
public import DifferentialGeometry.Topology.LocalHomeomorphism

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry
namespace CheegerGromovCompactness

open Bundle _root_.Manifold MeasureTheory Metric Set
open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman

variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]

namespace PointedFlowData

end PointedFlowData

structure FlowNoncollapsingScale
    (X : PointedFlowSeq.{u, uE, uH} (I := I)) where
  zero_mem : 0 ∈ X.D.carrier
  kappa : Real
  kappa_pos : 0 < kappa
  radius : Real
  radius_pos : 0 < radius

end CheegerGromovCompactness
end DifferentialGeometry
