import DifferentialGeometry.Geometry.Comparison.Distance.Hessian
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLowerBound
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSSecondCovariantDerivative
import DifferentialGeometry.Geometry.Connection.LeviCivita.Characterization.CanonicalConnection
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.Christoffel
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.SmoothAlongExpansion
import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Linearity
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
import DifferentialGeometry.Geometry.Curvature.Bochner.WeitzenbockIdentity
import DifferentialGeometry.Geometry.Curvature.Components.LocalFrame
import DifferentialGeometry.Geometry.Curvature.Components.RicciIdentity
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Reconstruction.RicciControlsRiemann
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Proper
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.RiemannianIsometry
import DifferentialGeometry.Geometry.Hyperbolic.Hyperboloid.Volume
import DifferentialGeometry.Geometry.Measure.LocalIsometry
import DifferentialGeometry.Geometry.Metric.Construction.CompactPerturbationCompleteness
import DifferentialGeometry.Geometry.Metric.Isometry.Topology
import DifferentialGeometry.Topology.LocallyLipschitzOperations

open MeasureTheory
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)
open scoped Manifold ContDiff

namespace DifferentialGeometry.Hyperboloid

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance : MeasurableSpace (Hyperboloid E) := borel (Hyperboloid E)
private local instance : BorelSpace (Hyperboloid E) := ⟨rfl⟩

theorem measurePreserving_isometryEquiv (e : Hyperboloid E ≃ᵢ Hyperboloid E) :
    MeasurePreserving e
      (riemannianVolumeMeasure 𝓘(ℝ, E) (Hyperboloid E) riemannianMetric)
      (riemannianVolumeMeasure 𝓘(ℝ, E) (Hyperboloid E) riemannianMetric) := by
  let D := isometryDiffeomorph e (n := ∞)
  have hmetric : ∀ z : Hyperboloid E, ∀ u v : TangentSpace 𝓘(ℝ, E) z,
      riemannianMetric.inner z u v = riemannianMetric.inner (D z)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D z u) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) D z v) := by
    intro z u v
    exact (riemannianMetric_inner_mfderiv_isometryEquiv e z u v).symm
  have hmap := Geometry.Measure.riemannianVolumeMeasure_map_of_injective_local_isometry
    riemannianMetric riemannianMetric D D.isLocalDiffeomorph D.injective hmetric
  refine ⟨e.continuous.measurable, ?_⟩
  change Measure.map e (riemannianVolumeMeasure 𝓘(ℝ, E) (Hyperboloid E) riemannianMetric) =
    (riemannianVolumeMeasure 𝓘(ℝ, E) (Hyperboloid E) riemannianMetric).restrict
      (Set.range e) at hmap
  rw [Set.range_eq_univ.mpr e.surjective, Measure.restrict_univ] at hmap
  exact hmap

end DifferentialGeometry.Hyperboloid
