import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.PartialDiffeomorph
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Existence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Cage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.HatBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Framed
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.EndpointInverse
import DifferentialGeometry.Geometry.Comparison.Distance.Hessian
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLowerBound
import DifferentialGeometry.Geometry.Comparison.Toponogov.CompleteTriangleEquality
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.DifferentiatedBasisIdentityOffCenter
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.LinearEquiv
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.FirstDerivativeNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornLimitPoint
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornLocalCompletion
import DifferentialGeometry.Analysis.InnerProductSpace.KernelSecondDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.RecenteredSourceInputs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Curvature.ScalarBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.HeatEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.ConjugatingFlow.Properties
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Coordinates
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceForm
import DifferentialGeometry.Geometry.TensorField.Alternating.Bundle.Defs
import DifferentialGeometry.Analysis.Multilinear.Norm.HilbertSchmidt
import DifferentialGeometry.Topology.Equicontinuity
import DifferentialGeometry.Topology.LocallyLipschitzOperations
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.OpenEmbedding
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegmentRegularity

set_option autoImplicit false
noncomputable section
open Bundle Filter Manifold Set
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
section Local
variable {W : Type u} [TopologicalSpace W] [T2Space W] [ChartedSpace ThreeSpace W]
  [IsManifold ThreeSpaceModel ∞ W] [SigmaCompactSpace W]
end Local

variable {W : Type u} [MetricSpace W] [ChartedSpace ThreeSpace W]
  [IsManifold ThreeSpaceModel ∞ W] [SigmaCompactSpace W]

theorem finiteHorn_endRay_smooth_geodesic
    (g : SmoothRiemannianMetric ThreeSpaceModel W) (H : FiniteHorn g) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : EndRay H.endpoint,
      ContMDiffOn 𝓘(ℝ, ℝ) ThreeSpaceModel ∞ a.point (Ioo 0 (min a.length d)) ∧
      Geodesic.IsGeodesicOn g a.point (Ioo 0 (min a.length d)) := by
  have hmetric : ∀ x y : W, edist x y = riemannianEDistOf g x y := fun x y =>
    (edist_dist x y).trans (edist_eq_ofReal_dist g H x y).symm
  refine ⟨1, zero_lt_one, ?_⟩
  intro a
  have hpoint (t : ℝ) (ht : t ∈ Ioo 0 (min a.length 1)) :
      ContMDiffAt 𝓘(ℝ, ℝ) ThreeSpaceModel ∞ a.point t ∧
      Geodesic.HasGeodesicEquationAt g a.point t := by
    have htlength : t < a.length := ht.2.trans_le (min_le_left _ _)
    let R : ℝ := min t (min (a.length - t) 1) / 2
    have hmin : 0 < min t (min (a.length - t) 1) :=
      lt_min ht.1 (lt_min (sub_pos.mpr htlength) zero_lt_one)
    have hR : 0 < R := half_pos hmin
    have hRt : R < t := (half_lt_self hmin).trans_le (min_le_left _ _)
    have hRl : R < a.length - t := (half_lt_self hmin).trans_le
      ((min_le_right _ _).trans (min_le_left _ _))
    have hparam (s : ℝ) (hs : s ∈ Icc (-R) R) : t + s ∈ Ioc 0 a.length :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hdist : ∀ s ∈ Icc (-R) R, ∀ v ∈ Icc (-R) R,
        dist (a.point (t + s)) (a.point (t + v)) = |s - v| := by
      intro s hs v hv
      rw [a.minimizing (t + s) (hparam s hs) (t + v) (hparam v hv)]
      congr 1
      ring
    exact (contMDiffAt_and_geodesicEquationAt_of_metric_segment g hmetric a.point t hR hdist).imp
      id And.left
  exact ⟨fun t ht => (hpoint t ht).1.contMDiffWithinAt, fun t ht => (hpoint t ht).2⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
