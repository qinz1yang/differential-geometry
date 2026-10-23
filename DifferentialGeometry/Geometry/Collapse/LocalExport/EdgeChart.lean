import Mathlib
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Composition
import DifferentialGeometry.Analysis.Estimates.GeometricTail
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Tensor.Weak
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.Variation.ConnectionDifference
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.PointwiseDerivative
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.L2JetBound
import DifferentialGeometry.Analysis.Spectral.Intrinsic.ConnectionLaplacianMaximalRegularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.CenteredDecomposition
import DifferentialGeometry.Geometry.Collapse.CurvatureRadiusScaling
import DifferentialGeometry.Geometry.Collapse.DistancePerturbationGradient
import DifferentialGeometry.Geometry.Collapse.DistanceSmoothing.LipschitzSmoothing
import DifferentialGeometry.Geometry.Collapse.EdgeReferenceChartApplications
import DifferentialGeometry.Geometry.Collapse.EdgeReferenceChartRows
import DifferentialGeometry.Geometry.Collapse.RankOneValueCoordinates
import DifferentialGeometry.Geometry.Collapse.StrongEdgeFullCollarCover
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Composition.PartialDiffeomorph
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.Existence
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.CenterOfMass.NormalCoordinates.BoundedGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Cage
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.Composition
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Gluing.Uniform.HatBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.Framed
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Phase.EndpointInverse
import DifferentialGeometry.Geometry.Comparison.AmbientBufferComparison
import DifferentialGeometry.Geometry.Comparison.Distance.Hessian
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLowerBound
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Local
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Polar
import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Ratio
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeScaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.FlowLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.MetricVariation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.AllBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Solution.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.FirstDerivativeNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Frame.Invariant
import Mathlib.Topology.Order.IsLUB
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.Estimate
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Limit.Smooth
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.RicciFromJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Restart.SolutionBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Curvature.ScalarBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Parabolic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.HeatEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.Existence
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.Regularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.VectorFieldFamily
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.GaugeRecovery.FlatInteriorRicciFlowPde
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.FirstOrderPairing
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Time.FirstOrderAffineRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Galerkin.CoordinateSolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.TopOrderPermutationH4Bounds
import DifferentialGeometry.Geometry.Metric.Approximation.EdgeDiskCoverage
import DifferentialGeometry.Geometry.Metric.Approximation.RealSplitting
import DifferentialGeometry.Geometry.Metric.Approximation.Transport
import DifferentialGeometry.Geometry.Metric.Family.Uhlenbeck
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Tensor.Alternating.Bundle.Defs
import DifferentialGeometry.Topology.LocallyLipschitzOperations
import DifferentialGeometry.Topology.Manifold.CountableAtlas
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.Paths
import DifferentialGeometry.Topology.MetricSpace.CalibratedSignedPrefix
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.TraceFreeRicci.Evolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Commutator.FirstTermBound

set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold Set Metric
open scoped Topology ContDiff Manifold NNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.MetricGeometry DifferentialGeometry.Analysis

namespace DifferentialGeometry.Geometry.Collapse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [mM : MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

structure EdgeChart (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (Δ σ μ b γ β : ℝ) (A : Set M) (ρ F : M → ℝ) where
  center : M
  rho_center : ρ center = 1
  center_mem : center ∈ A
  Y : Type
  [instY : MetricSpace Y]
  q : Y
  split : KleinerLottApprox center (WithLp.toLp 2 ((0 : ℝ), q)) b
  Qn : M → WithLp 2 (ℝ × ℝ)
  Qn_fst : ∀ z, (Qn z).fst = (split.toFun z).fst
  coord : M → ℝ
  domain : Set M
  isOpen_domain : IsOpen domain
  closedBall_subset_domain : closedBall center (100 * Δ) ⊆ domain
  contMDiffOn_coord : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ coord domain
  coord_center : coord center = 0
  lipschitz : LipschitzWith (Real.toNNReal (1 + σ)) coord
  value : ∀ x ∈ ball center (100 * Δ), |coord x - (split.toFun x).fst| < μ * Δ
  test : ∀ x ∈ ball center (100 * Δ), ∀ x' ∈ ball center (1000 * Δ), 100 * Δ < dist x x' →
    ∀ w : TangentSpace I x, g.inner x w w = 1 →
    intrinsicGeodesic g hEnorm x w (dist x x') = x' →
    |mvfderiv (I := I) coord x w - ((split.toFun x').fst - (split.toFun x).fst) / dist x x'| < σ
  disk_subset : ball center (3 * Δ) ⊆ edgeDiskDomain center Δ (fun x => coord x.val) F ρ
  cutoff_eq_one : EqOn ((Subtype.val : ball center (100 * Δ) → M).extend
    (fun x => edgeCoordinateProfile (coord x.val / Δ) *
      edgeHeightProfile (F x.val / (Δ * ρ x.val))) 0) 1 (ball center (3 * Δ))
  collar : ∀ x ∈ ball center (100 * Δ), |coord x| ≤ 10 * Δ →
    Δ / 10 ≤ F x / ρ x → F x / ρ x ≤ 10 * Δ →
    ∃ hq : 99 / 100 ≤ ρ x ∧ ρ x ≤ 101 / 100,
      (letI := mM.rescale (ρ x)⁻¹ (inv_pos.mpr (lt_of_lt_of_le (by norm_num) hq.1));
        ∃ Φ : KleinerLottApprox x (WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))) β,
          ∀ y, Φ.toFun y = @planeComparisonMap M mM Qn center x Δ (ρ x) y) ∧
      let J := edgeReferenceCoordinates ![coord, fun z => F z / ρ z]
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ J (ball x (300 * ρ x)) ∧
      (∀ y ∈ ball x (100 * ρ x), Function.Surjective (mvfderiv (I := I) J y)) ∧
      (∀ y ∈ ball x (100 * ρ x), ∀ z ∈ ball x (100 * ρ x),
        ‖J y - J z‖ ≤ (1 + γ) * (dist y z / ρ x)) ∧
      (∀ y ∈ ball x (100 * ρ x), infDist (J y) (ball (J x) 100) < 100 * γ) ∧
      (∀ v ∈ ball (J x) 100, ∃ y ∈ ball x (100 * ρ x), ‖J y - v‖ < 100 * γ) ∧
      ∀ y ∈ ball x (100 * ρ x), ∀ z ∈ ball x (100 * ρ x / γ), ρ x < dist y z →
        ∀ W : TangentSpace I y, g.inner y W W = 1 →
        intrinsicGeodesic g hEnorm y W (dist y z) = z →
        ‖ρ x • mvfderiv (I := I) J y W - (dist y z / ρ x)⁻¹ •
          (planeReferenceIsometry (planeComparisonMap Qn center x Δ (ρ x) z) -
            planeReferenceIsometry (planeComparisonMap Qn center x Δ (ρ x) y))‖ < γ

end DifferentialGeometry.Geometry.Collapse
