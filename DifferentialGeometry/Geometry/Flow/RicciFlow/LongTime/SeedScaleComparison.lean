import Mathlib
import DifferentialGeometry.Analysis.Calculus.Compactness.Interval
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.Smooth
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Application
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.OperatorField.Composition
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.L2Operator.MixedTensor
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.L2Operator.UnboundedOperator
import DifferentialGeometry.Analysis.Elliptic.MetricDensity
import DifferentialGeometry.Analysis.Elliptic.MetricExtension.ClosedCellDensity
import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior.EffectiveSourceRegularity
import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity.LeibnizCoefficients
import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.DirichletForm.FinsetSumSwap
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
import DifferentialGeometry.Analysis.ODE.InvariantSet.Nagumo
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.LinearChangeOfVariables
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nemytskii.LocallyLipschitzModulus
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.ClassicalEquation
import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.LinearizedChristoffel
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Regularity.PointwiseDerivative
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Quadratic.Regularity
import DifferentialGeometry.Analysis.Sobolev.Chart.Regularity
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakPartialSource
import DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.ProductTwoTerm
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.ChartParallelTransportOpNorm.ChristoffelCkBound
import DifferentialGeometry.Analysis.Sobolev.HebeyBlock.FiberNorm.ChartFrameNorm
import DifferentialGeometry.Analysis.Sobolev.Solutions.SobolevToCinftyRep
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.Density
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.L2BanachIsomorphism
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.LieCorrection.ZeroOrder.Coefficient.L2JetBound
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.SlotInsertSelfAdjointPairing
import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Coefficient.PerOrderJetTower
import DifferentialGeometry.Analysis.Spectral.CurvatureOperatorSpectrum
import DifferentialGeometry.Analysis.Spectral.Intrinsic.ConnectionLaplacianMaximalRegularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.CenteredDecomposition
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.SmoothStrongPair
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.StrongSpectral
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RicciRHSRealizeJet
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.GalerkinPairing
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricPerturbation.Difference.JetNorm
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricPerturbation.Family.SmallC0
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.SelfAdjointDerivative
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.CurvatureCoefficientField
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Equivalence.SecondOrderSpectralIterate
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Separable
import DifferentialGeometry.Geometry.Bundle.LocalFramePullback
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.QuadraticBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.CenteredJetBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Compact
import DifferentialGeometry.Geometry.Comparison.Distance.LocalSegmentSmoothness
import DifferentialGeometry.Geometry.Comparison.DistanceHessianLowerBound
import DifferentialGeometry.Geometry.Connection.Laplacian.PullbackHom
import DifferentialGeometry.Geometry.Connection.ModelNorm
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.TensorIdentification
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Estimates.RankRaisingBilinearGrid
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.BracketContraction
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.ContractionTerms
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.CurvatureTracePairing
import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.MovingFrame.RemainderDivergenceForm
import DifferentialGeometry.Geometry.Curvature.SecondOrderDefect.MetricTraceIntertwining
import DifferentialGeometry.Geometry.Curvature.UniversalCover
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PullbackConnectionBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TimeContinuity.CoordinateJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.DeTurck.PullbackFlat
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.AncientRankOne
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.AllBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.LaplacianBoundScaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorKernel
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.FullyPulledDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.MixedJetCovariantDerivative
import Mathlib.Topology.Order.IsLUB
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.Estimate
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Limit.Smooth
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.Compactness
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.RicciFromJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extension.Restart.SolutionBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductCurveShortTime
import DifferentialGeometry.Analysis.Calculus.CalculusBackground
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LargerBallCanonicalSupply
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaModelCurvatureWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ScalarLaplacianJet
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CoOrientedNeckChainReflection
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.EndChartTipSideDiameter
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersRadialNesting
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersNeckEndScale
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointBufferedCanonical
import DifferentialGeometry.Analysis.InnerProductSpace.KernelSecondDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelTheorem
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabClosedMetricEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessComparisonTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialFiniteCapFrontier
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.TerminalRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalRicciJetOperators
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalScalarAncientLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseCrossingSeparation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedModelRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessNormContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientConnectionContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplittingNullPlane
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ChartConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CrossModelTimeJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderConnection
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.HarnackSelectedInjectivity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalAncientFlowCompactnessLowDimension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TimeJetConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.TimeJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedZeroComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RegularPoleRescalings
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Measure
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointHamiltonJacobiAE
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostDistanceSlope
import DifferentialGeometry.Geometry.Neck.SpatialNeckBusemannDiameter
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Minimality.TwoPieces
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.JacobiMinimality
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Span
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.FlowBall.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardFirstTimeJet
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Local
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.Existence
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.Regularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.VectorFieldFamily
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.GaugeRecovery.FlatInteriorRicciFlowPde
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.FirstOrderPairing
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Time.FirstOrderAffineRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Galerkin.CoordinateSolution
import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Pairing.TopOrderPermutationH4Bounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LocalPullbackCurvature
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.ExtinctionCriterion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.EndNeckContractReduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.PositiveComponentSpaceForm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Jacobian.LocalRepresentation
import DifferentialGeometry.Geometry.Metric.EndChart
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricConclusions
import DifferentialGeometry.Topology.Manifold.Background
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Order.Interval.Set.IsoIoo
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCarrierCoreCapCoverFrontier
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PuncturedCoreComponent
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildSimplicityFrontierReduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutCoreHalfSpaceModel
import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassReduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryContinuation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryMetricEventMetricAlignment
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckChainAxialArms
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreExtinctionTimeBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabContinuationDeepInside
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalConnectedCore
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalRetainedVolume
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.UncutDiscardedClassification
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.CutoffDivergence
import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegment
import DifferentialGeometry.Geometry.Geodesic.Minimizing.TriangleEquality
import DifferentialGeometry.Geometry.Measure.Area.WeakBoundaryCompetitors
import DifferentialGeometry.Geometry.Metric.Comparison.PathLength
import DifferentialGeometry.Geometry.Metric.Conformal.Connection
import DifferentialGeometry.Geometry.Metric.Conformal.Operators
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Geometry.Metric.Sphere.TwoDimensionalQuotient
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.FirstVariation
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Reparametrization.ConductivityStream
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Reparametrization.RegularizedMetric
import DifferentialGeometry.Topology.Collar.Attachment
import DifferentialGeometry.Topology.Compactness.ProductChartBand
import DifferentialGeometry.Topology.Covering.EmbeddedLift
import DifferentialGeometry.Topology.Homology.RayComplementCoverEvaluation
import DifferentialGeometry.Topology.LoopSpace.FamilySphere
import DifferentialGeometry.Topology.LoopSpace.RegularBounds
import DifferentialGeometry.Topology.LoopSpace.RegularTopology
import DifferentialGeometry.Topology.Manifold.AffineBallTransport
import DifferentialGeometry.Topology.Manifold.BallChartModelIsotopy
import DifferentialGeometry.Topology.Manifold.BallChartStraightening
import DifferentialGeometry.Topology.Manifold.ClosedBallInducedBoundaryOrientation
import DifferentialGeometry.Topology.Manifold.Orientation.SurfaceFrame
import DifferentialGeometry.Topology.Manifold.PositiveCylinderAnnulus
import DifferentialGeometry.Topology.Manifold.RelativeCollar
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingInterior
import DifferentialGeometry.Topology.Manifold.SphereCylinderAnnulus
import DifferentialGeometry.Topology.Manifold.StereographicCylinder
import DifferentialGeometry.Topology.Morse.HalfSpaceModel
import DifferentialGeometry.Topology.PiecewiseLinear.BallPairSimplex
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryDiskPersistence
import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryLinkDirections
import DifferentialGeometry.Topology.PiecewiseLinear.CircleSolidTorus
import DifferentialGeometry.Topology.PiecewiseLinear.CompactRelativeApproximation
import DifferentialGeometry.Topology.PiecewiseLinear.FoldCrossing
import DifferentialGeometry.Topology.PiecewiseLinear.LevelConvexification
import DifferentialGeometry.Topology.PiecewiseLinear.LocallyFiniteHomeomorphTower
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BoundaryPush
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.BranchCollarCoordinates
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.DoubleBoundaryPush
import DifferentialGeometry.Topology.PiecewiseLinear.PLCellBoundaryHoledChart
import DifferentialGeometry.Topology.PiecewiseLinear.ParametricTriangleHeightCut
import DifferentialGeometry.Topology.PiecewiseLinear.TubeApproximation
import DifferentialGeometry.Topology.PiecewiseLinear.BandForbiddenBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.CollaredFillingIntersection
import DifferentialGeometry.Topology.PiecewiseLinear.CollaredSheetAnnuliEnlargement
import DifferentialGeometry.Topology.PiecewiseLinear.CrossingCircleCells
import DifferentialGeometry.Topology.PiecewiseLinear.CrossingCircleCore
import DifferentialGeometry.Topology.PiecewiseLinear.CrossingCircleLinks
import DifferentialGeometry.Topology.PiecewiseLinear.CrossingCircleSides
import DifferentialGeometry.Topology.PiecewiseLinear.CylindricalStripCrosscuts
import DifferentialGeometry.Topology.PiecewiseLinear.FillingFaceAnnuli
import DifferentialGeometry.Topology.PiecewiseLinear.LocalResidualCells
import DifferentialGeometry.Topology.PiecewiseLinear.NullMeridianReturningDisk
import DifferentialGeometry.Topology.PiecewiseLinear.PiercingConfiguration
import DifferentialGeometry.Topology.PiecewiseLinear.PiercingDiskMotion
import DifferentialGeometry.Topology.PiecewiseLinear.SeamAnnulusExtensionChart
import DifferentialGeometry.Topology.PiecewiseLinear.SeamBaseArcs
import DifferentialGeometry.Topology.PiecewiseLinear.SeamCoordinateAlignment
import DifferentialGeometry.Topology.PiecewiseLinear.SecondMotionCarriers
import DifferentialGeometry.Topology.PiecewiseLinear.SmallRegularNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.SphereDiskCancellation
import DifferentialGeometry.Topology.PiecewiseLinear.ThreeCrossingModel
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexSlabDeletion
import DifferentialGeometry.Topology.PiecewiseLinear.Smoothing
import DifferentialGeometry.Topology.PiecewiseLinear.TransitionSubdivisionOnOverlap
import DifferentialGeometry.Topology.PiecewiseLinear.VertexSectionRegularity
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.LeftUnitLaw
import DifferentialGeometry.Topology.ThreeManifold.CutCapCollaredQuotientGluing
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreAmbientSmooth
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapNeckManifold
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCutCapGeometry
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FullRetainedUnchangedLocus
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedOpenPropagation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarrierFrontierWeb
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.OrientedBadPointSelection
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalCurvatureJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderCovariantJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryMetricJetConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryMetricJetFormula
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointDensityMeasure
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Persistence.TimeSpan
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCorePuncturedFrontier

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

theorem scalar_le_of_threshold_points {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric ThreeModel M) (p : M) {ρ q K : ℝ} (hρ : 0 < ρ)
    (hp : metricScalarAt g p ≤ q)
    (hE : ∀ y ∈ riemannianBallOf g p ρ, metricScalarAt g y = q →
      ∀ z ∈ riemannianBallOf g y (2 * ρ), metricScalarAt g z ≤ K * q) :
    ∀ z ∈ riemannianBallOf g p ρ, metricScalarAt g z ≤ max q (K * q) := by
  intro z hz
  rcases le_or_gt (metricScalarAt g z) q with hzq | hzq
  · exact hzq.trans (le_max_left _ _)
  have hconn := (isPathConnected_riemannianBallOf g p hρ).isConnected.isPreconnected
  have hpmem : p ∈ riemannianBallOf g p ρ := by
    change riemannianEDistOf g p p < ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hρ
  have hcont : Continuous (fun x : M => metricScalarAt g x) := (metricScalar_smooth g).continuous
  obtain ⟨y, hy, hyq⟩ := hconn.intermediate_value hpmem hz hcont.continuousOn ⟨hp, hzq.le⟩
  have hzy : z ∈ riemannianBallOf g y (2 * ρ) := by
    change riemannianEDistOf g y z < ENNReal.ofReal (2 * ρ)
    have h1 : riemannianEDistOf g y p < ENNReal.ofReal ρ := by
      rw [riemannianEDistOf_comm]
      exact hy
    have h2 : riemannianEDistOf g p z < ENNReal.ofReal ρ := hz
    calc riemannianEDistOf g y z ≤ riemannianEDistOf g y p + riemannianEDistOf g p z :=
          riemannianEDistOf_triangle g y p z
      _ < ENNReal.ofReal ρ + ENNReal.ofReal ρ := ENNReal.add_lt_add h1 h2
      _ = ENNReal.ofReal (2 * ρ) := by rw [two_mul, ENNReal.ofReal_add hρ.le hρ.le]
  exact (hE y hy hyq z hzy).trans (le_max_right _ _)

theorem canonicalScale_of_small_radius {ρ : ℝ → ℝ} (hanti : AntitoneOn ρ (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 < ρ t) {K₁ T t r : ℝ} (hK₁ : 0 < K₁) (hT : 0 < T)
    (ht0 : 0 ≤ t) (htT : t ≤ T) (hr : 0 < r)
    (hrt : r ≤ (Real.sqrt (K₁ / T) * ρ T) * Real.sqrt t) :
    (ρ t ^ 2)⁻¹ ≤ K₁ * (r ^ 2)⁻¹ := by
  have hρt : 0 < ρ t := hpos t ht0
  have hρT : 0 < ρ T := hpos T hT.le
  have hmono : ρ T ≤ ρ t := hanti (mem_Ici.2 ht0) (mem_Ici.2 hT.le) htT
  have hKT : 0 ≤ K₁ / T := div_nonneg hK₁.le hT.le
  have hsq : r ^ 2 ≤ (K₁ / T) * ρ T ^ 2 * t := by
    have h := pow_le_pow_left₀ hr.le hrt 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hKT, Real.sq_sqrt ht0] at h
    exact h
  have hstep : (K₁ / T) * ρ T ^ 2 * t ≤ K₁ * ρ t ^ 2 := by
    have htT' : t / T ≤ 1 := (div_le_one hT).2 htT
    have hρsq : ρ T ^ 2 ≤ ρ t ^ 2 := pow_le_pow_left₀ hρT.le hmono 2
    have hexp : (K₁ / T) * ρ T ^ 2 * t = K₁ * ρ T ^ 2 * (t / T) := by
      field_simp
    rw [hexp]
    have htT0 : 0 ≤ t / T := div_nonneg ht0 hT.le
    calc K₁ * ρ T ^ 2 * (t / T) ≤ K₁ * ρ T ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left htT' (by positivity)
      _ = K₁ * ρ T ^ 2 := mul_one _
      _ ≤ K₁ * ρ t ^ 2 := mul_le_mul_of_nonneg_left hρsq hK₁.le
  have hfin : r ^ 2 ≤ K₁ * ρ t ^ 2 := hsq.trans hstep
  rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ (pow_pos hρt 2) (pow_pos hr 2)]
  linarith

end DifferentialGeometry.RicciFlow.LongTime
