import Mathlib
import DifferentialGeometry.Analysis.Calculus.Compactness.Interval
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.Smooth
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.LinearChangeOfVariables
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.ClassicalEquation
import DifferentialGeometry.Analysis.Sobolev.Chart.Regularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.SmoothStrongPair
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.StrongSpectral
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricPerturbation.Family.SmallC0
import DifferentialGeometry.Geometry.Bundle.LocalFramePullback
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.CenteredJetBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Compact
import DifferentialGeometry.Geometry.Comparison.Distance.LocalSegmentSmoothness
import DifferentialGeometry.Geometry.Curvature.UniversalCover
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PullbackConnectionBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TimeContinuity.CoordinateJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.AncientRankOne
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.LaplacianBoundScaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorKernel
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.FullyPulledDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductCurveShortTime
import DifferentialGeometry.Analysis.Calculus.CalculusBackground
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaModelCurvatureWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ScalarLaplacianJet
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersNeckEndScale
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointBufferedCanonical
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabClosedMetricEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseCrossingSeparation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessNormContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplittingNullPlane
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
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.JacobiMinimality
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Span
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.FlowBall.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Local
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.ExtinctionCriterion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.IndexForm.WindowChain
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.JacobiField.FamilyChain.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Jacobian.LocalRepresentation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FiniteStaticCapInclusion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricConclusions
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricSeam
import DifferentialGeometry.Topology.Manifold.Background
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BufferedMetricCutCapEvent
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
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingModelCoverage
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MiddleSphereSliceSmoothEmbedding
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapReparametrization
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreExtinctionTimeBound
import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegment
import DifferentialGeometry.Geometry.Measure.Area.WeakBoundaryCompetitors
import DifferentialGeometry.Geometry.Metric.Comparison.PathLength
import DifferentialGeometry.Geometry.Metric.Conformal.Connection
import DifferentialGeometry.Geometry.Metric.Conformal.Operators
import DifferentialGeometry.Geometry.Metric.Sphere.TwoDimensionalQuotient
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.FirstVariation
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Reparametrization.ConductivityStream
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Reparametrization.RegularizedMetric
import DifferentialGeometry.Geometry.Neck.Naturality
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
import DifferentialGeometry.Topology.Manifold.Interval.TangentLift
import DifferentialGeometry.Topology.Manifold.Orientation.SurfaceFrame
import DifferentialGeometry.Topology.Manifold.RelativeCollar
import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingInterior
import DifferentialGeometry.Topology.Morse.HalfSpaceModel
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreAmbientSmooth
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapNeckManifold
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCutCapGeometry
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FullRetainedUnchangedLocus
import DifferentialGeometry.Topology.VanKampen.BoundaryCollarOrientation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedOpenPropagation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryMetricJetConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryMetricJetFormula
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointDensityMeasure
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Persistence.TimeSpan
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCorePuncturedFrontier

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

section Along

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ThreeSpace X]
  [IsManifold ThreeModel ∞ X] {n : WithTop ℕ∞} {α : ℝ → X} {t₀ : ℝ}

private theorem coord_eq_clm {t : ℝ}
    (ht : α t ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)).baseSet)
    (w : TangentSpace ThreeModel (α t)) :
    (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)
        (TotalSpace.mk' ThreeSpace (α t) w)).2 =
      (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)).continuousLinearMapAt ℝ
        (α t) w := by
  rw [(trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)).continuousLinearMapAt_apply
    (R := ℝ), (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)).coe_linearMapAt_of_mem
    ht]

private theorem eventually_baseSet (hα : ContinuousAt α t₀) : ∀ᶠ t in 𝓝 t₀,
    α t ∈ (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)).baseSet :=
  hα.preimage_mem_nhds
    ((trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)))

theorem contMDiffAt_totalSpace_add {V W : ∀ t, TangentSpace ThreeModel (α t)}
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) ThreeModel.tangent n
      (fun t => (TotalSpace.mk' ThreeSpace (α t) (V t) : TangentBundle ThreeModel X)) t₀)
    (hW : ContMDiffAt 𝓘(ℝ, ℝ) ThreeModel.tangent n
      (fun t => (TotalSpace.mk' ThreeSpace (α t) (W t) : TangentBundle ThreeModel X)) t₀) :
    ContMDiffAt 𝓘(ℝ, ℝ) ThreeModel.tangent n
      (fun t => (TotalSpace.mk' ThreeSpace (α t) (V t + W t) : TangentBundle ThreeModel X))
      t₀ := by
  rw [Bundle.contMDiffAt_totalSpace] at hV hW ⊢
  refine ⟨hV.1, (hV.2.add hW.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [eventually_baseSet hV.1.continuousAt] with t ht
  change (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)
    (TotalSpace.mk' ThreeSpace (α t) (V t + W t))).2 =
    (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)
      (TotalSpace.mk' ThreeSpace (α t) (V t))).2 +
    (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)
      (TotalSpace.mk' ThreeSpace (α t) (W t))).2
  rw [coord_eq_clm ht, coord_eq_clm ht, coord_eq_clm ht, map_add]

theorem contMDiffAt_totalSpace_smul {ρ : ℝ → ℝ} {V : ∀ t, TangentSpace ThreeModel (α t)}
    (hρ : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n ρ t₀)
    (hV : ContMDiffAt 𝓘(ℝ, ℝ) ThreeModel.tangent n
      (fun t => (TotalSpace.mk' ThreeSpace (α t) (V t) : TangentBundle ThreeModel X)) t₀) :
    ContMDiffAt 𝓘(ℝ, ℝ) ThreeModel.tangent n
      (fun t => (TotalSpace.mk' ThreeSpace (α t) (ρ t • V t) : TangentBundle ThreeModel X))
      t₀ := by
  rw [Bundle.contMDiffAt_totalSpace] at hV ⊢
  refine ⟨hV.1, (hρ.smul hV.2).congr_of_eventuallyEq ?_⟩
  filter_upwards [eventually_baseSet hV.1.continuousAt] with t ht
  change (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)
    (TotalSpace.mk' ThreeSpace (α t) (ρ t • V t))).2 =
    ρ t • (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)
      (TotalSpace.mk' ThreeSpace (α t) (V t))).2
  rw [coord_eq_clm ht, coord_eq_clm ht, map_smul]

theorem contMDiffAt_totalSpace_zero (hα : ContMDiffAt 𝓘(ℝ, ℝ) ThreeModel n α t₀) :
    ContMDiffAt 𝓘(ℝ, ℝ) ThreeModel.tangent n
      (fun t => (TotalSpace.mk' ThreeSpace (α t) (0 : TangentSpace ThreeModel (α t)) :
        TangentBundle ThreeModel X)) t₀ := by
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hα, (contMDiffAt_const (c := (0 : ThreeSpace))).congr_of_eventuallyEq ?_⟩
  filter_upwards [eventually_baseSet hα.continuousAt] with t ht
  change (trivializationAt ThreeSpace (TangentSpace ThreeModel) (α t₀)
    (TotalSpace.mk' ThreeSpace (α t) (0 : TangentSpace ThreeModel (α t)))).2 = 0
  rw [coord_eq_clm ht, map_zero]

end Along

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
