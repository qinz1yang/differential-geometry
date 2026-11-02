import DifferentialGeometry.Analysis.Calculus.Compactness.Interval
import DifferentialGeometry.Analysis.Elliptic.Coefficients
import DifferentialGeometry.Analysis.Elliptic.MetricDensity
import DifferentialGeometry.Analysis.Elliptic.MetricExtension.ClosedCellDensity
import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior.EffectiveSourceRegularity
import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity.LeibnizCoefficients
import DifferentialGeometry.Analysis.Integration.Integral.CompactSupportParametric
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.LinearChangeOfVariables
import DifferentialGeometry.Analysis.Schauder.Holder.Composition
import DifferentialGeometry.Analysis.Sobolev.Chart.Regularity
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakPartialSource
import DifferentialGeometry.Analysis.Sobolev.Solutions.SobolevToCinftyRep
import DifferentialGeometry.Analysis.Spectral.CurvatureOperatorSpectrum
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.SmoothStrongPair
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.StrongSpectral
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.GalerkinPairing
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricPerturbation.Family.SmallC0
import DifferentialGeometry.Geometry.Bundle.LocalFramePullback
import DifferentialGeometry.Geometry.Bundle.PartialMfderiv.Composition
import DifferentialGeometry.Geometry.Boundary.ProductHalfSpace
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.CenteredJetBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Compact
import DifferentialGeometry.Geometry.Comparison.Distance.LocalSegmentSmoothness
import DifferentialGeometry.Geometry.Connection.Laplacian.PullbackHom
import DifferentialGeometry.Geometry.Connection.ModelNorm
import DifferentialGeometry.Geometry.Curvature.UniversalCover
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PullbackConnectionBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TimeContinuity.CoordinateJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.AncientRankOne
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.LaplacianBoundScaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorKernel
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.FullyPulledDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ObservedComparisonRecord
import DifferentialGeometry.Analysis.Calculus.CalculusBackground
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaModelCurvatureWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ScalarLaplacianJet
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersNeckEndScale
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointBufferedCanonical
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelTheorem
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabClosedMetricEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseCrossingSeparation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessNormContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientConnectionContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplittingNullPlane
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ChartConvergence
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
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Span
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.FlowBall.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Local
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.ProductLine
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.InitialTerminalRegionFrontier
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FixedRegionMargin
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CappingCover
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Geometry.Euclidean.Inversion.Calculus
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import Mathlib.Order.Interval.Set.IsoIoo
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCarrierCoreCapCoverFrontier
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PuncturedCoreComponent
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildSimplicityFrontierReduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabExistence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctEventModelConstruction
import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassReduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MiddleSphereSliceSmoothEmbedding
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalConnectedCore
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalSmoothSphericalRegion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Energy.CutoffDivergence
import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegment
import DifferentialGeometry.Geometry.Geodesic.Minimizing.TriangleEquality
import DifferentialGeometry.Geometry.Measure.Area.WeakBoundaryCompetitors
import DifferentialGeometry.Geometry.Metric.Comparison.PathLength
import DifferentialGeometry.Geometry.Metric.Conformal.Connection
import DifferentialGeometry.Geometry.Metric.Conformal.Operators
import DifferentialGeometry.Geometry.Metric.Distance.LocalPullCompactness
import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceFormGroup
import DifferentialGeometry.Geometry.Metric.Sphere.TwoDimensionalQuotient
import DifferentialGeometry.Geometry.Neck.Chart
import DifferentialGeometry.Geometry.Neck.Naturality
import DifferentialGeometry.Geometry.Neck.Recentering
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Inequality
import DifferentialGeometry.Analysis.LinearAlgebra.Orientation
import DifferentialGeometry.Topology.Compactness.ProductChartBand
import DifferentialGeometry.Topology.Covering.EmbeddedLift
import DifferentialGeometry.Topology.Homology.RayComplementCoverEvaluation
import DifferentialGeometry.Topology.LoopSpace.FamilySphere
import DifferentialGeometry.Topology.LoopSpace.RegularBounds
import DifferentialGeometry.Topology.LoopSpace.RegularTopology
import DifferentialGeometry.Topology.Manifold.AffineBallTransport
import DifferentialGeometry.Topology.Manifold.BallChartModelIsotopy
import DifferentialGeometry.Topology.Manifold.BallChartStraightening
import DifferentialGeometry.Topology.Manifold.Orientation.SurfaceFrame
import DifferentialGeometry.Topology.Manifold.RelativeCollar
import DifferentialGeometry.Topology.Manifold.SmoothInterval
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition
import DifferentialGeometry.Topology.Morse.HalfSpaceModel
import DifferentialGeometry.Topology.VanKampen.BoundaryCollarOrientation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedOpenPropagation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.OrientedBadPointSelection
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryMetricJetConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryMetricJetFormula
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointDensityMeasure
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Persistence.TimeSpan
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCorePuncturedFrontier

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology (SmoothTwoSidedCollar symmetricOpenInterval)
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Surgery.Contract
universe u
variable {D : OneStepIncoming.{u}} {W : SmoothSphericalRegion D.stage} {ε : ℝ}

noncomputable def TerminalNeckFrontier.ofSmoothRegion
    (F : ∀ b : W.Boundary, ∃ chart : DifferentialGeometry.Geometry.Neck.cylindricalChart
        ThreeModel (M := D.slab.terminalRegularOpen),
        ∃ level : ℝ, level ∈ Icc (-4 : ℝ) 4 ∧
        (∀ y t, t ∈ Icc (-101 : ℝ) 101 → (y, t) ∈ chart.domain) ∧
        (∀ y, ∃ hy : (y, level) ∈ chart.domain,
          (chart.chart ⟨(y, level), hy⟩ : D.slab.terminalRegularOpen).1 =
            (W.sphere b y).1) ∧
        ∃ η : ℝ, η < ε ∧ chart.metricCloseOn D.terminal.metric η
          {z : chart.domain | (z.1.2 : ℝ) ∈ Icc (-101 : ℝ) 101} ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∃ c : SmoothTwoSidedCollar (𝓡 2) ThreeModel
          (fun y : Sphere 2 => (W.sphere b y).1),
            (∀ p : Sphere 2 × symmetricOpenInterval c.radius,
              ∃ hp : (p.1, level + σ * (p.2 : ℝ)) ∈ chart.domain,
                c.toFun p =
                  (chart.chart ⟨(p.1, level + σ * (p.2 : ℝ)), hp⟩ :
                    D.slab.terminalRegularOpen).1) ∧
            (∀ p : Sphere 2 × symmetricOpenInterval c.radius,
              c.toFun p ∈ W.region ↔ (p.2 : ℝ) ≤ 0)) :
    TerminalNeckFrontier D W ε := by
  classical
  letI := W.finiteBoundary
  choose chart hchart using F
  choose level hlevel using hchart
  let eta_b : W.Boundary → ℝ := fun b =>
    Classical.choose ((hlevel b).2.2.2)
  have heta_b : ∀ b, eta_b b < ε := fun b =>
    (Classical.choose_spec ((hlevel b).2.2.2)).1
  let s : Finset W.Boundary := Finset.univ
  let η : ℝ := if hs : s.Nonempty then s.sup' hs eta_b else ε - 1
  have hη : η < ε := by
    by_cases hs : s.Nonempty
    · simp only [η, dite_eq_left hs]
      exact (Finset.sup'_lt_iff hs).2 (fun b _ => heta_b b)
    · simp only [η, dite_eq_right hs]
      linarith
  have hηle (b : W.Boundary) : eta_b b ≤ η := by
    by_cases hs : s.Nonempty
    · simp only [η, dite_eq_left hs]
      exact Finset.le_sup' eta_b (Finset.mem_univ b)
    · have hb : b ∈ s := by simp [s]
      exact (hs ⟨b, hb⟩).elim
  have hlevel_mem : ∀ b, level b ∈ Icc (-4 : ℝ) 4 := fun b => (hlevel b).1
  have hdomain : ∀ b (y : Sphere 2) t, t ∈ Icc (-101 : ℝ) 101 →
      (y, t) ∈ (chart b).domain := fun b y t ht => (hlevel b).2.1 y t ht
  have hboundary : ∀ b (y : Sphere 2), ∀ hy : (y, level b) ∈ (chart b).domain,
      ((chart b).chart ⟨(y, level b), hy⟩ : D.slab.terminalRegularOpen).1 =
        (W.sphere b y).1 := by
    intro b y hy
    obtain ⟨hy', h⟩ := (hlevel b).2.2.1 y
    have heq : (⟨(y, level b), hy⟩ : (chart b).domain) =
        ⟨(y, level b), hy'⟩ := Subtype.ext (by rfl)
    rw [heq]
    exact h
  have hmetric : ∀ b,
      (chart b).metricCloseOn D.terminal.metric η
        {z : (chart b).domain | (z.1.2 : ℝ) ∈ Icc (-101 : ℝ) 101} := by
    intro b x hx k hk
    exact le_trans
      ((Classical.choose_spec ((hlevel b).2.2.2)).2.1 x hx k hk)
      (hηle b)
  have htail : ∀ b, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∃ c : SmoothTwoSidedCollar (𝓡 2) ThreeModel
        (fun y : Sphere 2 => (W.sphere b y).1),
        (∀ p : Sphere 2 × symmetricOpenInterval c.radius,
          ∃ hp : (p.1, level b + σ * (p.2 : ℝ)) ∈ (chart b).domain,
            c.toFun p =
              ((chart b).chart ⟨(p.1, level b + σ * (p.2 : ℝ)), hp⟩ :
                D.slab.terminalRegularOpen).1) ∧
        (∀ p : Sphere 2 × symmetricOpenInterval c.radius,
        c.toFun p ∈ W.region ↔ (p.2 : ℝ) ≤ 0) := fun b =>
    (Classical.choose_spec ((hlevel b).2.2.2)).2.2
  choose collarSign hsign htail using htail
  choose collar hcollar using htail
  have hcollar_chart : ∀ b (p : Sphere 2 × symmetricOpenInterval (collar b).radius),
      ∃ hp : (p.1, level b + collarSign b * (p.2 : ℝ)) ∈ (chart b).domain,
        (collar b).toFun p =
          ((chart b).chart ⟨(p.1, level b + collarSign b * (p.2 : ℝ)), hp⟩ :
            D.slab.terminalRegularOpen).1 := by
    intro b p
    exact (hcollar b).1 p
  have hcollar_region : ∀ b (p : Sphere 2 × symmetricOpenInterval (collar b).radius),
      (collar b).toFun p ∈ W.region ↔ (p.2 : ℝ) ≤ 0 :=
    fun b => (hcollar b).2
  exact {
    chart := chart
    level := level
    level_mem := hlevel_mem
    chart_domain := hdomain
    boundary_eq := hboundary
    metric_close := ⟨η, hη, hmetric⟩
    collar := collar
    collarSign := collarSign
    collar_sign_unit := hsign
    collar_chart := hcollar_chart
    collar_region := hcollar_region }

noncomputable def TerminalNeckFrontier.ofUniformSmoothRegionData
    (F : ∃ η : ℝ, η < ε ∧
      ∀ b : W.Boundary, ∃ chart : DifferentialGeometry.Geometry.Neck.cylindricalChart
        ThreeModel (M := D.slab.terminalRegularOpen),
        ∃ level : ℝ, level ∈ Icc (-4 : ℝ) 4 ∧
        (∀ y t, t ∈ Icc (-101 : ℝ) 101 → (y, t) ∈ chart.domain) ∧
        (∀ y, ∃ hy : (y, level) ∈ chart.domain,
          (chart.chart ⟨(y, level), hy⟩ : D.slab.terminalRegularOpen).1 =
            (W.sphere b y).1) ∧
        chart.metricCloseOn D.terminal.metric η
          {z : chart.domain | (z.1.2 : ℝ) ∈ Icc (-101 : ℝ) 101} ∧
        ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
          ∃ c : SmoothTwoSidedCollar (𝓡 2) ThreeModel
            (fun y : Sphere 2 => (W.sphere b y).1),
            (∀ p : Sphere 2 × symmetricOpenInterval c.radius,
              ∃ hp : (p.1, level + σ * (p.2 : ℝ)) ∈ chart.domain,
                c.toFun p =
                  (chart.chart ⟨(p.1, level + σ * (p.2 : ℝ)), hp⟩ :
                    D.slab.terminalRegularOpen).1) ∧
            (∀ p : Sphere 2 × symmetricOpenInterval c.radius,
              c.toFun p ∈ W.region ↔ (p.2 : ℝ) ≤ 0)) :
    TerminalNeckFrontier D W ε := by
  classical
  let η := Classical.choose F
  have hF := Classical.choose_spec F
  have hη : η < ε := hF.1
  have hFb := hF.2
  choose chart hchart using hFb
  choose level hlevel using hchart
  apply TerminalNeckFrontier.ofSmoothRegion
  intro b
  refine ⟨chart b, level b, (hlevel b).1, (hlevel b).2.1, (hlevel b).2.2.1, ?_⟩
  exact ⟨η, hη, (hlevel b).2.2.2.1, (hlevel b).2.2.2.2⟩

end DifferentialGeometry.RicciFlow.Surgery.Contract
