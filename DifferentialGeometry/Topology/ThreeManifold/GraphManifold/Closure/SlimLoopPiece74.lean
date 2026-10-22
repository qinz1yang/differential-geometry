import Mathlib
import DifferentialGeometry.Analysis.Calculus.Compactness.Interval
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.Smooth
import DifferentialGeometry.Analysis.Elliptic.MetricDensity
import DifferentialGeometry.Analysis.Elliptic.MetricExtension.ClosedCellDensity
import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.NirenbergInterior.EffectiveSourceRegularity
import DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity.LeibnizCoefficients
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.LinearChangeOfVariables
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.ClassicalEquation
import DifferentialGeometry.Analysis.Sobolev.Chart.Regularity
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakPartialSource
import DifferentialGeometry.Analysis.Sobolev.Solutions.SobolevToCinftyRep
import DifferentialGeometry.Analysis.Spectral.CurvatureOperatorSpectrum
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.SmoothStrongPair
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.StrongSpectral
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.Scalar.GalerkinPairing
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricPerturbation.Family.SmallC0
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Separable
import DifferentialGeometry.Bundle.LocalFramePullback
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.QuadraticBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.NormalCoordinates.Metric.CenteredJetBounds
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Compact
import DifferentialGeometry.Geometry.Comparison.Distance.LocalSegmentSmoothness
import DifferentialGeometry.Geometry.Connection.Laplacian.PullbackHom
import DifferentialGeometry.Geometry.Connection.ModelNorm
import DifferentialGeometry.Geometry.Curvature.UniversalCover
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PullbackConnectionBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.Endpoint.CoordinateJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.AncientRankOne
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.LaplacianBoundScaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorKernel
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.FullyPulledDerivative
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductCurveShortTime
import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Width.CalculusBackground
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedOpenPropagation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CoOrientedNeckChainReflection
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarrierFrontierWeb
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersNeckEndScale
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointBufferedCanonical
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.OrientedBadPointSelection
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabClosedMetricEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessComparisonTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialFiniteCapFrontier
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalScalarAncientLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseCrossingSeparation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedModelRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WitnessNormContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientConnectionContinuity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientSplittingNullPlane
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CovariantTensorConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.HarnackSelectedInjectivity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalAncientFlowCompactnessLowDimension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryMetricJetConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryMetricJetFormula
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PointedZeroComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointDensityMeasure
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointHamiltonJacobiAE
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedCostDistanceSlope
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.SpatialNeckBusemannDiameter
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.ChartPartition.Minimality.TwoPieces
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Index.JacobiMinimality
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Persistence.TimeSpan
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardFirstTimeJet
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Local
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LocalPullbackCurvature
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.ExtinctionCriterion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.EndNeckContractReduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.PositiveComponentSpaceForm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Jacobian.LocalRepresentation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.EndChart
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricConclusions
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCorePuncturedFrontier
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildSimplicityFrontierReduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutCoreHalfSpaceModel
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FundamentalClassReduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryContinuation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryMetricEventMetricAlignment
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MarkedReconstruction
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
import DifferentialGeometry.Geometry.Metric.Sphere.TwoDimensionalQuotient
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.FirstVariation
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Reparametrization.ConductivityStream
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.Reparametrization.RegularizedMetric
import DifferentialGeometry.Topology.Compactness.ProductChartBand
import DifferentialGeometry.Topology.Covering.EmbeddedLift
import DifferentialGeometry.Topology.Homology.RayComplementCoverEvaluation
import DifferentialGeometry.Topology.LoopSpace.FamilySphere
import DifferentialGeometry.Topology.LoopSpace.RegularBounds
import DifferentialGeometry.Topology.LoopSpace.RegularTopology
import DifferentialGeometry.Topology.Manifold.ClosedBallInducedBoundaryOrientation
import DifferentialGeometry.Topology.Manifold.Orientation.SurfaceFrame
import DifferentialGeometry.Topology.Manifold.PositiveCylinderAnnulus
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
import DifferentialGeometry.Topology.PiecewiseLinear.Section33Approximation
import DifferentialGeometry.Topology.PiecewiseLinear.Section34BandForbiddenBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.Section34CollaredFillingIntersection
import DifferentialGeometry.Topology.PiecewiseLinear.Section34CollaredSheetAnnuliActual
import DifferentialGeometry.Topology.PiecewiseLinear.Section34CrossingCircleCells
import DifferentialGeometry.Topology.PiecewiseLinear.Section34CrossingCircleCore
import DifferentialGeometry.Topology.PiecewiseLinear.Section34CrossingCircleLinks
import DifferentialGeometry.Topology.PiecewiseLinear.Section34CrossingCircleSides
import DifferentialGeometry.Topology.PiecewiseLinear.Section34CylindricalStripCrosscuts
import DifferentialGeometry.Topology.PiecewiseLinear.Section34FillingFaceAnnuli
import DifferentialGeometry.Topology.PiecewiseLinear.Section34LocalResidualCells
import DifferentialGeometry.Topology.PiecewiseLinear.Section34NullMeridianReturningDisk
import DifferentialGeometry.Topology.PiecewiseLinear.Section34PiercingConfiguration
import DifferentialGeometry.Topology.PiecewiseLinear.Section34PiercingDiskMotion
import DifferentialGeometry.Topology.PiecewiseLinear.Section34SeamAnnulusExtensionChart
import DifferentialGeometry.Topology.PiecewiseLinear.Section34SeamBaseArcs
import DifferentialGeometry.Topology.PiecewiseLinear.Section34SeamCoordinateAlignment
import DifferentialGeometry.Topology.PiecewiseLinear.Section34SecondMotionCarriers
import DifferentialGeometry.Topology.PiecewiseLinear.Section34SmallRegularNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.Section34SphereDiskCancellation
import DifferentialGeometry.Topology.PiecewiseLinear.Section34ThreeCrossingModel
import DifferentialGeometry.Topology.PiecewiseLinear.SimplexSlabDeletion
import DifferentialGeometry.Topology.PiecewiseLinear.Smoothing
import DifferentialGeometry.Topology.PiecewiseLinear.TransitionSubdivisionOnOverlap
import DifferentialGeometry.Topology.PiecewiseLinear.VertexSectionRegularity
import DifferentialGeometry.Topology.ThreeManifold.CutCapCollaredQuotientGluing
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyCertificateParts
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblySeams
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblySublevelPieces
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblySublevelPiecesApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.EmbeddedPieces
import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Transport
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreAmbientSmooth
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapNeckManifold
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCutCapGeometry
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FullRetainedUnchangedLocus

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {W : CompactCarrier.{0}} (O : Set W.Carrier)

open Classical in
def clopenFn74 (x : W.Carrier) : ℝ :=
  if x ∈ O then -1 else 1

theorem clopenFn74_of_mem {x : W.Carrier} (hx : x ∈ O) : clopenFn74 O x = -1 :=
  by simp [clopenFn74, hx]

theorem clopenFn74_of_not_mem {x : W.Carrier} (hx : x ∉ O) : clopenFn74 O x = 1 :=
  by simp [clopenFn74, hx]

theorem clopenFn74_le_zero_iff {O : Set W.Carrier} {x : W.Carrier} :
    clopenFn74 O x ≤ 0 ↔ x ∈ O := by
  by_cases hx : x ∈ O
  · rw [clopenFn74_of_mem O hx]
    exact iff_of_true (by norm_num) hx
  · rw [clopenFn74_of_not_mem O hx]
    exact iff_of_false (by norm_num) hx

variable {O}

theorem clopenFn74_smooth (hO : IsClopen O) : ContMDiff W.model 𝓘(ℝ, ℝ) ∞ (clopenFn74 O) := by
  intro x
  by_cases hx : x ∈ O
  · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hO.isOpen.mem_nhds hx] with y hy
    exact clopenFn74_of_mem O hy
  · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hO.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact clopenFn74_of_not_mem O hy

theorem clopenFn74_ne_zero (x : W.Carrier) : clopenFn74 O x ≠ 0 := by
  by_cases hx : x ∈ O
  · rw [clopenFn74_of_mem O hx]
    norm_num
  · rw [clopenFn74_of_not_mem O hx]
    norm_num

theorem clopenFn74_reg (x : W.Carrier) (hx : clopenFn74 O x = 0) :
    mfderiv W.model 𝓘(ℝ, ℝ) (clopenFn74 O) x ≠ 0 :=
  (clopenFn74_ne_zero x hx).elim

theorem clopenFn74_int (x : W.Carrier) (hx : clopenFn74 O x = 0) : x ∈ W.interior :=
  (clopenFn74_ne_zero x hx).elim

def clopenIdx74 {x₀ : W.Carrier} (hx₀ : x₀ ∈ O) :
    ConnectedComponents {x : W.Carrier // clopenFn74 O x ≤ 0} :=
  ConnectedComponents.mk ⟨x₀, (clopenFn74_le_zero_iff).2 hx₀⟩

def clopenPiece74 (hO : IsClopen O) {x₀ : W.Carrier} (hx₀ : x₀ ∈ O) : PieceEmbedding W :=
  carrierSublevelPiece W (clopenFn74 O) 0 (clopenFn74_smooth hO) clopenFn74_reg clopenFn74_int
    (clopenIdx74 hx₀)

theorem range_clopenPiece74 (hO : IsClopen O) (hc : IsPreconnected O) {x₀ : W.Carrier}
    (hx₀ : x₀ ∈ O) : range (clopenPiece74 hO hx₀).map = O := by
  rw [clopenPiece74, range_carrierSublevelPiece]
  have hmem : x₀ ∈ {x : W.Carrier | clopenFn74 O x ≤ 0} := (clopenFn74_le_zero_iff).2 hx₀
  have h1 := connectedComponentIn_eq_image hmem
  have h2 : connectedComponentIn {x : W.Carrier | clopenFn74 O x ≤ 0} x₀ = O := by
    have hset : {x : W.Carrier | clopenFn74 O x ≤ 0} = O :=
      Set.ext fun x => clopenFn74_le_zero_iff
    have key : ∀ S : Set W.Carrier, S = O → x₀ ∈ S → connectedComponentIn S x₀ = O := by
      rintro S rfl hxS
      exact hc.connectedComponentIn hxS
    exact key _ hset hmem
  have h3 : ConnectedComponents.mk ⁻¹' {clopenIdx74 hx₀} =
      connectedComponent (⟨x₀, hmem⟩ : {x : W.Carrier // clopenFn74 O x ≤ 0}) :=
    connectedComponents_preimage_singleton
  rw [h3]
  exact h1.symm.trans h2

theorem map_mem_clopenPiece74 (hO : IsClopen O) {x₀ : W.Carrier} (hx₀ : x₀ ∈ O)
    (q : (clopenPiece74 hO hx₀).Piece) : (clopenPiece74 hO hx₀).map q ∈ O :=
  (clopenFn74_le_zero_iff).1 q.1.2

theorem clopenPiece74_localDiffeo (hO : IsClopen O) {x₀ : W.Carrier} (hx₀ : x₀ ∈ O)
    (q : (clopenPiece74 hO hx₀).Piece) :
    IsLocalDiffeomorphAt (𝓡∂ 3) W.model ∞ (clopenPiece74 hO hx₀).map q :=
  carrierSublevelPiece_isLocalDiffeomorphAt W (clopenFn74 O) 0 (clopenFn74_smooth hO)
    clopenFn74_reg clopenFn74_int (clopenIdx74 hx₀) q (by
      have h := clopenFn74_of_mem O (map_mem_clopenPiece74 hO hx₀ q)
      change clopenFn74 O ((clopenPiece74 hO hx₀).map q) < 0
      rw [h]
      norm_num)

theorem clopenPiece74_boundary_empty (hO : IsClopen O) (hint : O ⊆ W.interior)
    {x₀ : W.Carrier} (hx₀ : x₀ ∈ O) :
    (𝓡∂ 3).boundary (clopenPiece74 hO hx₀).Piece = ∅ := by
  refine eq_empty_of_forall_notMem fun q hq => ?_
  rcases (carrierSublevelPiece_isBoundaryPoint_iff (i := clopenIdx74 hx₀)).1 hq with hb | hz
  · exact ((W.model.isInteriorPoint_iff_not_isBoundaryPoint _).mp
      (hint (map_mem_clopenPiece74 hO hx₀ q))) hb
  · exact clopenFn74_ne_zero _ hz

theorem contMDiff_of_comp_localDiffeo74 {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] (P : PieceEmbedding W) {g : N → P.Piece} (hg : Continuous g)
    (hP : ∀ q, IsLocalDiffeomorphAt (𝓡∂ 3) W.model ∞ P.map q)
    (hgs : ContMDiff J W.model ∞ (P.map ∘ g)) : ContMDiff J (𝓡∂ 3) ∞ g := by
  intro z
  have hl := hP (g z)
  have h1 : ContMDiffAt J (𝓡∂ 3) ∞ (hl.localInverse ∘ (P.map ∘ g)) z :=
    ContMDiffAt.comp z (hl.contMDiffAt_localInverse) (hgs z)
  refine h1.congr_of_eventuallyEq ?_
  have h2 := hl.localInverse_eventuallyEq_left
  filter_upwards [hg.continuousAt.eventually h2] with y hy
  exact hy.symm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
