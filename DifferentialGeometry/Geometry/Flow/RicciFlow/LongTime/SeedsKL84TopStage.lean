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
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.QuadraticBounds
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
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedsKL84SlabBarrierIco
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedsKL84Sub86Doubling_O16
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaModelCurvatureWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ScalarLaplacianJet
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CoOrientedNeckChainReflection
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.EndChartTipSideDiameter
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersRadialNesting
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarriersNeckEndScale
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointBufferedCanonical
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SlabClosedMetricEquation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitnessComparisonTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialFiniteCapFrontier
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalScalarAncientLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseCrossingSeparation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.WindowedModelRestriction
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
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardFirstTimeJet
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Local
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LocalPullbackCurvature
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.ExtinctionCriterion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.EndNeckContractReduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.PositiveComponentSpaceForm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Jacobian.LocalRepresentation
import DifferentialGeometry.Geometry.Metric.EndChart
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricConclusions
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
import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegment
import DifferentialGeometry.Geometry.Measure.Area.WeakBoundaryCompetitors
import DifferentialGeometry.Geometry.Metric.Comparison.PathLength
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
import DifferentialGeometry.Topology.PiecewiseLinear.TubeApproximation
import DifferentialGeometry.Topology.PiecewiseLinear.BandForbiddenBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.CollaredFillingIntersection
import DifferentialGeometry.Topology.PiecewiseLinear.Section34CollaredSheetAnnuliActual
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
import DifferentialGeometry.Topology.ThreeManifold.CutCapCollaredQuotientGluing
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.CutCoreAmbientSmooth
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCapNeckManifold
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FiniteCutCapGeometry
import DifferentialGeometry.Topology.ThreeManifold.Surgery.FiniteCap.FullRetainedUnchangedLocus
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ClosedOpenPropagation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornBarrierFrontierWeb
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryMetricJetConvergence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.OrdinaryMetricJetFormula
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.PoleEndpointDensityMeasure
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Persistence.TimeSpan
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildCorePuncturedFrontier
import DifferentialGeometry.Geometry.Metric.SolutionBasic
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
  DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem barrier_from_top {f θ : ℝ → ℝ} {a b M β C : ℝ} (hab : a ≤ b) (hC : 0 < C)
    (hβ : 0 < β) (hβM : β * M < 1) (hcont : ContinuousOn f (Icc a b))
    (hdiff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ f t)
    (hP2 : ∀ t ∈ Ioo a b, θ t < f t → |derivWithin f (Iic t) t| ≤ C * f t ^ 2)
    (hθ : ∀ t ∈ Ioo a b, θ t ≤ M) (hden : 0 < β - 2 * C * (b - a)) (hb : f b < β⁻¹) :
    ∀ t ∈ Icc a b, f t ≤ (β - 2 * C * (b - t))⁻¹ := by
  intro t ht
  by_cases htb : t = b
  · rw [htb]; simpa using hb.le
  have htb' : t < b := lt_of_le_of_ne ht.2 htb
  have hab' : a < b := lt_of_le_of_lt ht.1 htb'
  have hmem : Icc a b ∈ 𝓝[<] b := Icc_mem_nhdsLT hab'
  have hT : Tendsto f (𝓝[<] b) (𝓝 (f b)) :=
    ((hcont b ⟨hab, le_rfl⟩).tendsto).mono_left (nhdsWithin_le_of_mem hmem)
  obtain ⟨b', hb1, hb2⟩ := ((hT.eventually (gt_mem_nhds hb)).and (Ioo_mem_nhdsLT htb')).exists
  have hb'b : b' < b := hb2.2
  have hden' : 0 < β - 2 * C * (0 + (b' - a)) := by
    have : 2 * C * (0 + (b' - a)) ≤ 2 * C * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hbar := backward_barrier (f := f) (c := a) (b := b') (M := M) (C := C) (β := β) (σ0 := 0)
    hC hβ hβM le_rfl hden'
    (hcont.mono (Icc_subset_Icc_right hb'b.le))
    (fun s hs => (hdiff s ⟨hs.1, lt_of_le_of_lt hs.2 hb'b⟩).differentiableWithinAt)
    (fun s hs hMs => hP2 s ⟨hs.1, lt_of_le_of_lt hs.2 hb'b⟩
      (lt_of_le_of_lt (hθ s ⟨hs.1, lt_of_le_of_lt hs.2 hb'b⟩) hMs))
    (by simpa using hb1.le)
  have h1 := hbar t ⟨ht.1, hb2.1.le⟩
  refine h1.trans ?_
  have hdent : 0 < β - 2 * C * (b - t) := by
    have : 2 * C * (b - t) ≤ 2 * C * (b - a) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity)
    linarith
  apply inv_anti₀ hdent
  have : 2 * C * (0 + (b' - t)) ≤ 2 * C * (b - t) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

theorem closed_scalar_continuousWithinAt {P : OrientedThreeStage.{u}} {a b : ℝ}
    (G : P.ClosedSlab a b) (y : P.Carrier) {c : ℝ} (hc : c ∈ Icc a b) :
    ContinuousWithinAt (fun v => G.flow.scalar v y) (Icc a b) c := by
  set φ := extChartAt ThreeModel y with hφ
  set W := interior φ.target with hWdef
  let F : ℝ × ThreeSpace → ℝ := fun z =>
    DifferentialGeometry.Tensor.Coordinates.scalarOnE (I := ThreeModel) y
      (metricScalarAt (G.flow.base.metric z.1)) z.2
  have hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ W) :=
    scalarOnE_contDiffOn_of_chartGramFamilySmoothWithinOn _ y
      (G.flow.chartGramFamilySmoothWithinOn_of_jointContMDiffOn G.smoothUpTo.jointContMDiffOn y)
  have hW : W = φ.target := (isOpen_extChartAt_target y).interior_eq
  have hya : (c, φ y) ∈ Icc a b ×ˢ W := ⟨hc, by rw [hW]; exact mem_extChartAt_target y⟩
  have hfun : (fun v => G.flow.scalar v y) = fun v => F (v, φ y) := by
    funext v
    exact (DifferentialGeometry.Tensor.Coordinates.scalarOnE_extChartAt y _
      (mem_extChartAt_source y)).symm
  rw [hfun]
  have hpair : ContinuousWithinAt (fun v : ℝ => (v, φ y)) (Icc a b) c :=
    continuousWithinAt_id.prodMk continuousWithinAt_const
  have hmaps : MapsTo (fun v : ℝ => (v, φ y)) (Icc a b) (Icc a b ×ˢ W) :=
    fun v hv => ⟨hv, by rw [hW]; exact mem_extChartAt_target y⟩
  exact ContinuousWithinAt.comp (g := F) (f := fun v : ℝ => (v, φ y))
    (hF.continuousOn.continuousWithinAt hya) hpair hmaps

theorem closed_hasDerivAt_scalar {P : OrientedThreeStage.{u}} {a b : ℝ}
    (G : P.ClosedSlab a b) {t : ℝ} (ht : t ∈ Ioo a b) (y : P.Carrier) :
    HasDerivAt (fun v => G.flow.scalar v y) (scalarEvolutionRate (G.flow.base.metric t) y) t := by
  have h := scalar_curvature_evolution G.flow G.equation ⟨t, ht⟩ y
  have hnhds : (RealTimeInterval.closed a b G.lt.le).carrier ∈ 𝓝 t :=
    mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
  refine (h.hasDerivAt hnhds).congr_deriv ?_
  rw [scalarEvolutionRate_def]
  simp only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt,
    SolutionOn.family_metric]
  rfl

theorem top_stage_barrier (H : ObservedHistory.{u}) {C M β a0 : ℝ} {θ : ℝ → ℝ}
    (hC : 0 < C) (hβ : 0 < β) (hβM : β * M < 1)
    (hP2e : ∀ (i : Fin H.eventCount) (y : (H.stage i.castSucc).Carrier),
      ∀ t ∈ Ioo (H.time i.castSucc) (H.time i.succ),
      θ t < (H.event i).incoming.flow.scalar t y →
      |derivWithin (fun v => (H.event i).incoming.flow.scalar v y) (Iic t) t| ≤
        C * (H.event i).incoming.flow.scalar t y ^ 2)
    (hP2f : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      ∀ (y : (H.stage (Fin.last H.eventCount)).Carrier),
      ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) H.horizon,
      θ t < (H.finalSlab h).flow.scalar t y →
      |derivWithin (fun v => (H.finalSlab h).flow.scalar v y) (Iic t) t| ≤
        C * (H.finalSlab h).flow.scalar t y ^ 2)
    (u : Icc (0 : ℝ) H.horizon) (hθ : ∀ t, a0 ≤ t → t ≤ (u : ℝ) → θ t ≤ M)
    (hreg : H.time (H.activeStage u) < (u : ℝ)) (ha0u : a0 ≤ (u : ℝ))
    (hden : 0 < β - 2 * C * ((u : ℝ) - a0))
    (y : (H.stage (H.activeStage u)).Carrier)
    (hy : metricScalarAt (H.stageMetric (H.activeStage u) u) y < β⁻¹) :
    ∀ t ∈ H.stageDomain (H.activeStage u), a0 ≤ t → t ≤ (u : ℝ) →
      metricScalarAt (H.stageMetric (H.activeStage u) t) y ≤ (β - 2 * C * ((u : ℝ) - t))⁻¹ := by
  have hdenc : ∀ c : ℝ, a0 ≤ c → 0 < β - 2 * C * ((u : ℝ) - c) := fun c hc => by
    have : 2 * C * ((u : ℝ) - c) ≤ 2 * C * ((u : ℝ) - a0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have gen : ∀ j : Fin (H.eventCount + 1), H.activeStage u = j → H.time j < (u : ℝ) →
      ∀ y : (H.stage j).Carrier, metricScalarAt (H.stageMetric j u) y < β⁻¹ →
      ∀ t ∈ H.stageDomain j, a0 ≤ t → t ≤ (u : ℝ) →
        metricScalarAt (H.stageMetric j t) y ≤ (β - 2 * C * ((u : ℝ) - t))⁻¹ := by
    intro j
    induction j using Fin.lastCases with
    | last =>
      intro hj hlt y hy t ht hat htu
      have h : H.time (Fin.last H.eventCount) < H.horizon := hlt.trans_le u.2.2
      have hm : H.stageMetric (Fin.last H.eventCount) = (H.finalSlab h).flow.base.metric := by
        simp only [ObservedHistory.stageMetric, Fin.lastCases_last, h, dite_true]
      have hd : t ∈ Icc (H.time (Fin.last H.eventCount)) H.horizon := by
        simpa [ObservedHistory.stageDomain] using ht
      rw [hm] at hy ⊢
      have hbar := barrier_from_top (f := fun v => (H.finalSlab h).flow.scalar v y) (θ := θ)
        (a := max a0 (H.time (Fin.last H.eventCount))) (b := (u : ℝ)) (M := M) (β := β) (C := C)
        (max_le ha0u hlt.le) hC hβ hβM
        (fun v hv => (closed_scalar_continuousWithinAt (H.finalSlab h) y
          ⟨(le_max_right _ _).trans hv.1, hv.2.trans u.2.2⟩).mono
          (Icc_subset_Icc (le_max_right _ _) u.2.2))
        (fun v hv => (closed_hasDerivAt_scalar (H.finalSlab h)
          ⟨lt_of_le_of_lt (le_max_right _ _) hv.1, lt_of_lt_of_le hv.2 u.2.2⟩ y).differentiableAt)
        (fun v hv hθv => hP2f h y v
          ⟨lt_of_le_of_lt (le_max_right _ _) hv.1, lt_of_lt_of_le hv.2 u.2.2⟩ hθv)
        (fun v hv => hθ v ((le_max_left _ _).trans hv.1.le) hv.2.le)
        (hdenc _ (le_max_left _ _)) hy
      exact hbar t ⟨max_le hat hd.1, htu⟩
    | cast i =>
      intro hj hlt y hy t ht hat htu
      have hval : (H.activeStage u).val < H.eventCount := by rw [hj]; exact i.isLt
      have hnext : (u : ℝ) < H.time i.succ := by
        have h := H.activeStage_before_next u hval
        have he : (⟨(H.activeStage u).val + 1, by omega⟩ : Fin (H.eventCount + 1)) = i.succ := by
          ext; simp [hj]
        rw [he] at h; exact h
      have hm : H.stageMetric i.castSucc = (H.event i).incoming.flow.base.metric := by
        simp only [ObservedHistory.stageMetric, Fin.lastCases_castSucc]
      have hd : t ∈ Ico (H.time i.castSucc) (H.time i.succ) := by
        simpa [ObservedHistory.stageDomain] using ht
      rw [hm] at hy ⊢
      have hbar := barrier_from_top
        (f := fun v => (H.event i).incoming.flow.scalar v y) (θ := θ)
        (a := max a0 (H.time i.castSucc)) (b := (u : ℝ)) (M := M) (β := β) (C := C)
        (max_le ha0u hlt.le) hC hβ hβM
        (fun v hv => (scalar_continuousWithinAt_Ico (H.event i).incoming y
          ⟨(le_max_right _ _).trans hv.1, lt_of_le_of_lt hv.2 hnext⟩).mono
          (Icc_subset_Ico_right hnext |>.trans (Ico_subset_Ico_left (le_max_right _ _))))
        (fun v hv => ((H.event i).incoming.hasDerivAt_scalar_scalarEvolutionRate
          ⟨lt_of_le_of_lt (le_max_right _ _) hv.1, lt_trans hv.2 hnext⟩ y).differentiableAt)
        (fun v hv hθv => hP2e i y v
          ⟨lt_of_le_of_lt (le_max_right _ _) hv.1, lt_trans hv.2 hnext⟩ hθv)
        (fun v hv => hθ v ((le_max_left _ _).trans hv.1.le) hv.2.le)
        (hdenc _ (le_max_left _ _)) hy
      exact hbar t ⟨max_le hat hd.1, htu⟩
  exact gen _ rfl hreg y hy

end DifferentialGeometry.RicciFlow.LongTime
