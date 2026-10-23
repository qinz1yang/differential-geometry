import DifferentialGeometry.Analysis.Calculus.Compactness.Interval
import DifferentialGeometry.Analysis.Calculus.SmoothExtension.JetGluing.Smooth
import DifferentialGeometry.Analysis.Integration.Measure.ModelHaar
import DifferentialGeometry.Analysis.Parabolic.Euclidean.HeatKernel.Convolution.LinearChangeOfVariables
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Solution.ClassicalEquation
import DifferentialGeometry.Analysis.Sobolev.Chart.Regularity
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.SmoothStrongPair
import DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Solution.StrongSpectral
import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricPerturbation.Family.SmallC0
import DifferentialGeometry.Bundle.LocalFramePullback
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
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Span
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.FlowBall.Functional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.StandardFirstTimeJet
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.UniformTipCurvature
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.Pinching.Local
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.LocalPullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.ExtinctionCriterion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
import DifferentialGeometry.Geometry.Metric.EndChart
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FiniteStaticCapInclusion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricConclusions
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.StandardCap.FullMetricSeam
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BufferedMetricCutCapEvent
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapScalar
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
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
import DifferentialGeometry.Geometry.Geodesic.Minimizing.MetricSegment
import DifferentialGeometry.Geometry.Measure.Area.WeakBoundaryCompetitors
import DifferentialGeometry.Geometry.Metric.Comparison.PathLength
import DifferentialGeometry.Geometry.Metric.Conformal.Connection
import DifferentialGeometry.Geometry.Metric.Conformal.Operators
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import DifferentialGeometry.Geometry.Metric.Family.Regularity.DifferentialOperator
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

open Set Bundle Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem stageMetric_smoothUpTo_C11SP (H : ObservedHistory.{u}) (j : Fin (H.eventCount + 1))
    (hj : j = Fin.last H.eventCount → H.time j < H.horizon) :
    (H.stage j).MetricSmoothUpTo (H.stageMetric j) (H.stageDomain j) := by
  cases j using Fin.lastCases with
  | last =>
    have h := hj rfl
    have hm : H.stageMetric (Fin.last H.eventCount) = (H.finalSlab h).flow.base.metric := by
      simp only [ObservedHistory.stageMetric, Fin.lastCases_last, dite_eq_left h]
    have hd : H.stageDomain (Fin.last H.eventCount) =
        Icc (H.time (Fin.last H.eventCount)) H.horizon := by
      simp only [ObservedHistory.stageDomain, Fin.lastCases_last]
    rw [hm, hd]
    exact (H.finalSlab h).smoothUpTo
  | cast i =>
    have hm : H.stageMetric i.castSucc = (H.event i).incoming.flow.base.metric := by
      simp only [ObservedHistory.stageMetric, Fin.lastCases_castSucc]
    have hd : H.stageDomain i.castSucc = Ico (H.time i.castSucc) (H.time i.succ) := by
      simp only [ObservedHistory.stageDomain, Fin.lastCases_castSucc]
    rw [hm, hd]
    exact (H.event i).incoming.smoothUpTo

theorem exists_open_right_stageDomain_C11SP (H : ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) {v : ℝ} (hv : v ∈ H.stageDomain j) :
    ∃ O : Set ℝ, IsOpen O ∧ v ∈ O ∧
      ∀ w, v ≤ w → w ≤ H.horizon → w ∈ O → w ∈ H.stageDomain j := by
  cases j using Fin.lastCases with
  | last =>
    have hd : H.stageDomain (Fin.last H.eventCount) =
        Icc (H.time (Fin.last H.eventCount)) H.horizon := by
      simp only [ObservedHistory.stageDomain, Fin.lastCases_last]
    rw [hd] at hv ⊢
    exact ⟨univ, isOpen_univ, mem_univ _, fun w hvw hwh _ => ⟨hv.1.trans hvw, hwh⟩⟩
  | cast i =>
    have hd : H.stageDomain i.castSucc = Ico (H.time i.castSucc) (H.time i.succ) := by
      simp only [ObservedHistory.stageDomain, Fin.lastCases_castSucc]
    rw [hd] at hv ⊢
    exact ⟨Iio (H.time i.succ), isOpen_Iio, hv.2, fun w hvw _ hwO => ⟨hv.1.trans hvw, hwO⟩⟩

theorem stageDomain_ordConnected_C11SP (H : ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) : (H.stageDomain j).OrdConnected := by
  cases j using Fin.lastCases with
  | last =>
    simp only [ObservedHistory.stageDomain, Fin.lastCases_last]
    exact ordConnected_Icc
  | cast i =>
    simp only [ObservedHistory.stageDomain, Fin.lastCases_castSucc]
    exact ordConnected_Ico

theorem commonFlow_closedGram_C11SP (H : ObservedHistory.{u})
    {a t : Icc (0 : ℝ) H.horizon} (hat : a ≤ t) (hlt : (a : ℝ) < t)
    (hpos : H.time (H.activeStage t) < t)
    {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M]
    (f : (j : H.StageInterval (H.activeStage a) (H.activeStage t)) → M → (H.stage j.val).Carrier)
    (hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j))
    (S : SolutionOn (I := ThreeModel) (M := M) (RealTimeInterval.closed a.val t.val hat))
    (hS : IsSolutionOn S)
    (hmetric : ∀ j : H.StageInterval (H.activeStage a) (H.activeStage t),
      ∀ v ∈ Icc a.val t.val, v ∈ H.stageDomain j.val →
        S.base.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j))
    (x₀ : M) (i k : Fin (Module.finrank ℝ ThreeSpace)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => Tensor.Coordinates.chartGramMatrix (S.base.metric q.1) x₀ q.2 i k)
      (Icc a.val t.val ×ˢ (trivializationAt ThreeSpace (TangentSpace ThreeModel) x₀).baseSet) := by
  classical
  set B := (trivializationAt ThreeSpace (TangentSpace ThreeModel) x₀).baseSet with hB
  have piece : ∀ jj : H.StageInterval (H.activeStage a) (H.activeStage t),
      (jj.val = Fin.last H.eventCount → H.time jj.val < H.horizon) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => Tensor.Coordinates.chartGramMatrix (S.base.metric q.1) x₀ q.2 i k)
        ((Icc a.val t.val ∩ H.stageDomain jj.val) ×ˢ B) := by
    intro jj hjj
    let S' : SolutionOn (I := ThreeModel) (M := (H.stage jj.val).Carrier)
        (RealTimeInterval.closed a.val t.val hat) := { base := { metric := H.stageMetric jj.val } }
    have hsm := stageMetric_smoothUpTo_C11SP H jj.val hjj
    have hpb := SolutionOn.localPullback_chartGramMatrix_joint_contMDiffOn S' (f jj) (hf jj)
      (H.stageDomain jj.val)
      (fun y₀ i' k' => chartGramMatrix_joint_contMDiffOn (H.stageMetric jj.val)
        (H.stageDomain jj.val) hsm.jointContMDiffOn y₀ i' k') x₀ i k
    refine (hpb.mono (prod_mono inter_subset_right subset_rfl)).congr ?_
    intro q hq
    change Tensor.Coordinates.chartGramMatrix (S.base.metric q.1) x₀ q.2 i k =
      Tensor.Coordinates.chartGramMatrix
        (localPullMetric (H.stageMetric jj.val q.1) (f jj) (hf jj)) x₀ q.2 i k
    rw [hmetric jj q.1 hq.1.1 hq.1.2]
  have hint : ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => Tensor.Coordinates.chartGramMatrix (S.base.metric q.1) x₀ q.2 i k)
      (Ioo a.val t.val ×ˢ B) :=
    hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family) (fun _ h => h) x₀ i k
  let ja : H.StageInterval (H.activeStage a) (H.activeStage t) :=
    ⟨H.activeStage a, le_rfl, H.activeStage_mono hat⟩
  let jt : H.StageInterval (H.activeStage a) (H.activeStage t) :=
    ⟨H.activeStage t, H.activeStage_mono hat, le_rfl⟩
  have hja : ja.val = Fin.last H.eventCount → H.time ja.val < H.horizon := fun _ =>
    (H.activeStage_time_le a).trans_lt (hlt.trans_le t.2.2)
  have hjt : jt.val = Fin.last H.eventCount → H.time jt.val < H.horizon := fun _ =>
    hpos.trans_le t.2.2
  intro q hq
  rcases eq_or_lt_of_le hq.1.1 with hqa | hqa
  ·
    obtain ⟨O, hO, haO, hOsub⟩ := exists_open_right_stageDomain_C11SP H (H.activeStage a)
      (H.activeStage_mem a)
    refine ((piece ja hja) q ⟨⟨hq.1, ?_⟩, hq.2⟩).mono_of_mem_nhdsWithin ?_
    · rw [← hqa]; exact H.activeStage_mem a
    · refine mem_nhdsWithin.2 ⟨O ×ˢ univ, hO.prod isOpen_univ, ⟨hqa ▸ haO, mem_univ _⟩, ?_⟩
      rintro r ⟨⟨hrO, -⟩, hrI, hrB⟩
      exact ⟨⟨hrI, hOsub r.1 hrI.1 (hrI.2.trans t.2.2) hrO⟩, hrB⟩
  · rcases eq_or_lt_of_le hq.1.2 with hqt | hqt
    ·
      refine ((piece jt hjt) q ⟨⟨hq.1, ?_⟩, hq.2⟩).mono_of_mem_nhdsWithin ?_
      · rw [hqt]; exact H.activeStage_mem t
      · refine mem_nhdsWithin.2 ⟨Ioi (H.time (H.activeStage t)) ×ˢ univ,
          isOpen_Ioi.prod isOpen_univ, ⟨hqt ▸ hpos, mem_univ _⟩, ?_⟩
        rintro r ⟨⟨hrO, -⟩, hrI, hrB⟩
        refine ⟨⟨hrI, ?_⟩, hrB⟩
        have hstart : H.time (H.activeStage t) ∈ H.stageDomain (H.activeStage t) := by
          have h := H.activeStage_mem (H.stageTime (H.activeStage t))
          rw [H.activeStage_stageTime] at h
          exact h
        exact (stageDomain_ordConnected_C11SP H (H.activeStage t)).out hstart
          (H.activeStage_mem t) ⟨le_of_lt hrO, hrI.2⟩
    ·
      refine (hint q ⟨⟨hqa, hqt⟩, hq.2⟩).mono_of_mem_nhdsWithin ?_
      refine mem_nhdsWithin.2 ⟨Ioo a.val t.val ×ˢ univ, isOpen_Ioo.prod isOpen_univ,
        ⟨⟨hqa, hqt⟩, mem_univ _⟩, ?_⟩
      rintro r ⟨⟨hrO, -⟩, -, hrB⟩
      exact ⟨hrO, hrB⟩

end DifferentialGeometry.RicciFlow.LongTime
