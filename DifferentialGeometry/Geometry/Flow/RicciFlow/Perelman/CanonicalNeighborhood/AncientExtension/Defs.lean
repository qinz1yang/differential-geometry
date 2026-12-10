module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.BlowupConvergence

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff ENNReal

universe u

attribute [local instance] DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.topology DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.charted
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.smooth DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2 DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.sigmaCompact
  DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : Analysis.TimeInterval.RealTimeInterval}

def BackwardExtension.pointed {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : Analysis.TimeInterval.RealTimeInterval} (B : BackwardExtension L J) : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedFlowData.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel J where
  M := L.space.M
  topology := L.space.topology
  charted := L.space.charted
  smooth := L.space.smooth
  sigmaCompact := L.space.sigmaCompact
  t2 := L.space.t2
  t2TangentBundle := L.space.t2TangentBundle
  basepoint := L.space.basepoint
  S := B.solution
  isSolution := B.isSolution

structure AncientExtension {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : Analysis.TimeInterval.RealTimeInterval} (B : BackwardExtension L J) where
  extension : BackwardExtension L DifferentialGeometry.Geometry.Neck.ancientTimeInterval
  agrees : ∀ s ∈ J.carrier, extension.solution.metric s = B.solution.metric s
  diagonal : ℕ → ℕ
  strictMono : StrictMono diagonal
  maps_agree : extension.subseq = B.subseq ∘ diagonal
  ancient : IsAncientKappaSolution kappa extension.pointed
  normalized : PointedFlowScalarAtBase extension.pointed 1
  global_rm : ∃ C : ℝ, PointedFlowRmNormSqBounded extension.pointed C

def IsHalfLineExtension {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : Analysis.TimeInterval.RealTimeInterval} (B : BackwardExtension L J)
    (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M) : Prop :=
  g 0 = L.space.metric ∧
    (∀ s ∈ J.carrier, g s = B.solution.metric s) ∧
    ∃ diagonal : ℕ → ℕ, ∃ hdiag : StrictMono diagonal,
      Compactness.Limits.ConvergesOn (DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.subsequenceMaps L.maps (B.subseq ∘ diagonal)
        (B.strictMono.comp hdiag))
        ({ metric := g } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M)) DifferentialGeometry.Geometry.Neck.ancientTimeInterval

def HalfLineExtensionExists {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : Analysis.TimeInterval.RealTimeInterval} (B : BackwardExtension L J) : Prop :=
  ∃ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M, IsHalfLineExtension B g

def HalfLineExtensionIsFlow {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : Analysis.TimeInterval.RealTimeInterval} (B : BackwardExtension L J) : Prop :=
  ∀ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M, IsHalfLineExtension B g →
    IsSolutionOn ({ metric := g } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M)) DifferentialGeometry.Geometry.Neck.ancientTimeInterval

def HalfLineExtensionSliceGeometry {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : Analysis.TimeInterval.RealTimeInterval} (B : BackwardExtension L J) : Prop :=
  ∀ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M, IsHalfLineExtension B g →
    (∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier,
      DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete ({ L.space with metric := g t } : DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.{u, 0, 0} DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)) ∧
    ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier, SecLower (g t) 0 Set.univ

def HalfLineExtensionCurvatureBound {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : Analysis.TimeInterval.RealTimeInterval} (B : BackwardExtension L J) : Prop :=
  ∀ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M, IsHalfLineExtension B g →
    ∃ C : ℝ, ∀ t ∈ DifferentialGeometry.Geometry.Neck.ancientTimeInterval.carrier, ∀ x : L.space.M,
      Noncollapsing.FlowMetricBall.rmNormSq ({ metric := g } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M)) t x ≤ C

def HalfLineExtensionAncient {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : Analysis.TimeInterval.RealTimeInterval} (B : BackwardExtension L J) : Prop :=
  ∀ g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M, IsHalfLineExtension B g →
    ∃ hsol : IsSolutionOn ({ metric := g } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M)) DifferentialGeometry.Geometry.Neck.ancientTimeInterval,
      IsAncientKappaSolution kappa (flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval L.space g hsol)

theorem pointedFlowScalarAtBase_flowOfMetric {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M} (hg : g 0 = L.space.metric)
    (hsol : IsSolutionOn ({ metric := g } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M)) DifferentialGeometry.Geometry.Neck.ancientTimeInterval) :
    PointedFlowScalarAtBase (flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval L.space g hsol) 1 := by
  change (flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval L.space g hsol).S.scalar 0
    (flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval L.space g hsol).basepoint = 1
  change metricScalarAt ((flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval L.space g hsol).S.metric 0)
    (flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval L.space g hsol).basepoint = 1
  rw [show (flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval L.space g hsol).S.metric 0 = g 0 from rfl,
    show (flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval L.space g hsol).basepoint = L.space.basepoint from rfl,
    hg]
  exact L.scalar_one

def HalfLineAnalyticInputs {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : Analysis.TimeInterval.RealTimeInterval} (B : BackwardExtension L J) : Prop :=
  HalfLineExtensionExists B ∧ HalfLineExtensionSliceGeometry B ∧
    HalfLineExtensionCurvatureBound B ∧ HalfLineExtensionAncient B

theorem ancientExtension_of_halfLine {eps kappa sigma : ℝ} {Phi : ℝ → ℝ}
    {X : NormalizedSequence.{u} eps kappa sigma Phi} {L : TerminalLimit X}
    {J : Analysis.TimeInterval.RealTimeInterval} (B : BackwardExtension L J)
    (h : HalfLineAnalyticInputs B) :
    Nonempty (AncientExtension B) := by
  obtain ⟨⟨g, hlim⟩, hgeom, hrm, hanc⟩ := h
  obtain ⟨hsol, hanc1⟩ := hanc g hlim
  obtain ⟨hcomplete, hnonnegative⟩ := hgeom g hlim
  have hanc2 : PointedFlowScalarAtBase
      (flowOfMetric DifferentialGeometry.Geometry.Neck.ancientTimeInterval L.space g hsol) 1 :=
    pointedFlowScalarAtBase_flowOfMetric hlim.1 hsol
  obtain ⟨Cr, hCr⟩ := hrm g hlim
  obtain ⟨hg0, hagree, diagonal, hdiag, hconv⟩ := hlim
  let extension : BackwardExtension L DifferentialGeometry.Geometry.Neck.ancientTimeInterval :=
    { solution := ({ metric := g } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := L.space.M))
      isSolution := hsol
      terminal := hg0
      subseq := B.subseq ∘ diagonal
      strictMono := B.strictMono.comp hdiag
      convergence := hconv
      complete := hcomplete
      nonnegative := hnonnegative
      compact_time_bound := fun a b hab hsub =>
        ⟨Cr, fun t ht x => hCr t (hsub ht) x⟩ }
  exact ⟨
    { extension := extension
      agrees := hagree
      diagonal := diagonal
      strictMono := hdiag
      maps_agree := rfl
      ancient := hanc1
      normalized := hanc2
      global_rm := ⟨Cr, fun t ht x => hCr t ht x⟩ }⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
