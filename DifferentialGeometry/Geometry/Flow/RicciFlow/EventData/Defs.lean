module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.RicciFlow.EventData

universe u

namespace OrientedThreeStage

@[expose] def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.MetricSmoothUpTo (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : ℝ → P.Metric) (J : Set ℝ) : Prop :=
  ∀ p : P.Carrier, ∀ t ∈ J,
    ∃ U : Set P.Carrier, IsOpen U ∧ p ∈ U ∧
      U ⊆ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) p).baseSet ∧
      ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
      ∃ A : ℝ × P.Carrier → Matrix (Fin 3) (Fin 3) ℝ,
        (∀ i j : Fin 3, ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
          𝓘(ℝ, ℝ) ∞ (fun z => A z i j) (V ×ˢ U)) ∧
        ∀ s ∈ V ∩ J, ∀ x ∈ U, ∀ i j : Fin 3,
          A (s, x) i j = (g s).inner x (P.chartVector p x i) (P.chartVector p x j)

structure _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℝ) where
  lt : a < s
  flow : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)
  equation : DifferentialGeometry.RicciFlow.IsSolutionOn flow (Analysis.TimeInterval.RealTimeInterval.closedOpen a s lt)
  smoothUpTo : P.MetricSmoothUpTo flow.metric (Ico a s)

structure _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a b : ℝ) where
  lt : a < b
  flow : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)
  equation : DifferentialGeometry.RicciFlow.IsSolutionOn flow (Analysis.TimeInterval.RealTimeInterval.closed a b lt.le)
  smoothUpTo : P.MetricSmoothUpTo flow.metric (Icc a b)


namespace IncomingSlab

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

@[expose] def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.riemannNorm (t : ℝ) (x : P.Carrier) : ℝ :=
  Real.sqrt (normSq0S (G.flow.metric t) x 4 (G.flow.rm04 t x))

@[expose] def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.terminalRegularRegion : Set P.Carrier :=
  {x | ∃ U : Set P.Carrier, IsOpen U ∧ x ∈ U ∧
    ∃ a' ∈ Ico a s, ∃ K : ℝ, 0 ≤ K ∧
      ∀ y ∈ U, ∀ t ∈ Ico a' s, G.riemannNorm t y ≤ K}

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.terminalRegularRegion_isOpen : IsOpen G.terminalRegularRegion := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨U, hU, hxU, a', ha', K, hK, hbound⟩
  apply Filter.mem_of_superset (hU.mem_nhds hxU)
  intro y hy
  exact ⟨U, hU, hy, a', ha', K, hK, hbound⟩

@[expose] def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.terminalRegularOpen : TopologicalSpace.Opens P.Carrier :=
  ⟨G.terminalRegularRegion, G.terminalRegularRegion_isOpen⟩

@[expose] def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalMetricConverges
    (gbar : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen) : Prop :=
  letI : SecondCountableTopology P.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace P.Carrier
  letI : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace G.terminalRegularOpen
  ∀ K : Set G.terminalRegularOpen, IsCompact K → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ d ∈ Ico a s, ∀ t ∈ Ioo d s, ∀ x ∈ K,
      DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm j
        ((G.flow.metric t).restrictOpen G.terminalRegularOpen) gbar gbar x < ε

structure _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric where
  metric : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen
  converges : G.TerminalMetricConverges metric

@[expose] def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.SingularEndpoint : Prop :=
  ∀ L : ℝ, 0 < L → ∀ d ∈ Ico a s, ∃ t ∈ Ioo d s,
    ∃ x : P.Carrier, L < G.riemannNorm t x

end IncomingSlab
end OrientedThreeStage

scoped instance instSigmaCompactSpaceTerminalRegularOpen
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      G.terminalRegularOpen.isOpen)
scoped[DifferentialGeometry.RicciFlow.Surgery.Topology] attribute [instance] DifferentialGeometry.RicciFlow.EventData.instSigmaCompactSpaceTerminalRegularOpen

structure MetricCutCapEvent (P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (a s : ℝ) where
  discarded : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}
  capped : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}
  transition : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q discarded capped
  incoming : P.IncomingSlab a s
  terminal : incoming.TerminalLimitMetric
  outputMetric : Q.Metric
  old : Set transition.trace.tubes.core
  old_compact : IsCompact old
  old_retained : old ⊆ transition.trace.retainedCore
  [oldCharts : ChartedSpace (EuclideanHalfSpace 3) old]
  [oldSmooth : IsManifold (𝓡∂ 3) ∞ old]
  old_induced : IsSmoothEmbedding (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
    (fun x : old => (x.1.1 : P.Carrier))
  oldTerminal : C(old, incoming.terminalRegularOpen)
  oldTerminal_eq : ∀ x : old, (oldTerminal x).1 = x.1.1
  oldOutput : C(old, Q.Carrier)
  oldOutput_eq : ∀ x : old,
    transition.trace.presentation (transition.trace.capping.coreInclusion x.1) =
      Sum.inl (oldOutput x)
  old_metric_eq : ∀ x : old, ∀ v w : TangentSpace (𝓡∂ 3) x,
    terminal.metric.inner (oldTerminal x)
        (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel oldTerminal x v)
        (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel oldTerminal x w) =
      outputMetric.inner (oldOutput x)
        (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel oldOutput x v)
        (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel oldOutput x w)
  old_contains_outside : ∀ x : transition.trace.tubes.core,
    x ∈ transition.trace.retainedCore →
    (∀ a : transition.trace.tubes.Index,
      x.1 ∉ transition.trace.tubes.tube a ''
        {z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain | (-2 : ℝ) < z.2.1 ∧ z.2.1 < 2}) → x ∈ old
  every_child_meets_old : ∀ c : ConnectedComponents Q.Carrier,
    ∃ x : old, ConnectedComponents.mk (oldOutput x) = c

structure ObservedHistory where
  horizon : ℝ
  horizon_nonneg : 0 ≤ horizon
  eventCount : ℕ
  time : Fin (eventCount + 1) → ℝ
  time_strictMono : StrictMono time
  time_zero : time 0 = 0
  time_le_horizon : time (Fin.last eventCount) ≤ horizon
  stage : Fin (eventCount + 1) → DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}
  initialMetric : (i : Fin (eventCount + 1)) → (stage i).Metric
  event : (i : Fin eventCount) →
    MetricCutCapEvent (stage i.castSucc) (stage i.succ) (time i.castSucc) (time i.succ)
  event_initial : ∀ i : Fin eventCount,
    (event i).incoming.flow.metric (time i.castSucc) = initialMetric i.castSucc
  event_output : ∀ i : Fin eventCount, (event i).outputMetric = initialMetric i.succ
  finalSlab : time (Fin.last eventCount) < horizon →
    (stage (Fin.last eventCount)).ClosedSlab (time (Fin.last eventCount)) horizon
  final_initial : ∀ h : time (Fin.last eventCount) < horizon,
    (finalSlab h).flow.metric (time (Fin.last eventCount)) =
      initialMetric (Fin.last eventCount)

namespace MetricCutCapEvent

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

@[expose] def RegularCrossing (p : P.Carrier) (q : Q.Carrier) : Prop :=
  letI := E.oldCharts
  letI := E.oldSmooth
  ∃ x : E.old, (𝓡∂ 3).IsInteriorPoint x ∧ x.1.1 = p ∧ E.oldOutput x = q

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.EventData

end
