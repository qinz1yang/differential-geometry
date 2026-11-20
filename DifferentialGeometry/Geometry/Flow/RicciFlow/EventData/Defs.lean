module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Geometry.Metric.Convergence.Defs
public import DifferentialGeometry.Topology.SigmaCompactOpen
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition

public section

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace OrientedThreeStage

@[expose] def MetricSmoothUpTo (P : OrientedThreeStage.{u}) (g : ℝ → P.Metric) (J : Set ℝ) : Prop :=
  ∀ p : P.Carrier, ∀ t ∈ J,
    ∃ U : Set P.Carrier, IsOpen U ∧ p ∈ U ∧
      U ⊆ (trivializationAt ThreeSpace (TangentSpace ThreeModel) p).baseSet ∧
      ∃ V : Set ℝ, IsOpen V ∧ t ∈ V ∧
      ∃ A : ℝ × P.Carrier → Matrix (Fin 3) (Fin 3) ℝ,
        (∀ i j : Fin 3, ContMDiffOn (𝓘(ℝ, ℝ).prod ThreeModel)
          𝓘(ℝ, ℝ) ∞ (fun z => A z i j) (V ×ˢ U)) ∧
        ∀ s ∈ V ∩ J, ∀ x ∈ U, ∀ i j : Fin 3,
          A (s, x) i j = (g s).inner x (P.chartVector p x i) (P.chartVector p x j)

structure IncomingSlab (P : OrientedThreeStage.{u}) (a s : ℝ) where
  lt : a < s
  flow : SolutionOn (I := ThreeModel) (M := P.Carrier) (RealTimeInterval.closedOpen a s lt)
  equation : DifferentialGeometry.RicciFlow.IsSolutionOn flow
  smoothUpTo : P.MetricSmoothUpTo flow.base.metric (Ico a s)

structure ClosedSlab (P : OrientedThreeStage.{u}) (a b : ℝ) where
  lt : a < b
  flow : SolutionOn (I := ThreeModel) (M := P.Carrier) (RealTimeInterval.closed a b lt.le)
  equation : DifferentialGeometry.RicciFlow.IsSolutionOn flow
  smoothUpTo : P.MetricSmoothUpTo flow.base.metric (Icc a b)

namespace IncomingSlab

variable {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s)

@[expose] def riemannNorm (t : ℝ) (x : P.Carrier) : ℝ :=
  Real.sqrt (normSq0S (G.flow.base.metric t) x 4 (G.flow.base.rm04 t x))

@[expose] def terminalRegularRegion : Set P.Carrier :=
  {x | ∃ U : Set P.Carrier, IsOpen U ∧ x ∈ U ∧
    ∃ a' ∈ Ico a s, ∃ K : ℝ, 0 ≤ K ∧
      ∀ y ∈ U, ∀ t ∈ Ico a' s, G.riemannNorm t y ≤ K}

theorem terminalRegularRegion_isOpen : IsOpen G.terminalRegularRegion := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨U, hU, hxU, a', ha', K, hK, hbound⟩
  apply Filter.mem_of_superset (hU.mem_nhds hxU)
  intro y hy
  exact ⟨U, hU, hy, a', ha', K, hK, hbound⟩

@[expose] def terminalRegularOpen : TopologicalSpace.Opens P.Carrier :=
  ⟨G.terminalRegularRegion, G.terminalRegularRegion_isOpen⟩

@[expose] def TerminalMetricConverges
    (gbar : SmoothRiemannianMetric ThreeModel G.terminalRegularOpen) : Prop :=
  letI : SecondCountableTopology P.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace P.Carrier
  letI : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace ThreeSpace G.terminalRegularOpen
  ∀ K : Set G.terminalRegularOpen, IsCompact K → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ d ∈ Ico a s, ∀ t ∈ Ioo d s, ∀ x ∈ K,
      DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm j
        ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen) gbar gbar x < ε

structure TerminalLimitMetric where
  metric : SmoothRiemannianMetric ThreeModel G.terminalRegularOpen
  converges : G.TerminalMetricConverges metric

@[expose] def SingularEndpoint : Prop :=
  ∀ L : ℝ, 0 < L → ∀ d ∈ Ico a s, ∃ t ∈ Ioo d s,
    ∃ x : P.Carrier, L < G.riemannNorm t x

end IncomingSlab
end OrientedThreeStage

scoped instance instSigmaCompactSpaceTerminalRegularOpen
    {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

structure MetricCutCapEvent (P Q : OrientedThreeStage.{u}) (a s : ℝ) where
  discarded : OrientedThreeStage.{u}
  capped : OrientedThreeStage.{u}
  transition : SmoothCutCapTransition P Q discarded capped
  incoming : P.IncomingSlab a s
  terminal : incoming.TerminalLimitMetric
  outputMetric : Q.Metric
  old : Set transition.trace.tubes.core
  old_compact : IsCompact old
  old_retained : old ⊆ transition.trace.retainedCore
  [oldCharts : ChartedSpace (EuclideanHalfSpace 3) old]
  [oldSmooth : IsManifold (𝓡∂ 3) ∞ old]
  old_induced : IsSmoothEmbedding (𝓡∂ 3) ThreeModel ∞
    (fun x : old => (x.1.1 : P.Carrier))
  oldTerminal : C(old, incoming.terminalRegularOpen)
  oldTerminal_eq : ∀ x : old, (oldTerminal x).1 = x.1.1
  oldOutput : C(old, Q.Carrier)
  oldOutput_eq : ∀ x : old,
    transition.trace.presentation (transition.trace.capping.coreInclusion x.1) =
      Sum.inl (oldOutput x)
  old_metric_eq : ∀ x : old, ∀ v w : TangentSpace (𝓡∂ 3) x,
    terminal.metric.inner (oldTerminal x)
        (mfderiv (𝓡∂ 3) ThreeModel oldTerminal x v)
        (mfderiv (𝓡∂ 3) ThreeModel oldTerminal x w) =
      outputMetric.inner (oldOutput x)
        (mfderiv (𝓡∂ 3) ThreeModel oldOutput x v)
        (mfderiv (𝓡∂ 3) ThreeModel oldOutput x w)
  old_contains_outside : ∀ x : transition.trace.tubes.core,
    x ∈ transition.trace.retainedCore →
    (∀ a : transition.trace.tubes.Index,
      x.1 ∉ transition.trace.tubes.tube a ''
        {z : TubeDomain | (-2 : ℝ) < z.2.1 ∧ z.2.1 < 2}) → x ∈ old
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
  stage : Fin (eventCount + 1) → OrientedThreeStage.{u}
  initialMetric : (i : Fin (eventCount + 1)) → (stage i).Metric
  event : (i : Fin eventCount) →
    MetricCutCapEvent (stage i.castSucc) (stage i.succ) (time i.castSucc) (time i.succ)
  event_initial : ∀ i : Fin eventCount,
    (event i).incoming.flow.base.metric (time i.castSucc) = initialMetric i.castSucc
  event_output : ∀ i : Fin eventCount, (event i).outputMetric = initialMetric i.succ
  finalSlab : time (Fin.last eventCount) < horizon →
    (stage (Fin.last eventCount)).ClosedSlab (time (Fin.last eventCount)) horizon
  final_initial : ∀ h : time (Fin.last eventCount) < horizon,
    (finalSlab h).flow.base.metric (time (Fin.last eventCount)) =
      initialMetric (Fin.last eventCount)

namespace MetricCutCapEvent

variable {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)

@[expose] def RegularCrossing (p : P.Carrier) (q : Q.Carrier) : Prop :=
  letI := E.oldCharts
  letI := E.oldSmooth
  ∃ x : E.old, (𝓡∂ 3).IsInteriorPoint x ∧ x.1.1 = p ∧ E.oldOutput x = q

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
