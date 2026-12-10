module

public import Mathlib.Topology.Connected.LocallyConnected
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingModelCoverage
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCanonicalCapture
public import DifferentialGeometry.Topology.Connected.CompactFiniteComponents
public import DifferentialGeometry.Topology.Connected.UnboundedComponent

public section

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

private theorem exists_scalar_time_derivative_bound (G : P.IncomingSlab a s) :
    ∃ q : ℝ, 0 < q ∧ ∃ C : ℝ≥0,
      ∀ x : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
        |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2 := by
  obtain ⟨ε, hε, hw⟩ := G.exists_all_point_canonical_neighborhoods
  obtain ⟨C1, C2, q, _, hC2, hq, hc⟩ := hw ε hε le_rfl
  refine ⟨q, hq, ⟨C2, zero_le_one.trans hC2⟩, ?_⟩
  intro x t ht hx
  exact (hc x t ⟨ht.1.le, ht.2⟩ hx.le).some.time_derivative

theorem TerminalLimitMetric.isCompact_scalar_sublevel
    (L : G.TerminalLimitMetric) (A : ℝ) :
    IsCompact {x : G.terminalRegularOpen | metricScalarAt L.metric x ≤ A} := by
  obtain ⟨q, hq, C, hbound⟩ := exists_scalar_time_derivative_bound G
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      G.lt G.flow G.equation (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  exact L.isCompact_scalar_sublevel_of_time_derivative_bound hq hbound hPhi hpinch A

theorem TerminalLimitMetric.exists_scalar_gt_on_connectedComponent_of_not_isCompact_of_time_derivative_bound
    (L : G.TerminalLimitMetric) {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hbound : ∀ x : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2)
    (x : G.terminalRegularOpen)
    (hnoncompact : ¬ IsCompact (connectedComponent x)) (A : ℝ) :
    ∃ y ∈ connectedComponent x, A < metricScalarAt L.metric y := by
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      G.lt G.flow G.equation (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  exact DifferentialGeometry.Topology.exists_gt_on_connectedComponent_of_not_isCompact_of_isCompact_sublevel
    (fun y => metricScalarAt L.metric y)
    (fun B => L.isCompact_scalar_sublevel_of_time_derivative_bound hq hbound hPhi hpinch B)
    x hnoncompact A

theorem TerminalLimitMetric.exists_scalar_gt_on_connectedComponent_of_not_isCompact
    (L : G.TerminalLimitMetric) (x : G.terminalRegularOpen)
    (hnoncompact : ¬ IsCompact (connectedComponent x)) (A : ℝ) :
    ∃ y ∈ connectedComponent x, A < metricScalarAt L.metric y := by
  obtain ⟨q, hq, C, hbound⟩ := exists_scalar_time_derivative_bound G
  exact L.exists_scalar_gt_on_connectedComponent_of_not_isCompact_of_time_derivative_bound hq hbound x hnoncompact A

theorem TerminalLimitMetric.finite_components_meeting_scalar_sublevel_of_time_derivative_bound
    (L : G.TerminalLimitMetric) {q : ℝ} {C : ℝ≥0} (hq : 0 < q)
    (hbound : ∀ x : P.Carrier, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2)
    (A : ℝ) :
    {c : ConnectedComponents G.terminalRegularOpen |
      ∃ x : G.terminalRegularOpen, ConnectedComponents.mk x = c ∧
        metricScalarAt L.metric x ≤ A}.Finite := by
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    exists_admissiblePinchingFunction_phiAlmostNonnegative_closedOpen
      G.lt G.flow G.equation (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace])
  let : LocallyConnectedSpace G.terminalRegularOpen :=
    ChartedSpace.locallyConnectedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace G.terminalRegularOpen
  have h := DifferentialGeometry.Topology.finite_connectedComponents_meeting_of_isCompact
    (X := G.terminalRegularOpen)
    (L.isCompact_scalar_sublevel_of_time_derivative_bound hq hbound hPhi hpinch A)
  simpa only [Set.mem_ofPred_eq, and_comm] using h

theorem TerminalLimitMetric.finite_components_meeting_scalar_sublevel
    (L : G.TerminalLimitMetric) (A : ℝ) :
    {c : ConnectedComponents G.terminalRegularOpen |
      ∃ x : G.terminalRegularOpen, ConnectedComponents.mk x = c ∧
        metricScalarAt L.metric x ≤ A}.Finite := by
  obtain ⟨q, hq, C, hbound⟩ := exists_scalar_time_derivative_bound G
  exact L.finite_components_meeting_scalar_sublevel_of_time_derivative_bound hq hbound A

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
