import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarSublevel
import DifferentialGeometry.Topology.CompactSetConnectedNeighborhood
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Topology.Connected.SublevelNeighborhood

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.exists_connected_compact_neighborhood_scalar_sublevel_component
    (L : G.TerminalLimitMetric) (A : ℝ) (c : ConnectedComponents G.terminalRegularOpen)
    (hc : ∃ x : G.terminalRegularOpen, ConnectedComponents.mk x = c ∧
      metricScalarAt L.metric x ≤ A) :
    ∃ U : Set G.terminalRegularOpen,
      IsOpen U ∧ IsConnected U ∧ IsCompact (closure U) ∧
      closure U ⊆ {x | ConnectedComponents.mk x = c} ∧
      {x | ConnectedComponents.mk x = c ∧ metricScalarAt L.metric x ≤ A} ⊆ U ∧
      ∀ x ∈ frontier (closure U), A < metricScalarAt L.metric x := by
  obtain ⟨x, rfl, hx⟩ := hc
  let : LocallyPathConnectedSpace G.terminalRegularOpen :=
    ChartedSpace.locallyPathConnectedSpace ThreeSpace G.terminalRegularOpen
  let : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace ThreeSpace G.terminalRegularOpen
  let C : Set G.terminalRegularOpen := connectedComponent x
  have hCopen : IsOpen C := isOpen_connectedComponent
  have hCclosed : IsClosed C := isClosed_connectedComponent
  have hCconn : IsConnected C := isConnected_connectedComponent
  have hK : IsCompact {z : G.terminalRegularOpen | z ∈ C ∧ metricScalarAt L.metric z ≤ A} :=
    (L.isCompact_scalar_sublevel A).of_isClosed_subset
      (hCclosed.inter (isClosed_le (metricScalar_smooth L.metric).continuous continuous_const))
      (fun _ hz => hz.2)
  have hne : ({z : G.terminalRegularOpen | z ∈ C ∧ metricScalarAt L.metric z ≤ A}).Nonempty :=
    ⟨x, mem_connectedComponent, hx⟩
  obtain ⟨U, hUopen, hUconn, hUcompact, hUclosure, hUlow, hUbarrier⟩ :=
    DifferentialGeometry.Topology.exists_isOpen_isConnected_isCompact_closure_sublevel_subset
      hCopen hCclosed hCconn (metricScalar_smooth L.metric).continuous hK hne
  have hlow : {z : G.terminalRegularOpen |
      ConnectedComponents.mk z = ConnectedComponents.mk x ∧
        metricScalarAt L.metric z ≤ A} ⊆ U := by
    intro z hz
    exact hUlow ⟨ConnectedComponents.coe_eq_coe'.mp hz.1, hz.2⟩
  refine ⟨U, hUopen, hUconn, hUcompact, ?_, hlow, hUbarrier⟩
  intro z hz
  exact ConnectedComponents.coe_eq_coe'.mpr (hUclosure hz)

end DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
