module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ChildComparisonLocalLength
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CollapseDegree

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology
universe u

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier}

namespace GeometricCutoffRecord.ComparisonSupport

theorem localTerminalDistanceControl_const (K : G.ComparisonSupport c)
    (q : (G.Child c).Carrier) :
    K.LocalTerminalDistanceControl (ContinuousMap.const (G.Parent c).Carrier q) := by
  intro x hx
  refine ⟨{y : (G.Parent c).Carrier | y.1 ∈ (H.event i).incoming.terminalRegularRegion},
    ((H.event i).incoming.terminalRegularRegion_isOpen.preimage continuous_subtype_val).mem_nhds
      (K.support_terminal x hx), fun _ hy => hy, ?_⟩
  intro y _ z _ hy hz
  simp [ContinuousMap.const_apply, riemannianEDistOf_self]

theorem localTerminalDistanceControl_of_localTerminalEDistComparison
    (Kc : (c' : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c')
    (h : G.LocalTerminalEDistComparison Kc) :
    (Kc c).LocalTerminalDistanceControl (Kc c).canonicalWholeParentMap := by
  intro x hx
  obtain ⟨U, hU, hterm, hmain⟩ := h c x hx
  refine ⟨U, hU, hterm, fun y hy z hz hy' hz' => ?_⟩
  exact (riemannianEDistOf_le_restrictOpen (H.event i).outputMetric
      ((H.stage i.succ).componentOpen c) _ _).trans (hmain y hy z hz hy' hz')

end GeometricCutoffRecord.ComparisonSupport

end DifferentialGeometry.RicciFlow.Surgery.Topology
