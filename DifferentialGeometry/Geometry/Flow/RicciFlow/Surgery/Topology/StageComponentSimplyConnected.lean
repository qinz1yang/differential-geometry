module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Width.SurgeryWidthEvolution
public import DifferentialGeometry.Geometry.Manifold.OrientedThreeStage.ComponentSimplyConnected

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem RetainedCoreHistory.simplyConnectedSpace_connectedComponent_stage
    {P₀ : OrientedThreeStage.{u}} [SimplyConnectedSpace P₀.Carrier] {g₀ : P₀.Metric}
    {B : ℝ} {p₀ : CutoffParameters} {δbound ρbound : ℝ} (H : RetainedCoreHistory.{u})
    (hH : H.InCutoffClass (P₀ := P₀) g₀ B p₀ δbound ρbound) (j : Fin (H.eventCount + 1))
    (x : (H.stage j).Carrier) : SimplyConnectedSpace (connectedComponent x) := by
  let h0 := Extinction.Width.initialIdentification_components_simplyConnected P₀ g₀
    H.toHistory hH.1.some
  have := rfs_simply_connected_history H.toHistory h0 j (ConnectedComponents.mk x)
  exact (H.stage j).simplyConnectedSpace_connectedComponent x

end DifferentialGeometry.RicciFlow.Surgery.Topology
