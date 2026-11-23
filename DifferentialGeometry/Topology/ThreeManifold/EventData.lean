module

public import DifferentialGeometry.Geometry.Manifold.OrientedThreeStage.Components
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace OrientedThreeStage

theorem simplyConnectedSpace_connectedComponent (P : OrientedThreeStage.{u})
    (x : P.Carrier) [SimplyConnectedSpace (P.component (ConnectedComponents.mk x)).Carrier] :
    SimplyConnectedSpace (connectedComponent x) := by
  have hs : ((P.componentOpen (ConnectedComponents.mk x) : Set P.Carrier)) =
      connectedComponent x := by
    ext y
    exact ConnectedComponents.coe_eq_coe'
  let e : (P.component (ConnectedComponents.mk x)).Carrier ≃ₜ connectedComponent x :=
    Homeomorph.setCongr hs
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

end OrientedThreeStage

end DifferentialGeometry.RicciFlow.Surgery.Topology
