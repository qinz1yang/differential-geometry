module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Topology

theorem simplyConnectedSpace_of_simplyConnectedSpace_prod_of_contractible
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] [SimplyConnectedSpace (X × Y)] :
    SimplyConnectedSpace X := by
  let eY : ContinuousMap.HomotopyEquiv Y Unit :=
    Classical.choice (ContractibleSpace.hequiv Y Unit)
  let e : ContinuousMap.HomotopyEquiv (X × Y) X :=
    ((ContinuousMap.HomotopyEquiv.refl X).prodCongr eY).trans
      (Homeomorph.prodUnique X Unit).toHomotopyEquiv
  exact e.simplyConnectedSpace_iff.mp ‹SimplyConnectedSpace (X × Y)›

end DifferentialGeometry.Topology
