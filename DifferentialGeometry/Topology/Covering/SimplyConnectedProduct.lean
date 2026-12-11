module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Product

public section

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

namespace SimplyConnectedSpace

theorem prod (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y] : SimplyConnectedSpace (X × Y) := by
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨inferInstance, ?_⟩
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  refine ⟨fun p q => ?_⟩
  rw [← Path.Homotopic.prod_projLeft_projRight p, ← Path.Homotopic.prod_projLeft_projRight q]
  congr 1 <;> exact Subsingleton.elim _ _


end SimplyConnectedSpace
