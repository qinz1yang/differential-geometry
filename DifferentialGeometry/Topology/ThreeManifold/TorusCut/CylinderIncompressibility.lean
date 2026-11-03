module

public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.TorusCylinder

@[expose] public section

set_option autoImplicit false
namespace DifferentialGeometry.Topology
open DifferentialGeometry.Topology

theorem torusAt_injective_iff
    {M : Type*} [TopologicalSpace M]
    {c : C(DifferentialGeometry.Topology.TorusCylinder, M)} (r s : ℝ) {x : DifferentialGeometry.Topology.Torus} :
    Function.Injective (FundamentalGroup.map (c.comp (DifferentialGeometry.Topology.torusAt r)) x) ↔
      Function.Injective (FundamentalGroup.map (c.comp (DifferentialGeometry.Topology.torusAt s)) x) := by
  apply DifferentialGeometry.Topology.homotopic_injective_iff
  exact (ContinuousMap.Homotopy.refl c).comp (DifferentialGeometry.Topology.torusSlide r s)

end DifferentialGeometry.Topology
