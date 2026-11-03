module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CollarGermAdapter
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MergedSolidTorus

@[expose] public section

set_option autoImplicit false

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

theorem moveAbsorb : MoveAbsorb.{u} :=
  moveAbsorb_of_contractionRecollar contractionRecollar

end DifferentialGeometry.Topology.ThreeManifold.Seifert
