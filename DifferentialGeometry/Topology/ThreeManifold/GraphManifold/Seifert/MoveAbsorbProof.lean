module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.CollarGermAdapter
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MergedSolidTorus

public section

set_option autoImplicit false

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

theorem moveAbsorb : MoveAbsorb.{u} :=
  moveAbsorb_of_contractionRecollar contractionRecollar

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
