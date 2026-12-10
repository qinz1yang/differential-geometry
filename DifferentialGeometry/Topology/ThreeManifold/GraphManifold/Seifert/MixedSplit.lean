module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MixedSideData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MixedSplitMain

public section

set_option autoImplicit false

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert

theorem mixedSplit : MixedSplit.{u} :=
  mixedSplit_of_sideData existsMixedSideData

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
