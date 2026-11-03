module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MixedSideData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.MixedSplitMain

@[expose] public section

set_option autoImplicit false

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization

theorem mixedSplit : MixedSplit.{u} :=
  mixedSplit_of_sideData existsMixedSideData

end DifferentialGeometry.Topology.ThreeManifold.Seifert.RelativeNormalization
