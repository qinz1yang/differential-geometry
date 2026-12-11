module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1ModelNormalForm

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

def standardCycleNormalForm :
    CycleNormalForm (𝓡 3) SphereCarrier.{u} 2 (1 / 8) solidTorusSet.{u} :=
  (modelCycleNormalForm (len := 2) (ε := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num)).toCycleNormalForm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
