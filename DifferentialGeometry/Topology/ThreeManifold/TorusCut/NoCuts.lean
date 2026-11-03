module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Decomposition

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology
open DifferentialGeometry.Topology
namespace DifferentialGeometry.Topology.ThreeManifold.NoCuts
universe u

def torusDecomposition (M : ConnectedClosedOrientedManifold.{u} 3) : TorusDecomposition M where
  carrier := carrier M
  components := components M
  boundary := boundary M
  reconstructionAtlas := smoothGluing M
  reconstruction := reconstruction M
  leftPiece := fun i => i.elim0
  rightPiece := fun i => i.elim0
  left_owned := fun i => i.elim0
  right_owned := fun i => i.elim0

end DifferentialGeometry.Topology.ThreeManifold.NoCuts
