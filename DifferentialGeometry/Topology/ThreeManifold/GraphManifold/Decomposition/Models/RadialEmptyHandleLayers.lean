module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialAdaptedRims
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialFaceLayer

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand

def radialHandleEnds : HandleEndLayer carrier radialVertices radialEdgeLayer radialFaces where
  handleEnd := fun h => Fin.elim0 h
  handleFace := fun h => Fin.elim0 h
  handleFace_owner := fun h => Fin.elim0 h
  handleFace_kind := fun h => Fin.elim0 h
  handleEnd_face := fun h => Fin.elim0 h
  endDisk_disjoint := fun h => Fin.elim0 h

theorem radial_rimRegionLayer : RimRegionLayer carrier radialVertices radialEdgeLayer
    radialCircleRegion radialHandleEnds radialRims where
  rim_vertex := fun h => Fin.elim0 h
  rim_handle := fun h => Fin.elim0 h
  rim_region := fun h => Fin.elim0 h

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand
