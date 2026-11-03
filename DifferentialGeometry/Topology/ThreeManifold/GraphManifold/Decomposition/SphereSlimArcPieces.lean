module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereSlim
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereOuterCore
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimArcPieces

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition (slimModelEnd)
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def sphereSlimArcPiece : PieceEmbedding Decomposition.sphereW :=
  sphereArcPiece Decomposition.sphereId Decomposition.slimMap Decomposition.contMDiff_slimMap
    (fun z => (Decomposition.mfderiv_slimMap_bijective z).1) Decomposition.slimMap_injective

def sphereSlimArcModel : SlimModel sphereSlimArcPiece :=
  sphereArcModel Decomposition.sphereId Decomposition.slimMap Decomposition.contMDiff_slimMap
    (fun z => (Decomposition.mfderiv_slimMap_bijective z).1) Decomposition.slimMap_injective

theorem range_sphereSlimArcPiece :
    range sphereSlimArcPiece.map =
      {x | -15 / 17 ≤ Decomposition.sphereHeight x ∧ Decomposition.sphereHeight x ≤ -3 / 5} := by
  rw [← Decomposition.range_slimMap]
  exact (range_sphereArcPiece Decomposition.sphereId Decomposition.slimMap Decomposition.contMDiff_slimMap
    (fun z => (Decomposition.mfderiv_slimMap_bijective z).1) Decomposition.slimMap_injective).trans
    (Set.image_id' _)

theorem image_end_sphereSlimArcModel (b : Bool) :
    sphereSlimArcPiece.map '' slimModelEnd sphereSlimArcModel b =
      {x | Decomposition.sphereHeight x = Decomposition.slimEndHeight b} := by
  rw [← Decomposition.range_slimMap_end b]
  exact (image_end_sphereArcModel Decomposition.sphereId Decomposition.slimMap Decomposition.contMDiff_slimMap
    (fun z => (Decomposition.mfderiv_slimMap_bijective z).1) Decomposition.slimMap_injective b).trans
    (Set.image_id' _)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
