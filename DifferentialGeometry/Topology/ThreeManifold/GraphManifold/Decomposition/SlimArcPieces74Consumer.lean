import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereSlim
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedSmoothCore74Consumer
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimArcPieces74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0 (slimModelEnd)
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def sphereSlimArcPiece74 : PieceEmbedding FC39P0.sphereW :=
  sphereArcPiece74 FC39P0.sphereId74 FC39P0.slimMap FC39P0.contMDiff_slimMap
    (fun z => (FC39P0.mfderiv_slimMap_bijective z).1) FC39P0.slimMap_injective

def sphereSlimArcModel74 : SlimModel sphereSlimArcPiece74 :=
  sphereArcModel74 FC39P0.sphereId74 FC39P0.slimMap FC39P0.contMDiff_slimMap
    (fun z => (FC39P0.mfderiv_slimMap_bijective z).1) FC39P0.slimMap_injective

theorem range_sphereSlimArcPiece74 :
    range sphereSlimArcPiece74.map =
      {x | -15 / 17 ≤ FC39P0.sphereHeight x ∧ FC39P0.sphereHeight x ≤ -3 / 5} := by
  rw [← FC39P0.range_slimMap]
  exact (range_sphereArcPiece74 FC39P0.sphereId74 FC39P0.slimMap FC39P0.contMDiff_slimMap
    (fun z => (FC39P0.mfderiv_slimMap_bijective z).1) FC39P0.slimMap_injective).trans
    (Set.image_id' _)

theorem image_end_sphereSlimArcModel74 (b : Bool) :
    sphereSlimArcPiece74.map '' slimModelEnd sphereSlimArcModel74 b =
      {x | FC39P0.sphereHeight x = FC39P0.slimEndHeight b} := by
  rw [← FC39P0.range_slimMap_end b]
  exact (image_end_sphereArcModel74 FC39P0.sphereId74 FC39P0.slimMap FC39P0.contMDiff_slimMap
    (fun z => (FC39P0.mfderiv_slimMap_bijective z).1) FC39P0.slimMap_injective b).trans
    (Set.image_id' _)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
