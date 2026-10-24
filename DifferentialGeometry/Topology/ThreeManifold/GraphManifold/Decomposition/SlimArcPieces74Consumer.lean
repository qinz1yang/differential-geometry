import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereSlim
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SelectedSmoothCore74Consumer
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimArcPieces74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition (slimModelEnd)
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def sphereSlimArcPiece74 : PieceEmbedding Decomposition.sphereW :=
  sphereArcPiece74 Decomposition.sphereId74 Decomposition.slimMap Decomposition.contMDiff_slimMap
    (fun z => (Decomposition.mfderiv_slimMap_bijective z).1) Decomposition.slimMap_injective

def sphereSlimArcModel74 : SlimModel sphereSlimArcPiece74 :=
  sphereArcModel74 Decomposition.sphereId74 Decomposition.slimMap Decomposition.contMDiff_slimMap
    (fun z => (Decomposition.mfderiv_slimMap_bijective z).1) Decomposition.slimMap_injective

theorem range_sphereSlimArcPiece74 :
    range sphereSlimArcPiece74.map =
      {x | -15 / 17 ≤ Decomposition.sphereHeight x ∧ Decomposition.sphereHeight x ≤ -3 / 5} := by
  rw [← Decomposition.range_slimMap]
  exact (range_sphereArcPiece74 Decomposition.sphereId74 Decomposition.slimMap Decomposition.contMDiff_slimMap
    (fun z => (Decomposition.mfderiv_slimMap_bijective z).1) Decomposition.slimMap_injective).trans
    (Set.image_id' _)

theorem image_end_sphereSlimArcModel74 (b : Bool) :
    sphereSlimArcPiece74.map '' slimModelEnd sphereSlimArcModel74 b =
      {x | Decomposition.sphereHeight x = Decomposition.slimEndHeight b} := by
  rw [← Decomposition.range_slimMap_end b]
  exact (image_end_sphereArcModel74 Decomposition.sphereId74 Decomposition.slimMap Decomposition.contMDiff_slimMap
    (fun z => (Decomposition.mfderiv_slimMap_bijective z).1) Decomposition.slimMap_injective b).trans
    (Set.image_id' _)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
