module

public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Decomposition

@[expose] public section

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u

theorem preimage_val_subset_componentInterior {Q : CompactCarrier.{u}} {DQ : Q.Components}
    {i : Fin DQ.count} {A : Set Q.Carrier} (hA : A ⊆ Q.interior) :
    (Subtype.val ⁻¹' A : Set (componentCarrier Q DQ i).Carrier) ⊆
      (componentCarrier Q DQ i).interior :=
  fun _ hx => (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val
    (I := Q.model) (u := DQ.piece i)).mpr (hA hx)

end DifferentialGeometry.Topology
