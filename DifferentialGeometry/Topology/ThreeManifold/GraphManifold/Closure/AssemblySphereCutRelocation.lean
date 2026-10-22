import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblySphereCutCapped
import DifferentialGeometry.Topology.Manifold.InteriorBoundary

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def capRelocationTarget {Q : CompactCarrier.{u}} (R : RawGraphPresentation Q)
    (j : Fin R.components.count) (b : (R.fibration j).base.Carrier) : Set Q.Carrier :=
  (R.reconstruction ∘ R.pairing.quotientMap) ''
    ((Subtype.val '' (TopologicalSpace.Opens.comap (R.fibration j).projection
        ((R.fibration j).neighborhood b) : Set (R.components.piece j))) ∩
      (R.cutCarrier.interior : Set R.cutCarrier.Carrier))

theorem isOpen_fibreDomain {Q : CompactCarrier.{u}} (R : RawGraphPresentation Q)
    (j : Fin R.components.count) (b : (R.fibration j).base.Carrier) :
    IsOpen (Subtype.val '' (TopologicalSpace.Opens.comap (R.fibration j).projection
        ((R.fibration j).neighborhood b) : Set (R.components.piece j))) :=
  (R.components.piece j).isOpen.isOpenMap_subtype_val _
    (TopologicalSpace.Opens.comap (R.fibration j).projection
      ((R.fibration j).neighborhood b)).isOpen

theorem isOpen_image_reconstruction_of_subset_interior {Q : CompactCarrier.{u}}
    (R : RawGraphPresentation Q) {O : Set R.cutCarrier.Carrier} (hO : IsOpen O)
    (hOI : O ⊆ R.cutCarrier.interior) :
    IsOpen ((R.reconstruction ∘ R.pairing.quotientMap) '' O) := by
  have heq : (R.reconstruction ∘ R.pairing.quotientMap) '' O =
      Subtype.val '' (R.interiorDiffeomorph '' (Subtype.val ⁻¹' O)) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨R.interiorDiffeomorph ⟨x, hOI hx⟩, ⟨⟨x, hOI hx⟩, hx, rfl⟩, ?_⟩
      exact R.interior_map ⟨x, hOI hx⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.val, hx, (R.interior_map x).symm⟩
  rw [heq]
  exact R.interiorImage.isOpen.isOpenMap_subtype_val _
    (R.interiorDiffeomorph.toHomeomorph.isOpenMap _ (hO.preimage continuous_subtype_val))

theorem isOpen_capRelocationTarget {Q : CompactCarrier.{u}} (R : RawGraphPresentation Q)
    (j : Fin R.components.count) (b : (R.fibration j).base.Carrier) :
    IsOpen (capRelocationTarget R j b) :=
  isOpen_image_reconstruction_of_subset_interior R
    ((isOpen_fibreDomain R j b).inter R.cutCarrier.interior.isOpen) inter_subset_right

theorem capRelocationTarget_nonempty {Q : CompactCarrier.{u}} (R : RawGraphPresentation Q)
    (j : Fin R.components.count) (b : (R.fibration j).base.Carrier) :
    (capRelocationTarget R j b).Nonempty := by
  obtain ⟨x, hx⟩ := (R.fibration j).surjective b
  have hxA : x.val ∈ Subtype.val '' (TopologicalSpace.Opens.comap (R.fibration j).projection
      ((R.fibration j).neighborhood b) : Set (R.components.piece j)) := by
    refine ⟨x, ?_, rfl⟩
    change (R.fibration j).projection x ∈ (R.fibration j).neighborhood b
    rw [hx]
    exact (R.fibration j).mem_neighborhood b
  obtain ⟨y, hy⟩ := (ModelWithCorners.dense_interior R.cutCarrier.model).inter_open_nonempty _
    (isOpen_fibreDomain R j b) ⟨_, hxA⟩
  exact ⟨_, y, hy, rfl⟩

theorem capRelocationTarget_inter_interior_nonempty {Q : CompactCarrier.{u}}
    (R : RawGraphPresentation Q) (j : Fin R.components.count)
    (b : (R.fibration j).base.Carrier) :
    (capRelocationTarget R j b ∩ Q.interior).Nonempty :=
  (ModelWithCorners.dense_interior Q.model).inter_open_nonempty _
    (isOpen_capRelocationTarget R j b) (capRelocationTarget_nonempty R j b)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
