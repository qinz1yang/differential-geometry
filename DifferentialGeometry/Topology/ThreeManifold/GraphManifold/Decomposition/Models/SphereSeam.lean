module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Seams
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FibrePlugCapping

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_standardSphereSeam :
    ∃ W : CompactCarrier.{u}, W.kind = .withBoundary ∧ Nonempty (SphereSeam W) := by
  have h := exists_fibrePlugCapping.{u}
  have hd := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  exact ⟨h.choose, hd.choose_spec.1,
    ⟨⟨hd.choose, hd.choose_spec.2.2.2.2.1, hd.choose_spec.2.2.2.2.2.1⟩⟩⟩

def standardSphereSeamCarrier : CompactCarrier.{u} := exists_standardSphereSeam.choose

def standardSphereSeam : SphereSeam standardSphereSeamCarrier.{u} :=
  exists_standardSphereSeam.choose_spec.2.some

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
