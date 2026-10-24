import Mathlib.Topology.Separation.Hausdorff
import DifferentialGeometry.Topology.Connected.ComplementSides
import DifferentialGeometry.Topology.SphereSeparation.ComplementPair
import DifferentialGeometry.Topology.Connected.OpenEmbeddingSides

set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.Topology.SphereSeparation

theorem SphereSides.exists_image_openEmbedding
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [ConnectedSpace Y] [LocallyConnectedSpace Y] [NoncompactSpace Y]
    {S : Set X} (d : SphereSides S) {f : X → Y} (hf : _root_.Topology.IsOpenEmbedding f) :
    ∃ e : SphereSides (f '' S), e.compactSide = f '' d.compactSide :=
  ⟨d.imageOpenEmbedding hf, rfl⟩

end DifferentialGeometry.Topology.SphereSeparation
