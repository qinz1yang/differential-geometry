import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageLoopInhabitant74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageRows74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStage74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

def slimLoopQ (x : slimWc.Carrier) : Circle := slimLoopProj74 ⟨x, trivial⟩

theorem slimLoop_slimLink :
    SlimLink (Equiv.refl slimWc.Carrier)
      (rowsOfStageGeometry74 slimLoopStageGeometry74 slimLoopCutChoice74
        slimLoopCutGeometry74).slim
      (fun c : Component slimLoopCutChoice74.D₃ => slimLoopQ ⁻¹' c.1)
      (slimLoopQ ⁻¹' slimLoopCutChoice74.D₃) := by
  have hid : StageIdent (Equiv.refl slimWc.Carrier)
      slimLoopStageGeometry74.slim.toStageProj74 slimLoopQ
      (id : slimLoopStageGeometry74.slim.Base → Circle) :=
    ⟨Topology.IsEmbedding.id, fun x => rfl, fun p _ => trivial⟩
  exact slimLink_of_stage
    (rowsOfStageGeometry74_link slimLoopStageGeometry74 slimLoopCutChoice74
      slimLoopCutGeometry74).zeroSlim hid (D₃c := slimLoopCutChoice74.D₃) (image_id _)
    (Equiv.refl _) (fun c => image_id _)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration
