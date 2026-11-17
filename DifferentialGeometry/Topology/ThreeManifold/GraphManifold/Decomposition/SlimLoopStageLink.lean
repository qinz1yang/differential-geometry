module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopConfiguration
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RowsLinkOfStageGlobal

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

def slimLoopQ (x : slimWc.Carrier) : Circle := slimLoopProjectionOnUniv ⟨x, trivial⟩

theorem slimLoop_slimLink :
    SlimLink (Equiv.refl slimWc.Carrier)
      (rowsOfDecompositionGeometry slimLoopDecompositionGeometry slimLoopCutChoice
        slimLoopCutGeometry).slim
      (fun c : Component slimLoopCutChoice.D₃ => slimLoopQ ⁻¹' c.1)
      (slimLoopQ ⁻¹' slimLoopCutChoice.D₃) := by
  have hid : StageIdent (Equiv.refl slimWc.Carrier)
      slimLoopDecompositionGeometry.slim.toSmoothSubmersion slimLoopQ
      (id : slimLoopDecompositionGeometry.slim.Base → Circle) :=
    ⟨Topology.IsEmbedding.id, fun x => rfl, fun p _ => trivial⟩
  exact slimLink_of_stage
    (rowsOfDecompositionGeometry_link slimLoopDecompositionGeometry slimLoopCutChoice
      slimLoopCutGeometry).zeroSlim hid (D₃c := slimLoopCutChoice.D₃) (image_id _)
    (Equiv.refl _) (fun c => image_id _)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration
