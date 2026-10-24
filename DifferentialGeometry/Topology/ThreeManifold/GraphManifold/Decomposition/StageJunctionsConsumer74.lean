import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageLoopInhabitant74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageSphereInhabitant74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageTubes74

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

def sphereJunctions74 :=
  junctions_of_decomposition74 sphereStageGeometry74 sphereCutChoice74 sphereCutGeometry74

def sphereTubes74 : LabelledCornerTubes sphereJunctions74 :=
  labelledCornerTubes_of_decomposition74 sphereStageGeometry74 sphereCutChoice74
    sphereCutGeometry74

def slimLoopJunctions74 :=
  junctions_of_decomposition74 slimLoopStageGeometry74 slimLoopCutChoice74
    slimLoopCutGeometry74

def slimLoopTubes74 : LabelledCornerTubes slimLoopJunctions74 :=
  labelledCornerTubes_of_decomposition74 slimLoopStageGeometry74 slimLoopCutChoice74
    slimLoopCutGeometry74

theorem sphereJunctions74_cover : (⋃ a, allPieces sphereCutGeometry74.rows.slimPieces
    sphereCutGeometry74.rows.edge sphereCutGeometry74.rows.circle a) = univ :=
  sphereJunctions74.cover

theorem slimLoopJunctions74_cover : (⋃ a, allPieces slimLoopCutGeometry74.rows.slimPieces
    slimLoopCutGeometry74.rows.edge slimLoopCutGeometry74.rows.circle a) = univ :=
  slimLoopJunctions74.cover

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration
