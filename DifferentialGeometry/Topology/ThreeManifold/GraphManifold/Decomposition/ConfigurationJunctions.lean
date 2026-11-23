module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimLoopConfiguration
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SingletonRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimOnlyCutGeometry
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ConfigurationRowsLinks
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import DifferentialGeometry.Topology.Ehresmann.CornerTubeChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.RelativeInterior
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCornerPatch
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

def sphereJunctions :=
  junctions_of_decomposition74 sphereStageGeometry sphereCutChoice sphereCutGeometry

def sphereTubes : LabelledCornerTubes sphereJunctions :=
  labelledCornerTubes_of_decomposition74 sphereStageGeometry sphereCutChoice
    sphereCutGeometry

def slimLoopJunctions :=
  junctions_of_decomposition74 slimLoopDecompositionGeometry slimLoopCutChoice
    slimLoopCutGeometry

def slimLoopTubes : LabelledCornerTubes slimLoopJunctions :=
  labelledCornerTubes_of_decomposition74 slimLoopDecompositionGeometry slimLoopCutChoice
    slimLoopCutGeometry

theorem sphereJunctions_cover : (⋃ a, allPieces sphereCutGeometry.rows.slimPieces
    sphereCutGeometry.rows.edge sphereCutGeometry.rows.circle a) = univ :=
  sphereJunctions.cover

theorem slimLoopJunctions_cover : (⋃ a, allPieces slimLoopCutGeometry.rows.slimPieces
    slimLoopCutGeometry.rows.edge slimLoopCutGeometry.rows.circle a) = univ :=
  slimLoopJunctions.cover

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration
