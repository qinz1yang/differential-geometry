import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeComponentModelsEIM
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FC39StageGeometryH74

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem edgeBundle74_models (A : SmoothStageGeometry74 W E) (D : StageCutChoice74 A)
    (F : EdgeCutFacts74 A D) : Nonempty (EdgeComponentModels (edgeBundle74 A D F)) :=
  (edgeBundle74 A D F).exists_edgeComponentModels

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
