module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeComponentModelExistence
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem stageEdgeBundle_models (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (F : EdgeCutFacts A D) : Nonempty (EdgeComponentModels (edgeBundleOfCut A D F)) :=
  (edgeBundleOfCut A D F).exists_edgeComponentModels

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
