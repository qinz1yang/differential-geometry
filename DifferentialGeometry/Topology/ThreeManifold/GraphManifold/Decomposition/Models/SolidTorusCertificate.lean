module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Closed
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DecompositionRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SolidTorusCorners

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorusBall DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def geometry : CutGeometry (stageGeometry ballZeroDomainsL)
    (cutChoice ballZeroDomainsL) where
  rows := rows
  cover := cover
  faces := faces
  rims := rims
  corners := corners

theorem rows_assembled : ∃ Rw : Rows Wc RadialBand.boundary,
    RowsDecompositionLink (stageGeometry ballZeroDomainsL)
      (cutChoice ballZeroDomainsL) Rw :=
  rows_of_smooth_stage_geometry74 _ _ geometry

theorem strongCertificate : Nonempty (StrongCertificate Wc RadialBand.boundary) := by
  obtain ⟨Rw, -⟩ := rows_assembled
  exact exists_strongCertificate_of_rows Rw

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SolidTorus
