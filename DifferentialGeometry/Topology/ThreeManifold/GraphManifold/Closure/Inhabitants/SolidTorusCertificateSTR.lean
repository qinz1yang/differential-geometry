import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.Inhabitants.SolidTorusCornersSTR
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39StageRows74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39StageTubes74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GFinalClosed

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR

open DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTI DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

def geometry_STR : StageCutGeometry74 (stageGeometry_STR ballZeroDomainsL_STR)
    (cutChoice_STR ballZeroDomainsL_STR) where
  rows := rows_STR
  cover := cover_STR
  faces := faces_STR
  rims := rims_STR
  corners := corners_STR

theorem rows_assembled_STR : ∃ Rw : FC39RowsV2 Wc X135Radial.boundary,
    StageRowsLink74 (stageGeometry_STR ballZeroDomainsL_STR)
      (cutChoice_STR ballZeroDomainsL_STR) Rw :=
  rows_of_smooth_stage_geometry74 _ _ geometry_STR

theorem strongCertificate_STR : Nonempty (StrongCertificate Wc X135Radial.boundary) := by
  obtain ⟨Rw, -⟩ := rows_assembled_STR
  exact exists_strongCertificate_of_rows_GFIN Rw

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.SolidTorusSTR
