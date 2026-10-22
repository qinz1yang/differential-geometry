import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GFinalClosed
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.Inhabitants.ExtPortCertificateXPI

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.ExtPortXPI

theorem extport_exists_strongCertificate_of_rows_GRIM :
    Nonempty (StrongCertificate carrierW_XPI portsE_XPI) :=
  exists_strongCertificate_of_rows_GFIN extportRowsW_XPI

theorem extport_exists_strongCertificateV2_GRIM :
    Nonempty (StrongCertificate carrierW_XPI portsE_XPI) :=
  exists_strongCertificateV2_GFIN extportPrepared_XPI

theorem extport_exists_adaptedEdgeRimDataV2_GRIM :
    Nonempty (AdaptedEdgeRimDataV2 extportPrepared_XPI extportSafe_XPI) :=
  exists_adaptedEdgeRimDataV2_GRIM extportPrepared_XPI extportSafe_XPI

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0.ExtPortXPI
