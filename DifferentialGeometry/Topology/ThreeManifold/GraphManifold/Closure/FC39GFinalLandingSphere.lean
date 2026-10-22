import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39GFinalLanding
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0SphereGlobalFacesV2
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0SphereJointCertificate

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

def sphereStrongCertificateOfAdapted_GFIN :
    StrongCertificate sphereW (BoundaryTori.empty sphereW) :=
  strongCertificateOfAdapted_GFIN (spherePreparedV2_GGFF sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointAdaptedEdgeRimDataV2_GGFF

theorem sphereStrongCertificateOfAdapted_GFIN_handleCount :
    sphereStrongCertificateOfAdapted_GFIN.1.handleCount = 2 :=
  rfl

theorem sphereStrongCertificateOfAdapted_GFIN_circ :
    sphereStrongCertificateOfAdapted_GFIN.1.circ = sphereStrongCertificate.1.circ :=
  rfl

theorem sphereStrongCertificateOfAdapted_GFIN_handle (h : Fin 2) :
    sphereStrongCertificateOfAdapted_GFIN.1.handle h = sphereStrongCertificate.1.handle h :=
  rfl

theorem sphereStrongCertificateOfAdapted_GFIN_rimChart (h : Fin 2) (b : Bool) :
    sphereStrongCertificateOfAdapted_GFIN.1.rimChart h b =
      sphereStrongCertificate.1.rimChart h b :=
  rfl

theorem sphereStrongCertificateOfAdapted_GFIN_handle_whole (h : Fin 2) :
    range (sphereStrongCertificateOfAdapted_GFIN.1.handle h).map =
      (spherePreparedV2_GGFF sphereJunctions).rows.edge.wholeComponent
        ((spherePreparedV2_GGFF sphereJunctions).rows.edgeModels.componentEquiv
          (.inl (sphereJointAdaptedEdgeRimDataV2_GGFF.labelled.edgeLink.handleEquiv h))) :=
  strongCertificateOfAdapted_GFIN_handle_whole (spherePreparedV2_GGFF sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointAdaptedEdgeRimDataV2_GGFF h

theorem sphere_strongCertificate_of_adapted_at_GFIN :
    Nonempty (StrongCertificate sphereW (BoundaryTori.empty sphereW)) :=
  strongCertificate_of_adapted_at_GFIN (spherePreparedV2_GGFF sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointAdaptedEdgeRimDataV2_GGFF

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
