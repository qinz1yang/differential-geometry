import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Landing
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereGlobalFaces
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereJointCertificate
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.SphereG

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def sphereStrongCertificateOfAdapted :
    StrongCertificate sphereW (BoundaryTori.empty sphereW) :=
  strongCertificateOfAdapted (spherePreparedGraphManifoldRows sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointPreparedAdaptedEdgeRimData

theorem sphereStrongCertificateOfAdapted_GFIN_handleCount :
    sphereStrongCertificateOfAdapted.1.handleCount = 2 :=
  rfl

theorem sphereStrongCertificateOfAdapted_GFIN_circ :
    sphereStrongCertificateOfAdapted.1.circ = sphereStrongCertificate.1.circ :=
  rfl

theorem sphereStrongCertificateOfAdapted_GFIN_handle (h : Fin 2) :
    sphereStrongCertificateOfAdapted.1.handle h = sphereStrongCertificate.1.handle h :=
  rfl

theorem sphereStrongCertificateOfAdapted_GFIN_rimChart (h : Fin 2) (b : Bool) :
    sphereStrongCertificateOfAdapted.1.rimChart h b =
      sphereStrongCertificate.1.rimChart h b :=
  rfl

theorem sphereStrongCertificateOfAdapted_GFIN_handle_whole (h : Fin 2) :
    range (sphereStrongCertificateOfAdapted.1.handle h).map =
      (spherePreparedGraphManifoldRows sphereJunctions).rows.edge.wholeComponent
        ((spherePreparedGraphManifoldRows sphereJunctions).rows.edgeModels.componentEquiv
          (.inl (sphereJointPreparedAdaptedEdgeRimData.labelled.edgeLink.handleEquiv h))) :=
  strongCertificateOfAdapted_GFIN_handle_whole (spherePreparedGraphManifoldRows sphereJunctions)
    (sphereSafe sphereJunctions) sphereJointPreparedAdaptedEdgeRimData h

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
