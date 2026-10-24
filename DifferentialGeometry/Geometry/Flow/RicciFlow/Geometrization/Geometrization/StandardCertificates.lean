import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Geometrization.SmoothReconstruction
import DifferentialGeometry.Geometry.Thurston.StandardFactorGeometry
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.StandardPrimes
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.StandardCertificates
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SmoothReconstruction

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold
universe u

def standardFactorCertificate (P : ConnectedClosedOrientedManifold.{u} 3)
    (hP : isStandardFactor P) : GeometrizationCertificate P :=
  let h := DifferentialGeometry.Geometry.standard_factor_complete_geometry P hP
  primeGeometricCertificate P (isPrime_of_isStandardFactor P hP)
    (elementaryGeometricStructure P h.choose h.choose_spec.choose h.choose_spec.choose_spec)

theorem standardFactorCertificate_factors (P : ConnectedClosedOrientedManifold.{u} 3)
    (hP : isStandardFactor P) : (standardFactorCertificate P hP).primeData.factors = [P] := rfl

theorem standardFactorCertificate_no_tori (P : ConnectedClosedOrientedManifold.{u} 3)
    (hP : isStandardFactor P) (i : Fin (standardFactorCertificate P hP).primeData.factors.length) :
    ((standardFactorCertificate P hP).geometricFactors i).boundary.count = 0 := by
  fin_cases i
  rfl

theorem standardFactorEndpoints : StandardFactorEndpoints.{u} :=
  fun P hP => ⟨standardFactorCertificate P hP⟩

theorem geometrizes_of_isStandardFactor (P : ConnectedClosedOrientedManifold.{u} 3)
    (h : isStandardFactor P) : Geometrizes P := standardFactorEndpoints P h

theorem geometrizes_of_isPoincareStandard (P : ConnectedClosedOrientedManifold.{u} 3)
    (h : isPoincareStandard P.Carrier) : Geometrizes P :=
  geometrizes_of_poincareStandard standardFactorEndpoints P h

end DifferentialGeometry.Topology.ThreeManifold
