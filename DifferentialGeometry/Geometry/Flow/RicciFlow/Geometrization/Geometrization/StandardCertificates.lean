module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.SmoothReconstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.StandardPrimes
public import DifferentialGeometry.Geometry.Thurston.StandardFactorGeometry
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Foundations

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization
universe u

def standardFactorCertificate (P : ConnectedClosedOrientedManifold.{u} 3)
    (hP : isStandardFactor P) : ThreeManifold.GeometrizationCertificate P :=
  let h := DifferentialGeometry.Geometry.standard_factor_complete_geometry P hP
  ThreeManifold.primeGeometricCertificate P (isPrime_of_isStandardFactor P hP)
    (ThreeManifold.elementaryGeometricStructure P h.choose h.choose_spec.choose h.choose_spec.choose_spec)

theorem standardFactorCertificate_factors (P : ConnectedClosedOrientedManifold.{u} 3)
    (hP : isStandardFactor P) : (standardFactorCertificate P hP).primeData.factors = [P] := rfl

theorem standardFactorCertificate_no_tori (P : ConnectedClosedOrientedManifold.{u} 3)
    (hP : isStandardFactor P) (i : Fin (standardFactorCertificate P hP).primeData.factors.length) :
    ((standardFactorCertificate P hP).geometricFactors i).boundary.count = 0 := by
  fin_cases i
  rfl

theorem standardFactorEndpoints : ThreeManifold.StandardFactorEndpoints.{u} :=
  fun P hP => ⟨standardFactorCertificate P hP⟩

theorem geometrizes_of_isStandardFactor (P : ConnectedClosedOrientedManifold.{u} 3)
    (h : isStandardFactor P) : ThreeManifold.Geometrizes P := standardFactorEndpoints P h

theorem geometrizes_of_isPoincareStandard (P : ConnectedClosedOrientedManifold.{u} 3)
    (h : isPoincareStandard P.Carrier) : ThreeManifold.Geometrizes P :=
  geometrizes_of_poincareStandard standardFactorEndpoints P h

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization
