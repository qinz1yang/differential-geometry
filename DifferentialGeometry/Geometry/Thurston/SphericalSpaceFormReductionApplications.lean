import DifferentialGeometry.Geometry.Thurston.CyclicSphericalRaw
import DifferentialGeometry.Geometry.Thurston.SphericalSpaceFormReduction
import DifferentialGeometry.Geometry.Thurston.QuaternionPrismConjugateRaw

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.SphericalSpaceFormReduction
open DifferentialGeometry.Geometry.QuaternionPrism
open scoped Manifold ContDiff

attribute [local instance] uliftChartedSpace isManifold_ulift

universe u

namespace DifferentialGeometry.Geometry.SphericalSpaceFormReductionApplications

theorem reduction_on_spaceForm_carrier (H : SphericalSpaceFormGroup) :
    ∃ H' : SphericalSpaceFormGroup,
      Nonempty ((NoCuts.carrier H.manifold.ulift.{0, u}).Carrier ≃ₘ⟮
        (NoCuts.carrier H.manifold.ulift.{0, u}).model, 𝓡 3⟯ H'.manifold.Carrier) :=
  exists_sphericalSpaceForm_diffeomorph_of_sphericalStructure
    (NoCuts.carrier H.manifold.ulift.{0, u}) (sphericalGroupLift_boundary.{u} H)
    (sphericalGroupLiftStructure.{u} H) (sphericalGroupLiftStructure_model.{u} H)

theorem cyclicCarrier_raw_via_reduction (H : SphericalSpaceFormGroup)
    (hcyc : IsCyclic H.group) :
    Nonempty (RawGraphPresentation (NoCuts.carrier H.manifold.ulift.{0, u})) :=
  nonempty_rawGraphPresentation_of_diffeomorph_spaceForm_known.{u}
    (NoCuts.carrier H.manifold.ulift.{0, u}) H (Or.inl hcyc)
    (uliftDiffeomorph.{0, u} (𝓡 3) H.manifold.Carrier).symm

end DifferentialGeometry.Geometry.SphericalSpaceFormReductionApplications
