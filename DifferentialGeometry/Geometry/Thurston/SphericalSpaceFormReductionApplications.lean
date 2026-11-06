module

public import DifferentialGeometry.Geometry.Thurston.CyclicSphericalRaw
public import DifferentialGeometry.Geometry.Thurston.SphericalSpaceFormReduction
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Order.Notation

@[expose] public section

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

end DifferentialGeometry.Geometry.SphericalSpaceFormReductionApplications
