module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.LensLift
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceFormCovering
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

attribute [local instance] uliftChartedSpace isManifold_ulift

def sphericalGroupLiftStructure (G : SphericalSpaceFormGroup) :
    DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) G.manifold.ulift.{0, u}.Carrier where
  model := .spherical
  metric := Diffeomorph.pullbackMetricCross
    (sphericalMetric (sphericalSpaceFormQuotientModelOfSphericalSpaceFormGroup G))
    (uliftDiffeomorph.{0, u} (𝓡 3) G.manifold.Carrier).symm
  complete := ((sphericalMetric_complete_model_atlas
    (sphericalSpaceFormQuotientModelOfSphericalSpaceFormGroup G)).pullback
      (uliftDiffeomorph.{0, u} (𝓡 3) G.manifold.Carrier).symm).1
  atlas := ((sphericalMetric_complete_model_atlas
    (sphericalSpaceFormQuotientModelOfSphericalSpaceFormGroup G)).pullback
      (uliftDiffeomorph.{0, u} (𝓡 3) G.manifold.Carrier).symm).2
  hyperbolic_finite_volume h := by cases h

theorem sphericalGroupLiftStructure_model (G : SphericalSpaceFormGroup) :
    (sphericalGroupLiftStructure.{u} G).model = .spherical := rfl

theorem sphericalGroupLift_boundary (G : SphericalSpaceFormGroup) :
    (NoCuts.carrier G.manifold.ulift.{0, u}).model.boundary
      (NoCuts.carrier G.manifold.ulift.{0, u}).Carrier = ∅ :=
  closedCarrier_boundary_eq_empty _

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
