module

public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.SpaceFormCovering
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawUniverseLift
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.LensSpacePresentation
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section Lens

variable (p : ℕ) [NeZero p] (q : ℤ) (hpq : IsCoprime (p : ℤ) q)

abbrev lensSpaceLift : ConnectedClosedOrientedManifold.{u} 3 :=
  (lensSpaceFormGroup p q hpq).manifold.ulift.{0, u}

def lensSpaceLiftRawGraphPresentation :
    Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier (lensSpaceLift.{u} p q hpq)) :=
  GraphManifold.Decomposition.raw.{u} _ (lensSpaceRawGraphPresentation p q hpq)

theorem lensSpaceLiftRawGraphPresentation_counts :
    (lensSpaceLiftRawGraphPresentation.{u} p q hpq).components.count = 2 ∧
      (lensSpaceLiftRawGraphPresentation.{u} p q hpq).pairing.count = 1 ∧
      (lensSpaceLiftRawGraphPresentation.{u} p q hpq).externalCount = 0 := by
  exact ⟨rfl, rfl, rfl⟩

theorem lensSpaceLiftRawGraphPresentation_matching_eq :
    (lensSpaceLiftRawGraphPresentation.{u} p q hpq).pairing.matching (0 : Fin 1) =
      linearTorusDiffeomorph (lensMatrixUnit p q hpq) := by
  rfl

theorem exists_rawGraphPresentation_of_lensSpaceLift_diffeomorph {W : CompactCarrier.{u}}
    (e : W.Carrier ≃ₘ⟮W.model, 𝓡 3⟯ (lensSpaceLift.{u} p q hpq).Carrier) :
    ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W,
      G.components.count = 2 ∧ G.pairing.count = 1 ∧ G.externalCount = 0 := by
  obtain ⟨G, he, hc, hp, -⟩ :=
    Geometrization.exists_rawGraphPresentation_of_carrierDiffeomorph
      (lensSpaceLiftRawGraphPresentation.{u} p q hpq) e.symm
  obtain ⟨hc₀, hp₀, he₀⟩ := lensSpaceLiftRawGraphPresentation_counts.{u} p q hpq
  exact ⟨G, hc.trans hc₀, hp.trans hp₀, he.trans he₀⟩

end Lens

section SphericalGroupLift

open DifferentialGeometry.Geometry

attribute [local instance] uliftChartedSpace isManifold_ulift

def sphericalGroupLiftStructure (G : SphericalSpaceFormGroup) :
    DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) G.manifold.ulift.{0, u}.Carrier where
  model := .spherical
  metric := DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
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
    (Geometrization.carrier G.manifold.ulift.{0, u}).model.boundary
      (Geometrization.carrier G.manifold.ulift.{0, u}).Carrier = ∅ :=
  closedCarrier_boundary_eq_empty _

end SphericalGroupLift

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
