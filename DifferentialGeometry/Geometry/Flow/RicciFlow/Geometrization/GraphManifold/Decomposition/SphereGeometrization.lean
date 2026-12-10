module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRawGraphPresentation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ThresholdDisjunctive

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Decomposition

theorem sphere_raw_or_closedGeometric :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation GraphManifold.Decomposition.sphereW) ∨
      (GraphManifold.Decomposition.sphereW.model.boundary GraphManifold.Decomposition.sphereW.Carrier = ∅ ∧
        ∃ G : DifferentialGeometry.Geometry.GeometricStructure GraphManifold.Decomposition.sphereW.model GraphManifold.Decomposition.sphereW.Carrier,
          G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.raw_or_closedGeometric_of_raw_or_aux_nonneg GraphManifold.Decomposition.sphereW
    GraphManifold.Decomposition.sphere_rawGraphPresentation_or_boundaryless_nonnegativeSectionalCurvature

theorem sphere_geometrizes : Geometrizes standardThreeSphereLift.{0} := by
  obtain ⟨G⟩ := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.sphereStrongCertificate_raw
  exact geometrizes_of_rawGraphPresentation standardThreeSphereLift.{0} G

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Decomposition
