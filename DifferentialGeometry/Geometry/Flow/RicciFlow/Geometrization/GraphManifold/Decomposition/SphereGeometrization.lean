import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereJointCertificate
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRawGraphPresentation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Refinement
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ThresholdDisjunctive

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem sphere_raw_or_closedGeometric :
    Nonempty (RawGraphPresentation sphereW) ∨
      (sphereW.model.boundary sphereW.Carrier = ∅ ∧
        ∃ G : DifferentialGeometry.Geometry.GeometricStructure sphereW.model sphereW.Carrier,
          G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  DifferentialGeometry.Geometry.Collapse.raw_or_closedGeometric_of_raw_or_aux_nonneg sphereW
    sphere_rawGraphPresentation_or_boundaryless_nonnegativeSectionalCurvature

theorem sphere_geometrizes : Geometrizes standardThreeSphereLift.{0} := by
  obtain ⟨G⟩ := DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.sphereStrongCertificate_raw
  exact geometrizes_of_rawGraphPresentation standardThreeSphereLift.{0} G

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
