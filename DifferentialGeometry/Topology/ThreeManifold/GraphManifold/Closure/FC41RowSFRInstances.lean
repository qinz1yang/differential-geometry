import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC41RowSFRApplications
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0SphereE2E
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0LoopL1E2E
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0SingletonE2E

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

open FC39P0 FC39P0.X136 FC39P0.X137

theorem fc41_row_sphere_raw_SFR : Nonempty (RawGraphPresentation sphereW) :=
  nonempty_rawGraphPresentation_of_fc41_row_SFR.{0} sphereW sphereStrongCertificate.1
    sphereStrongCertificate_vertex_ne_closedZero_E2E sphereStrongCertificate.2

theorem fc41_row_sphere_closedGeometric_SFR :
    Nonempty (RawGraphPresentation sphereW) ∨
      (sphereW.model.boundary sphereW.Carrier = ∅ ∧
        ∃ G : DifferentialGeometry.Geometry.GeometricStructure sphereW.model sphereW.Carrier,
          G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  exists_rawGraphPresentation_or_closedGeometric_of_fc41_row_SFR.{0} sphereW
    sphereStrongCertificate.1 sphereStrongCertificate.2

theorem fc41_row_loop_raw_SFR :
    Nonempty (RawGraphPresentation (NoCuts.carrier standardThreeSphereLift.{0})) :=
  nonempty_rawGraphPresentation_of_fc41_row_SFR.{0} (NoCuts.carrier standardThreeSphereLift.{0})
    loopActualCertificate vertex_ne_closedZero loopActualStrongCertificate.property

theorem fc41_row_configuration_closedGeometric_SFR (b : Bool) :
    Nonempty (RawGraphPresentation (configurationW b)) ∨
      ((configurationW b).model.boundary (configurationW b).Carrier = ∅ ∧
        ∃ G : DifferentialGeometry.Geometry.GeometricStructure (configurationW b).model
            (configurationW b).Carrier,
          G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  exists_rawGraphPresentation_or_closedGeometric_of_fc41_row_SFR.{0} (configurationW b)
    (configurationStrong b).1 (configurationStrong b).2

theorem fc41_row_zero_closedGeometric_SFR :
    Nonempty (RawGraphPresentation zeroW) ∨
      (zeroW.model.boundary zeroW.Carrier = ∅ ∧
        ∃ G : DifferentialGeometry.Geometry.GeometricStructure zeroW.model zeroW.Carrier,
          G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  exists_rawGraphPresentation_or_closedGeometric_of_fc41_row_SFR.{0} zeroW zeroStrong.1
    zeroStrong.2

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
