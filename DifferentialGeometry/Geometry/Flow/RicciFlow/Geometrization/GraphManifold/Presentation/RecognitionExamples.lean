module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.LoopCertificateRawPresentation
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SingletonConfiguration
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Presentation.RecognitionApplications

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

open Decomposition Decomposition.Configuration Decomposition.LoopCycle

theorem row_configuration_closedGeometric (b : Bool) :
    Nonempty (RawGraphPresentation (configurationW b)) ∨
      ((configurationW b).model.boundary (configurationW b).Carrier = ∅ ∧
        ∃ G : DifferentialGeometry.Geometry.GeometricStructure (configurationW b).model
            (configurationW b).Carrier,
          G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  exists_rawGraphPresentation_or_closedGeometric_of_rimProduct.{0} (configurationW b)
    (configurationStrong b).1 (configurationStrong b).2

theorem row_zero_closedGeometric :
    Nonempty (RawGraphPresentation zeroW) ∨
      (zeroW.model.boundary zeroW.Carrier = ∅ ∧
        ∃ G : DifferentialGeometry.Geometry.GeometricStructure zeroW.model zeroW.Carrier,
          G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  exists_rawGraphPresentation_or_closedGeometric_of_rimProduct.{0} zeroW zeroStrong.1
    zeroStrong.2

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
