module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SingletonLinks

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

instance configurationConnected (b : Bool) : ConnectedSpace (configurationW b).Carrier :=
  (configurationQ b).connected

instance zeroWConnected : ConnectedSpace zeroW.Carrier := standardThreeSphere.connected

instance slimWConnected : ConnectedSpace slimW.Carrier := sphereTwoTimesCircleLift.connected

theorem configurationInhabitants (b : Bool) :
    Nonempty (Rows (configurationW b) (Geometrization.GraphPresentation.BoundaryTori.empty (configurationW b))) ∧
      Nonempty (Prepared (configurationW b) (Geometrization.GraphPresentation.BoundaryTori.empty (configurationW b))) ∧
      Nonempty (AdaptedEdgeRimData (configurationPrepared b) (configurationSafe b)) ∧
      Nonempty (StrongCertificate (configurationW b) (Geometrization.GraphPresentation.BoundaryTori.empty (configurationW b))) :=
  ⟨⟨configurationRows b⟩, ⟨configurationPrepared b⟩, ⟨configurationAdapted b⟩,
    ⟨configurationStrong b⟩⟩

theorem configurationStrong_same_vertex (b : Bool)
    (k : Fin (configurationStrong b).1.vertexCount) :
    (configurationStrong b).1.vertex k =
      (configurationPrepared b).rows.rowVertex ((configurationVertexLink b).index k) :=
  (configurationVertexLink b).vertex_eq k

theorem configurationStrong_same_adapted (b : Bool) :
    (configurationStrong b).1.handle = (configurationAdapted b).edges.handle ∧
      (configurationStrong b).1.rimChart = (configurationAdapted b).rims.rimChart ∧
      (configurationStrong b).1.circ = (configurationAdapted b).circ :=
  ⟨rfl, rfl, rfl⟩

theorem configurationCatalogueEmpty (b : Bool) :
    IsEmpty (Σ v : Fin (configurationStrong b).1.vertexCount,
      ModelBoundaryFace ((configurationStrong b).1.vertex v).piece) :=
  configurationModelCatalogueEmpty b

theorem configurationCounts (b : Bool) :
    (configurationRows b).zero.count + (configurationRows b).slim.count = 1 ∧
      (configurationStrong b).1.vertexCount = 1 ∧
      (configurationStrong b).1.faceCount = 0 ∧
      (configurationStrong b).1.handleCount = 0 ∧
      (configurationStrong b).1.torusSeamCount = 0 ∧
      (configurationStrong b).1.sphereSeamCount = 0 ∧
      (configurationStrong b).1.circ.cornerCount = 0 := by
  cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem configuration (b : Bool) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (configurationW b)) ∨
      (configurationW b).model.boundary (configurationW b).Carrier = ∅ ∧
        ∃ g : SmoothRiemannianMetric (configurationW b).model (configurationW b).Carrier,
          DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow g 0 :=
  exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct
    (configurationW b) (configurationStrong b).1 (configurationStrong b).2

theorem zeroClosedZeroBranch : zeroW.model.boundary zeroW.Carrier = ∅ ∧
    ∃ g : SmoothRiemannianMetric zeroW.model zeroW.Carrier,
      DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow g 0 :=
  zeroStrong.1.boundary_eq_empty_and_exists_nonneg_of_closedZero
    ⟨(0 : Fin 1), zeroClosedPiece, rfl⟩

theorem slimCircleBranch : Nonempty (Geometrization.GraphPresentation.RawGraphPresentation slimW) :=
  slimStrong.1.nonempty_rawGraphPresentation_of_slimCircle
    ⟨(0 : Fin 1), slimPiece, slimProjection, slimProjection_smooth,
      slimProjection_submersion, slimFibre, wholePiece_boundary sphereTwoTimesCircleLift, rfl⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
