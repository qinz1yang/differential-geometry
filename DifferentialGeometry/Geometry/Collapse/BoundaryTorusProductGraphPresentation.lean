module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport
public import DifferentialGeometry.Geometry.Collapse.BoundaryParameterThresholds
public import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryPairData

@[expose] public section

set_option autoImplicit false


open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DifferentialGeometry.Geometry.Collapse


universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] BoundaryStandingSequence.conn

theorem exists_labelled_raw_graph_presentation_of_torus_product {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ)
    (D : Diffeomorph (torusModel.prod (𝓡∂ 1)) W.model (Topology.Torus × Icc (0 : ℝ) 1) W.Carrier ∞) :
    ∃ G : RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
      ∀ i, Set.range (G.external.torusMap (e i)) = B.component i := by
  obtain ⟨G, -⟩ := exists_rawGraphPresentation_of_torusProduct_diffeomorph
    (annulusCircleCarrierDiffeomorphTorusInterval.{u}.trans D)
  exact ⟨G, G.external_matching B⟩

end DifferentialGeometry.Geometry.Collapse
