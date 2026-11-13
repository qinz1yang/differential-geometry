module

public import DifferentialGeometry.Geometry.Boundary.InteriorCompletion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology ENNReal
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] interiorCharted interiorManifold

attribute [local instance] DifferentialGeometry.Geometry.Collapse.connectedSpace_pieceInterior_top

structure BoundaryCompletion (W : CompactCarrier.{0}) [ConnectedSpace W.Carrier]
    (g : SmoothRiemannianMetric W.model W.Carrier) where
  metric : SmoothRiemannianMetric 𝓘(ℝ, E3) (W.pieceInterior ⊤)
  agree : Set (W.pieceInterior ⊤)
  isOpen_agree : IsOpen agree
  far_subset_agree :
    {x : W.pieceInterior ⊤ | ENNReal.ofReal 4 ≤ distanceToBoundary W g x} ⊆ agree
  inner_eq_on_agree : ∀ x ∈ agree, metric.inner x = (pieceInteriorMetric W g ⊤).inner x
  inner_le : ∀ (x : W.pieceInterior ⊤) (v : TangentSpace 𝓘(ℝ, E3) x),
    (pieceInteriorMetric W g ⊤).inner x v v ≤ metric.inner x v v
  complete : @CompleteSpace (W.pieceInterior ⊤) (inducedMetricSpace metric).toUniformSpace

end DifferentialGeometry.Geometry.Collapse
