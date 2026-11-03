module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RegularSublevelAtlas

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

structure PieceFold (W : CompactCarrier.{u}) where
  Piece : Type u
  [topology : TopologicalSpace Piece]
  [charts : ChartedSpace (EuclideanHalfSpace 3) Piece]
  [manifold : IsManifold (𝓡∂ 3) ∞ Piece]
  [compact : CompactSpace Piece]
  [hausdorff : T2Space Piece]
  [secondCountable : SecondCountableTopology Piece]
  [connected : ConnectedSpace Piece]
  map : Piece → W.Carrier
  smooth : ContMDiff (𝓡∂ 3) W.model ∞ map
  mfderiv_bijective : ∀ q, Bijective (mfderiv (𝓡∂ 3) W.model map q)

attribute [instance] PieceFold.topology PieceFold.charts PieceFold.manifold PieceFold.compact
  PieceFold.hausdorff PieceFold.secondCountable PieceFold.connected

structure PieceEmbedding (W : CompactCarrier.{u}) extends PieceFold W where
  injective : Injective map

namespace PieceFold

variable {W : CompactCarrier.{u}} (P : PieceFold W)

theorem continuous_map : Continuous P.map :=
  P.smooth.continuous

theorem mdifferentiable_map : MDifferentiable (𝓡∂ 3) W.model P.map :=
  P.smooth.mdifferentiable (by simp)

protected theorem isCompact_range : IsCompact (range P.map) :=
  _root_.isCompact_range P.continuous_map

theorem isClosed_range : IsClosed (range P.map) :=
  P.isCompact_range.isClosed

protected theorem isConnected_range : IsConnected (range P.map) :=
  _root_.isConnected_range P.continuous_map

theorem range_nonempty : (range P.map).Nonempty :=
  Set.range_nonempty P.map

def pullbackOrientation : ManifoldOrientation (𝓡∂ 3) P.Piece 3 :=
  DifferentialGeometry.Topology.Manifold.manifoldOrientationPullback (𝓡∂ 3) W.model
    finrank_euclideanSpace_fin P.map P.smooth P.mfderiv_bijective W.orientation

theorem orientation_map_pullbackOrientation (q : P.Piece) :
    Orientation.map (Fin 3)
      (DifferentialGeometry.Topology.Manifold.differentialEquivOfBijective (𝓡∂ 3) W.model P.map
        P.mfderiv_bijective q).toLinearEquiv (P.pullbackOrientation.orientation q) =
      W.orientation.orientation (P.map q) :=
  DifferentialGeometry.Topology.Manifold.orientation_map_manifoldOrientationPullback (𝓡∂ 3)
    W.model finrank_euclideanSpace_fin P.map P.smooth P.mfderiv_bijective W.orientation q

end PieceFold

namespace PieceEmbedding

variable {W : CompactCarrier.{u}} (P : PieceEmbedding W)

theorem isClosedEmbedding_map : Topology.IsClosedEmbedding P.map :=
  P.continuous_map.isClosedEmbedding P.injective

def homeomorphRange : P.Piece ≃ₜ range P.map :=
  P.isClosedEmbedding_map.isEmbedding.toHomeomorph

theorem homeomorphRange_apply (q : P.Piece) : (P.homeomorphRange q : W.Carrier) = P.map q :=
  rfl

end PieceEmbedding

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
