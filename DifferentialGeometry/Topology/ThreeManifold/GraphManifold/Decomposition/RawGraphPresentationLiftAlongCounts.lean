module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawGraphPresentationLiftAlong

public section

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.RawGraphPresentation

theorem liftAlong_components_count {W₀ : CompactCarrier.{0}} {W : CompactCarrier.{1}}
    (G : RawGraphPresentation.{0} W₀) (ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier)
    (hψ : ψ.preservesOrientation W₀.orientation W.orientation) :
    (G.liftAlong ψ hψ).components.count = G.components.count := rfl

theorem liftAlong_pairing_count {W₀ : CompactCarrier.{0}} {W : CompactCarrier.{1}}
    (G : RawGraphPresentation.{0} W₀) (ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier)
    (hψ : ψ.preservesOrientation W₀.orientation W.orientation) :
    (G.liftAlong ψ hψ).pairing.count = G.pairing.count := rfl

end DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.RawGraphPresentation
