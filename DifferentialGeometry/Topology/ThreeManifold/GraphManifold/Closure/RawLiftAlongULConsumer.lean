import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.RawLiftAlongUL
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.LensLift

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

private theorem liftAlong_UL_components_count {W₀ : CompactCarrier.{0}} {W : CompactCarrier.{1}}
    (G : RawGraphPresentation.{0} W₀) (ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier)
    (hψ : ψ.preservesOrientation W₀.orientation W.orientation) :
    (G.liftAlong_UL ψ hψ).components.count = G.components.count := rfl

private theorem liftAlong_UL_pairing_count {W₀ : CompactCarrier.{0}} {W : CompactCarrier.{1}}
    (G : RawGraphPresentation.{0} W₀) (ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier)
    (hψ : ψ.preservesOrientation W₀.orientation W.orientation) :
    (G.liftAlong_UL ψ hψ).pairing.count = G.pairing.count := rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
