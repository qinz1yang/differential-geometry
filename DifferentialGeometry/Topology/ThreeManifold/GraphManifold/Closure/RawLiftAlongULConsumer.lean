import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.RawLiftAlongUL
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.LensLift

/-!
# Consumers of `RawGraphPresentation.liftAlong_UL` (lane S-ULIFT, G1)

The lift along the ULift diffeomorphism of a closed oriented manifold, applied to an arbitrary raw
presentation and to the lens space presentation (a presentation with two components and one
gluing torus), at universe `1`.
-/

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology GC.Endpoint
open scoped Manifold ContDiff

namespace GC.GraphManifold

/-- The universe lift `RawGraphPresentation.liftAlong_UL` keeps the number of components. -/
private theorem liftAlong_UL_components_count {W₀ : CompactCarrier.{0}} {W : CompactCarrier.{1}}
    (G : RawGraphPresentation.{0} W₀) (ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier)
    (hψ : ψ.preservesOrientation W₀.orientation W.orientation) :
    (G.liftAlong_UL ψ hψ).components.count = G.components.count := rfl

/-- The universe lift `RawGraphPresentation.liftAlong_UL` keeps the number of gluing tori. -/
private theorem liftAlong_UL_pairing_count {W₀ : CompactCarrier.{0}} {W : CompactCarrier.{1}}
    (G : RawGraphPresentation.{0} W₀) (ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier)
    (hψ : ψ.preservesOrientation W₀.orientation W.orientation) :
    (G.liftAlong_UL ψ hψ).pairing.count = G.pairing.count := rfl

/-- Raw presentations of closed manifolds transport from universe `0` to every universe. -/
example (M : ConnectedClosedOrientedManifold.{0} 3) (G : RawGraphPresentation (NoCuts.carrier M)) :
    Nonempty (RawGraphPresentation (NoCuts.carrier M.ulift.{0, 1})) :=
  nonempty_rawGraphPresentation_transport_universe
    (W₀ := NoCuts.carrier M) (W := NoCuts.carrier M.ulift.{0, 1})
    (ClosedOrientedManifold.uliftDiffeomorph M.toClosedOrientedManifold)
    (ClosedOrientedManifold.uliftDiffeomorph_preservesOrientation M.toClosedOrientedManifold)
    ⟨G⟩

/-- A concrete inhabitant: the lens space presentation lifted to universe `1` has two components,
one gluing torus and no external torus. -/
example (p : ℕ) [NeZero p] (q : ℤ) (hpq : IsCoprime (p : ℤ) q) :
    let M := (GC.Seifert.lensSpaceFormGroup p q hpq).manifold
    let G := (lensSpaceRawGraphPresentation p q hpq).liftAlong_UL
      (W := NoCuts.carrier M.ulift.{0, 1})
      (ClosedOrientedManifold.uliftDiffeomorph M.toClosedOrientedManifold)
      (ClosedOrientedManifold.uliftDiffeomorph_preservesOrientation M.toClosedOrientedManifold)
    G.components.count = 2 ∧ G.pairing.count = 1 ∧ G.externalCount = 0 :=
  ⟨(liftAlong_UL_components_count _ _ _).trans
      (lensSpaceRawGraphPresentation_components_count p q hpq),
    (liftAlong_UL_pairing_count _ _ _).trans
      (lensSpaceRawGraphPresentation_pairing_count p q hpq),
    (RawGraphPresentation.liftAlong_UL_externalCount _ _ _).trans
      (lensSpaceRawGraphPresentation_externalCount p q hpq)⟩

end GC.GraphManifold
