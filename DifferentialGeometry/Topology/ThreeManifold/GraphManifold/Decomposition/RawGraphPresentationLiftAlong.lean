module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawUniverseLift
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Transport
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold
universe u

attribute [local instance] uliftChartedSpace isManifold_ulift

def _root_.DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.RawGraphPresentation.liftAlong {W₀ : CompactCarrier.{0}} {W : CompactCarrier.{u}}
    (G : Geometrization.GraphPresentation.RawGraphPresentation.{0} W₀) (ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier)
    (hψ : ψ.preservesOrientation W₀.orientation W.orientation) :
    Geometrization.GraphPresentation.RawGraphPresentation.{u} W :=
  let ψ' : (CompactCarrier.carrier.{u} W₀).Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier :=
    (CompactCarrier.up.{u} W₀).symm.trans ψ
  have hψ' : ψ'.preservesOrientation (CompactCarrier.carrier.{u} W₀).orientation
      W.orientation :=
    Diffeomorph.preservesOrientation_trans
      (Diffeomorph.preservesOrientation_symm
        (uliftDiffeomorph_preservesOrientation W₀.model W₀.Carrier W₀.orientation)) hψ
  (GraphManifold.Decomposition.raw.{u} W₀ G).transport ψ' hψ'

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.RawGraphPresentation.liftAlong_externalCount {W₀ : CompactCarrier.{0}}
    {W : CompactCarrier.{u}} (G : Geometrization.GraphPresentation.RawGraphPresentation.{0} W₀)
    (ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier)
    (hψ : ψ.preservesOrientation W₀.orientation W.orientation) :
    (G.liftAlong ψ hψ).externalCount = G.externalCount := rfl

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation.RawGraphPresentation.liftAlong_range {W₀ : CompactCarrier.{0}}
    {W : CompactCarrier.{u}} (G : Geometrization.GraphPresentation.RawGraphPresentation.{0} W₀)
    (ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier)
    (hψ : ψ.preservesOrientation W₀.orientation W.orientation) (i : Fin G.externalCount) :
    Set.range ((G.liftAlong ψ hψ).external.torusMap i) =
      ψ '' Set.range (G.external.torusMap i) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨G.external.torusMap i t, ⟨t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩

theorem nonempty_rawGraphPresentation_transport_universe {W₀ : CompactCarrier.{0}}
    {W : CompactCarrier.{u}} (ψ : W₀.Carrier ≃ₘ⟮W₀.model, W.model⟯ W.Carrier)
    (hψ : ψ.preservesOrientation W₀.orientation W.orientation)
    (h : Nonempty (Geometrization.GraphPresentation.RawGraphPresentation.{0} W₀)) : Nonempty (Geometrization.GraphPresentation.RawGraphPresentation.{u} W) :=
  h.elim fun G => ⟨G.liftAlong ψ hψ⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
