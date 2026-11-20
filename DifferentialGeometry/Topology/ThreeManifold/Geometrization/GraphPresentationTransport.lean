module

public import DifferentialGeometry.Topology.Manifold.DiffeomorphOrientationDichotomy
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Opposite
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Transport
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_rawGraphPresentation_of_carrierDiffeomorph {W W' : CompactCarrier.{u}}
    [PreconnectedSpace W.Carrier] (G : RawGraphPresentation W)
    (e : W.Carrier ≃ₘ⟮W.model, W'.model⟯ W'.Carrier) :
    ∃ G' : RawGraphPresentation W', ∃ h : G'.externalCount = G.externalCount,
      G'.components.count = G.components.count ∧ G'.pairing.count = G.pairing.count ∧
      ∀ i t, G'.external.torusMap i t = e (G.external.torusMap (Fin.cast h i) t) := by
  rcases Diffeomorph.preservesOrientation_or_preservesOrientation_opposite_of_preconnected_source
      e W.orientation W'.orientation with he | he
  · exact ⟨G.transport e he, rfl, rfl, rfl, fun _ _ => rfl⟩
  · exact ⟨G.opposite.transport (W := W.opposite) e he, rfl, rfl, rfl, fun _ _ => rfl⟩

theorem nonempty_rawGraphPresentation_of_carrierDiffeomorph {W W' : CompactCarrier.{u}}
    [PreconnectedSpace W.Carrier] (G : RawGraphPresentation W)
    (e : W.Carrier ≃ₘ⟮W.model, W'.model⟯ W'.Carrier) :
    Nonempty (RawGraphPresentation W') := by
  obtain ⟨G', -⟩ := exists_rawGraphPresentation_of_carrierDiffeomorph G e
  exact ⟨G'⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
