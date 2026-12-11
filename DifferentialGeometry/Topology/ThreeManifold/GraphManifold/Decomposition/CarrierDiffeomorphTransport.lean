module

public import DifferentialGeometry.Topology.Manifold.DiffeomorphOrientationDichotomy
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Opposite
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Transport
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Foundations
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BasicModels
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.MobiusOnePiece
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FibreCoordinate
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem mobiusBundleCarrier_connectedSpace : ConnectedSpace mobiusBundleCarrier.{u}.Carrier :=
  mobiusRegularTotalCover_surjective.connectedSpace contMDiff_mobiusRegularTotalCover.continuous

theorem exists_rawGraphPresentation_of_solidTorus_diffeomorph {W : CompactCarrier.{u}}
    (e : solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, W.model⟯ W.Carrier) :
    ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W,
      G.components.count = 1 ∧ G.pairing.count = 0 ∧ G.externalCount = 1 := by
  have := solidTorusCarrier_connected.{u}
  obtain ⟨G, h, hc, hp, -⟩ :=
    Geometrization.exists_rawGraphPresentation_of_carrierDiffeomorph solidTorusRawPresentation.{u} e
  obtain ⟨hc₀, hp₀, he₀⟩ := solidTorusRawPresentation_counts.{u}
  exact ⟨G, hc.trans hc₀, hp.trans hp₀, h.trans he₀⟩

theorem exists_rawGraphPresentation_of_twistedIBundle_diffeomorph {W : CompactCarrier.{u}}
    (e : mobiusBundleCarrier.{u}.Carrier ≃ₘ⟮mobiusBundleCarrier.{u}.model, W.model⟯ W.Carrier) :
    ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W,
      G.components.count = 1 ∧ G.pairing.count = 0 ∧ G.externalCount = 1 := by
  have := mobiusBundleCarrier_connectedSpace.{u}
  obtain ⟨G₀, hc₀, hp₀, he₀⟩ := exists_twistedIBundle_singlePieceRaw.{u}
  obtain ⟨G, h, hc, hp, -⟩ := Geometrization.exists_rawGraphPresentation_of_carrierDiffeomorph G₀ e
  exact ⟨G, hc.trans hc₀, hp.trans hp₀, h.trans he₀⟩

theorem exists_rawGraphPresentation_of_torusProduct_diffeomorph {W : CompactCarrier.{u}}
    (e : annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, W.model⟯ W.Carrier) :
    ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W, ∃ h : G.externalCount = annulusRawPresentation.{u}.externalCount,
      G.components.count = 1 ∧ G.pairing.count = 0 ∧ G.externalCount = 2 ∧
      ∀ i t, G.external.torusMap i t =
        e (annulusRawPresentation.{u}.external.torusMap (Fin.cast h i) t) := by
  have := annulusCircleCarrierConnected.{u}
  obtain ⟨G, h, hc, hp, ht⟩ :=
    Geometrization.exists_rawGraphPresentation_of_carrierDiffeomorph annulusRawPresentation.{u} e
  obtain ⟨hc₀, hp₀, he₀⟩ := annulusRawPresentation_counts.{u}
  exact ⟨G, h, hc.trans hc₀, hp.trans hp₀, h.trans he₀, ht⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
