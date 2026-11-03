module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_rawGraphPresentation_solidTorusCarrier_opposite :
    ∃ G : RawGraphPresentation solidTorusCarrier.{u}.opposite,
      G.components.count = 1 ∧ G.pairing.count = 0 ∧ G.externalCount = 1 :=
  exists_rawGraphPresentation_of_solidTorus_diffeomorph (W := solidTorusCarrier.{u}.opposite)
    (Diffeomorph.refl solidTorusCarrier.{u}.model solidTorusCarrier.{u}.Carrier ∞)

theorem exists_rawGraphPresentation_mobiusBundleCarrier_opposite :
    ∃ G : RawGraphPresentation mobiusBundleCarrier.{u}.opposite,
      G.components.count = 1 ∧ G.pairing.count = 0 ∧ G.externalCount = 1 :=
  exists_rawGraphPresentation_of_twistedIBundle_diffeomorph (W := mobiusBundleCarrier.{u}.opposite)
    (Diffeomorph.refl mobiusBundleCarrier.{u}.model mobiusBundleCarrier.{u}.Carrier ∞)

theorem exists_rawGraphPresentation_annulusCircleCarrier_opposite :
    ∃ G : RawGraphPresentation annulusCircleCarrier.{u}.opposite,
      ∃ h : G.externalCount = annulusRawPresentation.{u}.externalCount,
        G.components.count = 1 ∧ G.pairing.count = 0 ∧ G.externalCount = 2 ∧
        ∀ i t, G.external.torusMap i t =
          annulusRawPresentation.{u}.external.torusMap (Fin.cast h i) t :=
  exists_rawGraphPresentation_of_torusProduct_diffeomorph (W := annulusCircleCarrier.{u}.opposite)
    (Diffeomorph.refl annulusCircleCarrier.{u}.model annulusCircleCarrier.{u}.Carrier ∞)

theorem exists_rawGraphPresentation_of_carrierDiffeomorph_trans {W W' W'' : CompactCarrier.{u}}
    [PreconnectedSpace W.Carrier] (G : RawGraphPresentation W)
    (e : W.Carrier ≃ₘ⟮W.model, W'.model⟯ W'.Carrier)
    (e' : W'.Carrier ≃ₘ⟮W'.model, W''.model⟯ W''.Carrier) :
    ∃ G'' : RawGraphPresentation W'', ∃ h : G''.externalCount = G.externalCount,
      ∀ i t, G''.external.torusMap i t = e' (e (G.external.torusMap (Fin.cast h i) t)) := by
  have : PreconnectedSpace W'.Carrier := by
    refine ⟨?_⟩
    have h := (isPreconnected_univ (α := W.Carrier)).image e e.continuous.continuousOn
    rwa [image_univ, (show range e = univ from e.surjective.range_eq)] at h
  obtain ⟨G', h', -, -, ht'⟩ := exists_rawGraphPresentation_of_carrierDiffeomorph G e
  obtain ⟨G'', h'', -, -, ht''⟩ := exists_rawGraphPresentation_of_carrierDiffeomorph G' e'
  refine ⟨G'', h''.trans h', fun i t => ?_⟩
  rw [ht'', ht']
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
