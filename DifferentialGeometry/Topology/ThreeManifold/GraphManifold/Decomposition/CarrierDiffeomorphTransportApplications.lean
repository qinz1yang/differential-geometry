module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Order.Notation

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_rawGraphPresentation_solidTorusCarrier_opposite :
    ∃ G : Geometrization.GraphPresentation.RawGraphPresentation solidTorusCarrier.{u}.opposite,
      G.components.count = 1 ∧ G.pairing.count = 0 ∧ G.externalCount = 1 :=
  exists_rawGraphPresentation_of_solidTorus_diffeomorph (W := solidTorusCarrier.{u}.opposite)
    (Diffeomorph.refl solidTorusCarrier.{u}.model solidTorusCarrier.{u}.Carrier ∞)

theorem exists_rawGraphPresentation_mobiusBundleCarrier_opposite :
    ∃ G : Geometrization.GraphPresentation.RawGraphPresentation mobiusBundleCarrier.{u}.opposite,
      G.components.count = 1 ∧ G.pairing.count = 0 ∧ G.externalCount = 1 :=
  exists_rawGraphPresentation_of_twistedIBundle_diffeomorph (W := mobiusBundleCarrier.{u}.opposite)
    (Diffeomorph.refl mobiusBundleCarrier.{u}.model mobiusBundleCarrier.{u}.Carrier ∞)

theorem exists_rawGraphPresentation_annulusCircleCarrier_opposite :
    ∃ G : Geometrization.GraphPresentation.RawGraphPresentation annulusCircleCarrier.{u}.opposite,
      ∃ h : G.externalCount = annulusRawPresentation.{u}.externalCount,
        G.components.count = 1 ∧ G.pairing.count = 0 ∧ G.externalCount = 2 ∧
        ∀ i t, G.external.torusMap i t =
          annulusRawPresentation.{u}.external.torusMap (Fin.cast h i) t :=
  exists_rawGraphPresentation_of_torusProduct_diffeomorph (W := annulusCircleCarrier.{u}.opposite)
    (Diffeomorph.refl annulusCircleCarrier.{u}.model annulusCircleCarrier.{u}.Carrier ∞)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
