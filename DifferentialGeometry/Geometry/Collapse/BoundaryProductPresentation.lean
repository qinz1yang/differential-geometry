module

public import DifferentialGeometry.Geometry.Collapse.GraphManifold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_boundary_presentation_of_product {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ)
    (e : annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, W.model⟯ W.Carrier) :
    ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W,
      G.components.count = 1 ∧ G.pairing.count = 0 ∧ G.externalCount = 2 ∧
      ∃ e' : Fin B.count ≃ Fin G.externalCount,
        ∀ i, Set.range (G.external.torusMap (e' i)) = B.component i := by
  exact (exists_rawGraphPresentation_of_torusProduct_diffeomorph e).elim fun G h =>
    h.elim fun _ hconj =>
      ⟨G, hconj.1, hconj.2.1, hconj.2.2.1, G.external_matching B⟩

theorem NearlyCuspidalBoundary.count_eq_two_of_torusProduct {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ)
    (e : annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, W.model⟯ W.Carrier) :
    B.count = 2 := by
  exact (exists_boundary_presentation_of_product B e).elim fun G hconj =>
    hconj.2.2.2.elim fun e' hfin =>
      (Fintype.card_fin B.count).symm.trans
        ((Fintype.card_congr e').trans ((Fintype.card_fin G.externalCount).trans hconj.2.2.1))

end DifferentialGeometry.Geometry.Collapse
