module

public import DifferentialGeometry.Geometry.Collapse.BoundaryProductPresentation
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Geometry.Collapse

theorem exists_boundary_graph_conclusion_of_product {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ)
    (e : annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, W.model⟯ W.Carrier) :
    ∃ G : RawGraphPresentation W,
      ∃ e : Fin B.count ≃ Fin G.externalCount,
        ∀ i, Set.range (G.external.torusMap (e i)) = B.component i := by
  obtain ⟨G, -, -, -, he⟩ := exists_boundary_presentation_of_product B e
  exact ⟨G, he⟩

theorem isEmpty_torusProduct_diffeomorph_of_count {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) (hB : B.count ≠ 2) :
    IsEmpty (annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, W.model⟯
      W.Carrier) :=
  ⟨fun e => hB (B.count_eq_two_of_torusProduct e)⟩

end DifferentialGeometry.Geometry.Collapse
