import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspCollars
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.FC39P0Strong

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.Collapse
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

theorem exists_productEndEquiv {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ)
    (e : annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, W.model⟯ W.Carrier) :
    ∃ σ : Fin B.count ≃ Fin 2, ∀ i, B.component i = e '' doubleCuspBoundary.{u} (σ i) := by
  refine DifferentialGeometry.Topology.finite_connected_partitions_equiv B.component
    (fun j => e '' doubleCuspBoundary.{u} j) B.connected
    (fun j => (doubleCuspBoundary_connected j).image _ e.continuous.continuousOn)
    B.closed (fun j => e.toHomeomorph.isClosedMap _ (doubleCuspBoundary_closed j))
    B.disjoint
    (fun i j hij => (Set.disjoint_image_iff e.injective).2 (doubleCuspBoundary_disjoint hij)) ?_
  have h1 : (⋃ j, e '' doubleCuspBoundary.{u} j) =
      e '' annulusCircleCarrier.{u}.model.boundary annulusCircleCarrier.{u}.Carrier :=
    calc (⋃ j, e '' doubleCuspBoundary.{u} j) = e '' (⋃ j, doubleCuspBoundary.{u} j) :=
          image_iUnion.symm
      _ = e '' annulusCircleCarrier.{u}.model.boundary annulusCircleCarrier.{u}.Carrier :=
          congrArg (e '' ·) doubleCuspBoundary_cover
  rw [h1, Diffeomorph.image_boundary (by simp) e]
  exact B.covers

theorem count_eq_two_of_productDiffeomorph {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ)
    (e : annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, W.model⟯ W.Carrier) :
    B.count = 2 := by
  obtain ⟨σ, -⟩ := exists_productEndEquiv B e
  simpa only [Fintype.card_fin] using Fintype.card_congr σ

variable {W : CompactCarrier.{u}}

theorem rimProduct_of_handleCount_eq_zero {n : ℕ} {E : BoundaryTori W n}
    (D : DecompositionCertificate W E) (h : D.handleCount = 0) : D.RimProduct :=
  fun k => (Fin.cast h k).elim0

def strongOfHandleCount {n : ℕ} {E : BoundaryTori W n} (D : DecompositionCertificate W E)
    (h : D.handleCount = 0) : StrongCertificate W E :=
  ⟨D, rimProduct_of_handleCount_eq_zero D h⟩

theorem strongOfHandleCount_val {n : ℕ} {E : BoundaryTori W n} (D : DecompositionCertificate W E)
    (h : D.handleCount = 0) : (strongOfHandleCount D h).1 = D :=
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
