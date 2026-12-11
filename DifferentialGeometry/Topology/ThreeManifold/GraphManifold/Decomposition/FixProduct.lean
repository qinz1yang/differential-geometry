module

public import DifferentialGeometry.Geometry.Collapse.Inhabitants.DoubleCuspCollars
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimProductCertificate

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.Collapse
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

theorem exists_productEndEquiv {W : CompactCarrier.{u}}
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ)
    (e : annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, W.model⟯ W.Carrier) :
    ∃ σ : Fin B.count ≃ Fin 2, ∀ i, B.component i = e '' Geometry.Collapse.cuspTruncationBoundaryComponent.{u} (σ i) := by
  refine DifferentialGeometry.Topology.finite_connected_partitions_equiv B.component
    (fun j => e '' Geometry.Collapse.cuspTruncationBoundaryComponent.{u} j) B.connected
    (fun j => (doubleCuspBoundary_connected j).image _ e.continuous.continuousOn)
    B.closed (fun j => e.toHomeomorph.isClosedMap _ (doubleCuspBoundary_closed j))
    B.disjoint
    (fun i j hij => (Set.disjoint_image_iff e.injective).2 (doubleCuspBoundary_disjoint hij)) ?_
  have h1 : (⋃ j, e '' Geometry.Collapse.cuspTruncationBoundaryComponent.{u} j) =
      e '' annulusCircleCarrier.{u}.model.boundary annulusCircleCarrier.{u}.Carrier :=
    calc (⋃ j, e '' Geometry.Collapse.cuspTruncationBoundaryComponent.{u} j) = e '' (⋃ j, Geometry.Collapse.cuspTruncationBoundaryComponent.{u} j) :=
          image_iUnion.symm
      _ = e '' annulusCircleCarrier.{u}.model.boundary annulusCircleCarrier.{u}.Carrier :=
          congrArg (e '' ·) cuspTruncationBoundaryComponent_cover
  rw [h1, Diffeomorph.image_boundary (by simp) e]
  exact B.covers

variable {W : CompactCarrier.{u}}

theorem rimProduct_of_handleCount_eq_zero {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}
    (D : DecompositionCertificate W E) (h : D.handleCount = 0) : D.RimProduct :=
  fun k => (Fin.cast h k).elim0

def strongOfHandleCount {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : DecompositionCertificate W E)
    (h : D.handleCount = 0) : StrongCertificate W E :=
  ⟨D, rimProduct_of_handleCount_eq_zero D h⟩

theorem strongOfHandleCount_val {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : DecompositionCertificate W E)
    (h : D.handleCount = 0) : (strongOfHandleCount D h).1 = D :=
  rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
