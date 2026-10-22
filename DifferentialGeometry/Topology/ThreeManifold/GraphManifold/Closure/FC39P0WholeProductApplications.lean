import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0WholeProduct
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblyFC42FinalApplications

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.Collapse
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W : CompactCarrier.{u}}

theorem connectedSpace_of_productDiffeomorph_GI
    (e : annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, W.model⟯ W.Carrier) :
    ConnectedSpace W.Carrier :=
  e.toHomeomorph.connectedSpace_iff.mp (connectedSpace_productSet (Or.inl rfl))

theorem exists_labelled_presentation_of_wholeProduct {g : SmoothRiemannianMetric W.model W.Carrier}
    {K : ℕ} {δ : ℝ} (B : NearlyCuspidalBoundary W g K δ)
    (e : annulusCircleCarrier.{u}.Carrier ≃ₘ⟮annulusCircleCarrier.{u}.model, W.model⟯ W.Carrier) :
    ∃ G : RawGraphPresentation W, ∃ σ : Fin B.count ≃ Fin G.externalCount,
      ∀ i, Set.range (G.external.torusMap (σ i)) = B.component i := by
  have := connectedSpace_of_productDiffeomorph_GI e
  exact exists_boundary_presentation_of_rimProduct_of_consumer
    (@fun W' _ _ _ D h => StrongCertificate.raw_or_aux_nonneg W' ⟨D, h⟩) W B
    (wholeProductStrongCertificate B e).1 (wholeProductStrongCertificate B e).2

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
