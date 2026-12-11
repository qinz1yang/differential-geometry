module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutRelCutDataBoundary
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutRelCutDataLift

public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace SphereCutCapped

variable {W : CompactCarrier.{u}} {S : SphereSeam W} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}

theorem exists_shrinkPortLifts (X : SphereCutCapped W S E) (P : PieceFold W)
    (hinj : Injective P.map) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hrange : ∀ i, ((E.shrink hδ hδ1).collar i).target ⊆ range P.map) :
    W.model.boundary W.Carrier = (E.shrink hδ hδ1).image ∧
      ∃ ℓ : Fin n → PartialDiffeomorph halfCollarModel (𝓡∂ 3)
        (Torus × EuclideanHalfSpace 1) P.Piece ∞,
        (∀ i, (ℓ i).source = halfCollarSource) ∧
        ∀ i p, p ∈ halfCollarSource → P.map (ℓ i p) = (E.shrink hδ hδ1).collar i p := by
  refine ⟨by rw [Geometrization.GraphPresentation.BoundaryTori.shrink_image]; exact X.boundary_eq_image, ?_⟩
  have h := fun i => P.exists_halfCollarLift_of_injective hinj ((E.shrink hδ hδ1).collar i)
    ((E.shrink hδ hδ1).source_eq i) (hrange i)
  choose ℓ hs _ hv using h
  exact ⟨ℓ, hs, hv⟩

end SphereCutCapped

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
