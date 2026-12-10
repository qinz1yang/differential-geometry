module

public import DifferentialGeometry.Geometry.Collapse.GraphManifold
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimProduct

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_boundary_presentation_of_rimProduct_of_certificatePresentation
    (consumer : ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier] {n : ℕ}
      {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : DecompositionCertificate W E), D.RimProduct →
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
          (W.model.boundary W.Carrier = ∅ ∧ ∃ g' : SmoothRiemannianMetric W.model W.Carrier,
            DifferentialGeometry.Geometry.Comparison.SectionalBoundedBelow g' 0))
    (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    {g : SmoothRiemannianMetric W.model W.Carrier} {K : ℕ} {δ : ℝ}
    (B : NearlyCuspidalBoundary W g K δ) {E : Geometrization.GraphPresentation.BoundaryTori W B.count}
    (D : DecompositionCertificate W E) (hprod : D.RimProduct) :
    ∃ G : Geometrization.GraphPresentation.RawGraphPresentation W, ∃ e : Fin B.count ≃ Fin G.externalCount,
      ∀ i, Set.range (G.external.torusMap (e i)) = B.component i := by
  rcases consumer W D hprod with hG | ⟨hclosed, -⟩
  · obtain ⟨G⟩ := hG
    exact ⟨G, G.external_matching B⟩
  · have hi : B.component ⟨0, B.count_pos⟩ ⊆ W.model.boundary W.Carrier := by
      rw [← B.covers]
      exact Set.subset_iUnion _ _
    rw [hclosed, Set.subset_empty_iff] at hi
    exact ((B.connected ⟨0, B.count_pos⟩).nonempty.ne_empty hi).elim

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
