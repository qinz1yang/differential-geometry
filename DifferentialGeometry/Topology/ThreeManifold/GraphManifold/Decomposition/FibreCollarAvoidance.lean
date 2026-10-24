import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ElementarizeWiringComponent
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.CollarShrink

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_shrinkHalfCollars_avoiding_compact {C : CompactCarrier.{u}}
    {ι : Type*} [Finite ι]
    (c : ι → PartialDiffeomorph halfCollarModel C.model
      (Torus × EuclideanHalfSpace 1) C.Carrier ∞)
    (hc : ∀ i, (c i).source = halfCollarSource)
    (hb : ∀ i t, C.model.IsBoundaryPoint (c i (t, halfZero))) {K : Set C.Carrier} (hK : IsCompact K)
    (hKI : K ⊆ C.interior) :
    ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 ∧
      ∀ i p, p ∈ halfCollarSource → shrinkHalfCollar hδ (c i) p ∉ K := by
  exact DifferentialGeometry.Manifold.exists_shrink_half_collars_avoiding_compact c hc hb hK hKI

theorem BoundaryTori.exists_shrink_avoiding_compact {C : CompactCarrier.{u}} {n : ℕ}
    (E : BoundaryTori C n) {K : Set C.Carrier} (hK : IsCompact K)
    (hKI : K ⊆ C.interior) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1),
      ∀ i p, p ∈ halfCollarSource → (E.shrink hδ hδ1).collar i p ∉ K := by
  obtain ⟨δ, hδ, hδ1, h⟩ :=
    exists_shrinkHalfCollars_avoiding_compact E.collar E.source_eq E.boundary_zero hK hKI
  exact ⟨δ, hδ, hδ1, h⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
