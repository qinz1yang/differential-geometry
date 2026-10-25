import DifferentialGeometry.Topology.ThreeManifold.CutCapUncutComponentRealization
import DifferentialGeometry.Topology.ThreeManifold.CutCapCappedPresentationRealization

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology

universe u

theorem component_orientedDiffeomorph_sum_component {n : ℕ}
    {X Y Z : ClosedOrientedManifold.{u} n}
    (e : X.OrientedDiffeomorph (Y.sum Z)) (K : ConnectedComponents X.Carrier) :
    (∃ y : Y.Carrier,
      e.1.continuous.connectedComponentsMap K = ConnectedComponents.mk (Sum.inl y) ∧
      Nonempty ((X.component K).OrientedDiffeomorph
        (Y.component (ConnectedComponents.mk y)).toClosedOrientedManifold)) ∨
    (∃ z : Z.Carrier,
      e.1.continuous.connectedComponentsMap K = ConnectedComponents.mk (Sum.inr z) ∧
      Nonempty ((X.component K).OrientedDiffeomorph
        (Z.component (ConnectedComponents.mk z)).toClosedOrientedManifold)) := by
  obtain ⟨w, hw⟩ := ClosedOrientedManifold.componentSet_nonempty (Y.sum Z)
    (e.1.continuous.connectedComponentsMap K)
  have hmap : ConnectedComponents.mk w = e.1.continuous.connectedComponentsMap K := hw
  rcases w with y | z
  · left
    refine ⟨y, hmap.symm, ?_⟩
    refine ⟨(e.component K).trans ?_⟩
    rw [hmap.symm]
    exact ClosedOrientedManifold.sumComponentInlOrientedDiffeomorph y
  · right
    refine ⟨z, hmap.symm, ?_⟩
    refine ⟨(e.component K).trans ?_⟩
    rw [hmap.symm]
    exact ClosedOrientedManifold.sumComponentInrOrientedDiffeomorph z

end DifferentialGeometry.Topology.ThreeManifold
