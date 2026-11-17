module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

namespace CarrierModel

theorem range_model (k : CarrierModel) :
    range k.model = univ ∨ ∃ ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ, ℓ ≠ 0 ∧
      range k.model = {w | 0 ≤ ℓ w} := by
  cases k with
  | closed => exact Or.inl (ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓡 3))
  | withBoundary =>
    refine Or.inr ⟨EuclideanSpace.proj 0, fun h => ?_, ?_⟩
    · have := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ =>
        L (EuclideanSpace.single 0 1)) h
      simp at this
    · change range (𝓡∂ 3) = _
      rw [range_modelWithCornersEuclideanHalfSpace]
      rfl

end CarrierModel
end DifferentialGeometry.Topology.ThreeManifold
