module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import DifferentialGeometry.Analysis.Calculus.AffineFiber

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_affine_coordinates_of_linear_fiber {n : ℕ}
    (hdimE : Module.finrank ℝ E = n + 1) (ℓ : E →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (r : ℝ) :
    ∃ (e : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] E) (π : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
      Function.LeftInverse π e ∧ (∀ x, e (π x) = x ↔ ℓ x = r) ∧ (∀ y, ℓ (e y) = r) := by
  obtain ⟨e, π, hleft, hiff, hheight⟩ :=
    LinearMap.exists_affineCoordinates_fiber hdimE ℓ hℓ r
  let φ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv
  let ψ : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := φ.symm
  refine ⟨e.comp φ.toAffineEquiv.toAffineMap, ψ.toLinearMap.comp π, ?_, ?_, ?_⟩
  · intro y
    change ψ (π (e (φ y))) = y
    rw [hleft]
    exact ψ.apply_symm_apply y
  · intro x
    change e (φ (ψ (π x))) = x ↔ ℓ x = r
    rw [show φ (ψ (π x)) = π x from by simp [ψ]]
    exact hiff x
  · intro y
    exact hheight (φ y)

open Classical in
omit [FiniteDimensional ℝ E] in
theorem image_openSimplex_affineMap {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →ᵃ[ℝ] F) (s : Finset E) (hA : InjOn A (s : Set E)) :
    A '' Analysis.Convex.openSimplex s = Analysis.Convex.openSimplex (s.image A) := by
  classical
  ext y
  rw [mem_openSimplex_image_iff hA]
  constructor
  · rintro ⟨x, ⟨μ, hμ, hsum, hx⟩, rfl⟩
    refine ⟨μ, hμ, hsum, ?_⟩
    rw [← affineMap_apply_sum_smul A hsum, hx]
  · rintro ⟨μ, hμ, hsum, hy⟩
    refine ⟨∑ v ∈ s, μ v • v, ⟨μ, hμ, hsum, rfl⟩, ?_⟩
    rw [affineMap_apply_sum_smul A hsum]
    exact hy
end DifferentialGeometry.Topology.PiecewiseLinear
