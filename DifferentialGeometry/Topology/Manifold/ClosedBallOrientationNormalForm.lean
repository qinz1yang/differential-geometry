module

public import DifferentialGeometry.Analysis.LinearAlgebra.Orientation
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace DifferentialGeometry.Topology.Manifold

theorem exists_orientation_aligning_isometry {n : ℕ} (hn : Odd n)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (b : Bool) :
    ∃ A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (A = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) ∨
        A = LinearIsometryEquiv.neg ℝ) ∧
      Orientation.map (Fin n) A.toLinearEquiv
        ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation) =
        (if b then (1 : ℝˣ) else -1) • o := by
  classical
  let o₀ : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation
  let o₁ : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) :=
    (if b then (1 : ℝˣ) else -1) • o
  rcases Orientation.eq_or_eq_neg o₀ o₁ (by simp) with heq | heq
  · refine ⟨LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)), Or.inl rfl, ?_⟩
    simpa [o₀, o₁] using heq
  · refine ⟨LinearIsometryEquiv.neg ℝ, Or.inr rfl, ?_⟩
    change Orientation.map (Fin n) (LinearEquiv.neg ℝ) o₀ = o₁
    rw [Orientation.map_negLinearEquiv_of_odd o₀ (by simp) (by simpa using hn), heq, neg_neg]

end DifferentialGeometry.Topology.Manifold
