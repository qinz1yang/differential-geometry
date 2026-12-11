module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dual.Lemmas

public section

namespace DifferentialGeometry.Geometry.TensorField.Algebra


variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem tracePairing_basis_independent
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : Module.Dual K V →ₗ[K] V →ₗ[K] K)
    (b : Module.Basis ι K V) (b' : Module.Basis κ K V) :
    (∑ i, F (b.coord i) (b i)) = ∑ j, F (b'.coord j) (b' j) := by
  classical
  let T : V →ₗ[K] V :=
    (Module.evalEquiv K V).symm.toLinearMap.comp F.flip
  have hT : ∀ (α : Module.Dual K V) (v : V), α (T v) = F α v := by
    intro α v
    simp [T, LinearMap.flip_apply]
  calc
    (∑ i, F (b.coord i) (b i)) = ∑ i, b.coord i (T (b i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (hT (b.coord i) (b i)).symm
    _ = LinearMap.trace K V T := by
      rw [LinearMap.trace_eq_matrix_trace K b]
      simp [Matrix.trace, LinearMap.toMatrix_apply]
    _ = ∑ j, b'.coord j (T (b' j)) := by
      rw [LinearMap.trace_eq_matrix_trace K b']
      simp [Matrix.trace, LinearMap.toMatrix_apply]
    _ = ∑ j, F (b'.coord j) (b' j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact hT (b'.coord j) (b' j)


end DifferentialGeometry.Geometry.TensorField.Algebra
