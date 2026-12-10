module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Dual.Basis

public section

noncomputable section

open scoped InnerProductSpace
open Module

namespace DifferentialGeometry.Geometry.Metric.TensorInner


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι]


theorem linearMap_trace_eq_sum_bilin_dualBasis
    {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ V) (A : V →ₗ[ℝ] V)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (d : ι → V)
    (hdual : Module.DualBases d (fun i => B.flip (b i))) :
    LinearMap.trace ℝ V A = ∑ i, B (A (d i)) (b i) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ hdual.basis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.DualBases.coe_basis]
  rw [show hdual.basis.repr (A (d i)) i = (B.flip (b i)) (A (d i)) from by
    rw [Module.DualBases.basis_repr_apply, Module.DualBases.coeffs_apply]]
  rfl

theorem linearMap_trace_eq_sum_inner_dualBasis
    (b : Module.Basis ι ℝ V) (A : V →ₗ[ℝ] V) :
    LinearMap.trace ℝ V A =
      ∑ i, inner ℝ
        (A ((InnerProductSpace.toDual ℝ V).symm
          (LinearMap.toContinuousLinearMap (b.coord i)))) (b i) := by
  classical
  have htrace_adj :
      LinearMap.trace ℝ V (LinearMap.adjoint A) = LinearMap.trace ℝ V A := by
    let b₀ := stdOrthonormalBasis ℝ V
    rw [LinearMap.trace_eq_sum_inner (LinearMap.adjoint A) b₀,
      LinearMap.trace_eq_sum_inner A b₀]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.adjoint_inner_right, real_inner_comm]
  rw [← htrace_adj]
  rw [LinearMap.trace_eq_matrix_trace ℝ b (LinearMap.adjoint A),
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  let v := (InnerProductSpace.toDual ℝ V).symm
    (LinearMap.toContinuousLinearMap (b.coord i))
  have hv : InnerProductSpace.toDual ℝ V v =
      LinearMap.toContinuousLinearMap (b.coord i) := by
    simp [v]
  calc
    b.coord i (LinearMap.adjoint A (b i)) =
        (LinearMap.toContinuousLinearMap (b.coord i))
          (LinearMap.adjoint A (b i)) := rfl
    _ = (InnerProductSpace.toDual ℝ V v)
          (LinearMap.adjoint A (b i)) := by rw [hv]
    _ = inner ℝ v (LinearMap.adjoint A (b i)) :=
      InnerProductSpace.toDual_apply_apply
    _ = inner ℝ (A v) (b i) :=
      LinearMap.adjoint_inner_right A v (b i)


end DifferentialGeometry.Geometry.Metric.TensorInner
