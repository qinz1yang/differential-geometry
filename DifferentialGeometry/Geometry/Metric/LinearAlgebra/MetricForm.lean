module

public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import DifferentialGeometry.Analysis.InnerProductSpace.GramMatrix

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem basis_repr_eq_sum_inverse_inner {n : ℕ} {x : M}
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (v : TangentSpace I x) (j : Fin n) :
    basis.repr v j = ∑ k : Fin n,
      basisInvMetric (I := I) g x basis j k * g.inner x v (basis k) := by
  classical
  let B : LinearMap.BilinForm Real (TangentSpace I x) :=
    LinearMap.mk₂ Real (fun y z => g.inner x y z)
      (fun y z w => by simp [map_add, add_apply])
      (fun c y z => by simp [map_smul, smul_apply])
      (fun y z w => by simp [map_add])
      (fun c y z => by simp [map_smul])
  have hBsymm : B.IsSymm := ⟨fun y z => g.symm x y z⟩
  have hBpos : ∀ y : TangentSpace I x, y ≠ 0 → 0 < B y y := fun y hy => g.pos x y hy
  have h := Basis.repr_eq_sum_inv_bilin_mul (B := B) hBsymm hBpos basis v j
  have hmatrix : LinearMap.BilinForm.toMatrix basis B =
      Matrix.of (fun i j => g.inner x (basis i) (basis j)) := by
    ext i j
    simp [B, LinearMap.BilinForm.toMatrix_apply]
  rw [basisInvMetric_eq_matrix_inv]
  simpa [hmatrix, B] using h

end DifferentialGeometry.Geometry.Metric
