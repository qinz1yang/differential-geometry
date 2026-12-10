module

public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import DifferentialGeometry.Analysis.InnerProductSpace.GramMatrix

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric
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
  rw [TensorInner.Cotangent.basisInvMetric_eq_matrix_inv]
  simpa [hmatrix, B] using h

omit [FiniteDimensional ℝ E] in
theorem eq_zero_of_inner_eq_zero_of_finrank_eq_one
    {p : M} (hE : Module.finrank ℝ (TangentSpace I p) = 1)
    (g : SmoothRiemannianMetric I M) {v w : TangentSpace I p}
    (hvw : g.inner p v w = 0) (hw : w ≠ 0) : v = 0 := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ℝ) w hw).mp hE v
  have h1 : g.inner p v w = c * g.inner p w w := by
    rw [← hc, ContinuousLinearMap.map_smul, smul_apply, smul_eq_mul]
  have hpos : 0 < g.inner p w w := g.pos p w hw
  have h2 : c = 0 := by
    have h3 : c * g.inner p w w = 0 := by rw [← h1, hvw]
    exact (mul_eq_zero.mp h3).resolve_right (ne_of_gt hpos)
  rw [← hc, h2, zero_smul]

end DifferentialGeometry.Geometry.Metric
