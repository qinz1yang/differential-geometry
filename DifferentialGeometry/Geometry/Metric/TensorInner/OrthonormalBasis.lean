module

public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Metric
public import DifferentialGeometry.Geometry.TensorField.OutputLowering

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric

open _root_.Bundle DifferentialGeometry.Geometry.TensorField
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem tensor02_expand_eval {Idx : Type*} [Fintype Idx] {x : M}
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (b : Module.Basis Idx Real (TangentSpace I x)) (W Z : TangentSpace I x) :
    Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then W else Z) =
      ∑ k, b.repr W k *
        Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then b k else Z) := by
  have h := tensor02_expand (I := I) q b W Z
  change Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then W else Z) =
    ∑ k, b.repr W k *
      Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then b k else Z) at h
  exact h

theorem basis_repr_eq_inner_of_orthonormal {Idx : Type*} [Finite Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (b : Module.Basis Idx Real (TangentSpace I x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then (1 : Real) else 0)
    (v : TangentSpace I x) (k : Idx) :
    b.repr v k = g.inner x v (b k) := by
  classical
  have : Fintype Idx := Fintype.ofFinite Idx
  have hval : g.inner x v (b k) =
      Tensor0SSpace.eval (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g x)
        (fun a : Fin 2 => if a = 0 then v else b k) := by
    rw [Connection.MetricCompatibility.Tensor.metricTensorField_eval]; simp
  rw [hval, tensor02_expand_eval (I := I) (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g x) b v (b k)]
  have hbb : ∀ l : Idx,
      Tensor0SSpace.eval (Connection.MetricCompatibility.Tensor.metricTensorField (I := I) g x)
          (fun a : Fin 2 => if a = 0 then b l else b k) =
        (if l = k then (1 : Real) else 0) := by
    intro l
    rw [Connection.MetricCompatibility.Tensor.metricTensorField_eval]
    simpa using hON l k
  simp only [hbb, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end DifferentialGeometry.Geometry.Metric
