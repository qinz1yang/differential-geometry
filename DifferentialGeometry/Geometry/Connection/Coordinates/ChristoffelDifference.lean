module

public import DifferentialGeometry.Geometry.Coordinates.Connection.Christoffel
public import DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.InverseMetric

public section

set_option autoImplicit false

open scoped Manifold ContDiff

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Geometry.Coordinates.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsManifold I 1 M]

omit [FiniteDimensional ℝ E] in
theorem christoffelSymbol_sub_eq_sum_inv_metric_inner
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {g : SmoothRiemannianMetric I M}
    {cov cov' : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (frame : Idx → (x : M) → TangentSpace I x) {u : Set M}
    (hframe : IsLocalFrameOn I E 1 frame u)
    (gInv : Idx → Idx → ℝ) {x : M} (hx : x ∈ u)
    (hinv : MetricInverseInBasis g x (hframe.toBasisAt hx) gInv)
    (i j k : Idx) :
    christoffelSymbolInFrame cov frame hframe x i j k -
      christoffelSymbolInFrame cov' frame hframe x i j k =
      ∑ l : Idx, gInv k l * g.inner x (frame l x)
        ((cov (frame j) x) (frame i x) - (cov' (frame j) x) (frame i x)) := by
  rw [christoffelSymbolInFrame_eval, christoffelSymbolInFrame_eval]
  rw [show hframe.coeff k x ((cov (frame j) x) (frame i x)) =
      (hframe.toBasisAt hx).coord k ((cov (frame j) x) (frame i x)) by
    simp [IsLocalFrameOn.coeff, hx]]
  rw [show hframe.coeff k x ((cov' (frame j) x) (frame i x)) =
      (hframe.toBasisAt hx).coord k ((cov' (frame j) x) (frame i x)) by
    simp [IsLocalFrameOn.coeff, hx]]
  rw [coord_eq_sum_inverseMetric_mul_inner (I := I) g x (hframe.toBasisAt hx) gInv hinv k
      ((cov (frame j) x) (frame i x)),
    coord_eq_sum_inverseMetric_mul_inner (I := I) g x (hframe.toBasisAt hx) gInv hinv k
      ((cov' (frame j) x) (frame i x))]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_sub, map_sub]
  simp only [IsLocalFrameOn.toBasisAt_coe]

end Connection
end Geometry
end DifferentialGeometry
