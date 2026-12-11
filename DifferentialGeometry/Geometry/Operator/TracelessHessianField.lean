module

public import DifferentialGeometry.Geometry.Operator.RoughLaplacian.CovariantStep
public import DifferentialGeometry.Geometry.Operator.TracelessHessian

@[expose] public section

open DifferentialGeometry.RicciFlow

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative DifferentialGeometry.Geometry.TensorField
open Bundle Filter Topology Set MeasureTheory
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

def tracelessHessField (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) :
    Coordinates.Field.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 2 :=
  covStep g 1 (duSec f f.contMDiff) -
    Coordinates.tensor0SFieldSmulByFun ∞ (fun y => ΔG g f y / 2) ((Δ_g_contMDiff g f).div_const 2)
      (MetricCompatibility.Tensor.metricTensorField g)

theorem tracelessHessField_apply (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (x : M) : tracelessHessField g f x = tracelessHessAt g f x := by
  refine tensor0SSpace_ext 2 x fun v => ?_
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  have hv2 : v = vec2 (v 0) (v 1) := by funext i; fin_cases i <;> rfl
  rw [tracelessHessField, ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply,
    Coordinates.tensor0SField_smulByFun_apply, Tensor0SSpace.smul_apply, MetricCompatibility.Tensor.metricTensorField_apply, hv,
    covStep_duSec_apply_vec, ← hv, hv2, tracelessHessAt_vec2, smul_eq_mul]
  rfl

end DifferentialGeometry.Geometry
