module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.CoordinateTensorInner
public import DifferentialGeometry.Geometry.TensorField.BundleTrivialization.ChartJacobianClmSmoothness
public import DifferentialGeometry.Geometry.TensorField.BundleTrivialization.ChartJacobianMatrixEntrySmoothness

public section

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry




open DifferentialGeometry.Geometry.TensorField.BundleTrivialization
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.InnerBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [Module.Finite ℝ E] in
theorem chartJinv_wrapped_continuousAt
    (α : M) {b₀ : M} (hb₀ : b₀ ∈ (chartAt H α).source) :
    ContinuousAt
      (fun b : M =>
        ((trivializationAt E (TangentSpace I) b₀).continuousLinearMapAt ℝ b ∘L
          (trivializationAt E (TangentSpace I) α).symmL ℝ b
            : E →L[ℝ] E))
      b₀ :=
  (contMDiffAt_tangentTrivialization_coordChangeL_alpha_to_b0 (I := I) (M := M) α hb₀).continuousAt

omit [Module.Finite ℝ E] in
theorem chartJ_wrapped_continuousAt
    (α : M) {b₀ : M} (hb₀ : b₀ ∈ (chartAt H α).source) :
    ContinuousAt
      (fun b : M =>
        ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b ∘L
          (trivializationAt E (TangentSpace I) b₀).symmL ℝ b
            : E →L[ℝ] E))
      b₀ :=
  (contMDiffAt_tangentTrivialization_coordChangeL_b0_to_alpha (I := I) (M := M) α hb₀).continuousAt

omit [Module.Finite ℝ E] in
theorem chartJinv_wrapped_centre_eq
    (α : M) (b₀ : M) :
    ((trivializationAt E (TangentSpace I) b₀).continuousLinearMapAt ℝ b₀ ∘L
      (trivializationAt E (TangentSpace I) α).symmL ℝ b₀
        : E →L[ℝ] E) =
    chartTrivializationLinearMapSymm (I := I) (M := M) α b₀ := by
  rw [tangent_continuousLinearMapAt_self_eq_one (I := I) (M := M) b₀]
  ext v
  rfl

omit [Module.Finite ℝ E] in
theorem chartJ_wrapped_centre_eq
    (α : M) (b₀ : M) :
    ((trivializationAt E (TangentSpace I) α).continuousLinearMapAt ℝ b₀ ∘L
      (trivializationAt E (TangentSpace I) b₀).symmL ℝ b₀
        : E →L[ℝ] E) =
    chartTrivializationLinearMap (I := I) (M := M) α b₀ := by
  rw [tangent_symmL_self_eq_one (I := I) (M := M) b₀]
  ext v
  rfl




end DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.ChartGeometry

end
