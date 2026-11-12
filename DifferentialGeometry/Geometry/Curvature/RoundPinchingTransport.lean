module

public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry

open Bundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

theorem ricci_trace_pinching_scaleMetric_pullback_iff
    (g : SmoothRiemannianMetric I M) (s : ℝ) (hs : 0 < s) (c : ℝ) :
    (∀ x : M, ∀ v : TangentSpace I x,
      c * metricScalarAt (scaleMetric s hs g) x * (scaleMetric s hs g).inner x v v ≤
        ricciTensor (scaleMetric s hs g) x v v) ↔
    ∀ x : M, ∀ v : TangentSpace I x,
      c * metricScalarAt g x * g.inner x v v ≤ ricciTensor g x v v := by
  have hRic (x : M) (v w : TangentSpace I x) :
      ricciTensor (scaleMetric s hs g) x v w = ricciTensor g x v w := by
    simp [ricciTensor_apply, ricciEndo, lcConn_scaleMetric]
  have hweight (x : M) (v : TangentSpace I x) :
      c * (s⁻¹ * metricScalarAt g x) * (s * g.inner x v v) =
        c * metricScalarAt g x * g.inner x v v := by
    calc
      _ = (s⁻¹ * s) * (c * metricScalarAt g x * g.inner x v v) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hs.ne', one_mul]
  constructor
  · intro h x v
    have hx := h x v
    rw [metricScalarAt_scaleMetric, scaleMetric_inner, hRic, hweight] at hx
    exact hx
  · intro h x v
    rw [metricScalarAt_scaleMetric, scaleMetric_inner, hRic, hweight]
    exact h x v

end DifferentialGeometry.Geometry
