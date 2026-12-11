module

public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback

public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry

open _root_.Bundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [BoundarylessManifold I N]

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

theorem ricci_trace_pinching_pullback_iff
    (g : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N) (c : ℝ) :
    (∀ x : M, ∀ v : TangentSpace I x,
      c * metricScalarAt (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Phi) x *
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Phi).inner x v v ≤
        ricciTensor (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Phi) x v v) ↔
    ∀ y : N, ∀ v : TangentSpace I y,
      c * metricScalarAt g y * g.inner y v v ≤ ricciTensor g y v v := by
  simp only [metricScalarAt_pullback, DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric_inner,
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.ricciTensor_pullback]
  constructor
  · intro h
    refine (Phi.surjective.forall (p := fun y : N =>
      ∀ v : TangentSpace I y,
        c * metricScalarAt g y * g.inner y v v ≤ ricciTensor g y v v)).mpr ?_
    intro x
    have hsurj : Function.Surjective (mfderiv I I (Phi : M → N) x) := by
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe
        (Φ := Phi) (x := x) (by decide : (∞ : WithTop ℕ∞) ≠ 0)]
      exact (Diffeomorph.mfderivToContinuousLinearEquiv Phi
        (by decide : (∞ : WithTop ℕ∞) ≠ 0) x).surjective
    exact hsurj.forall.mpr (h x)
  · intro h x v
    exact h (Phi x) (mfderiv I I (Phi : M → N) x v)

theorem scalar_pos_of_pullback_scaleMetric
    (g : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N)
    (s : ℝ) (hs : 0 < s)
    (h : ∀ x : M, 0 < metricScalarAt (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (scaleMetric s hs g) Phi) x) :
    ∀ y : N, 0 < metricScalarAt g y := by
  intro y
  obtain ⟨x, rfl⟩ := Phi.surjective y
  have hx := h x
  rw [metricScalarAt_pullback, metricScalarAt_scaleMetric] at hx
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hs)).mp hx

end DifferentialGeometry.Geometry
