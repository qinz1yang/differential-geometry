module

public import DifferentialGeometry.Geometry.Curvature.Metric.Relowering
public import DifferentialGeometry.Geometry.Connection.Difference
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.MetricConnectionDifference
public import DifferentialGeometry.Geometry.Operator.CovariantTensor
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.Relowering

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry

open _root_.Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.TensorMetric (reLower reLowerPair)
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]

omit [SigmaCompactSpace M] [I.Boundaryless] in
private theorem roughLap0SField_sub (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T U : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    roughLap0SField (I := I) g (T - U) =
      roughLap0SField (I := I) g T - roughLap0SField (I := I) g U := by
  unfold roughLap0SField
  rw [metricNabla0S_sub, covDiv0SField_sub]

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem roughLap_reLower_sub_reLower_roughLap (g₁ g₂ : SmoothRiemannianMetric I M) {k : ℕ}
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (k + 1)) :
    roughLap0SField (I := I) g₂ (reLower (I := I) g₁ g₂ T) -
        reLower (I := I) g₁ g₂ (roughLap0SField (I := I) g₂ T) =
      covDiv0SField (I := I) g₂
          (reLowerPair (I := I) g₂ T
            (-lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₁))) +
        metricTraceFirstTwoField (I := I) (M := M) (s := k + 1) g₂
          (reLowerPair (I := I) g₂ (metricNabla0S (I := I) g₂ T)
            (-lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₁))) := by
  rw [lapComm_reLower_eq (I := I) g₁ g₂ T, nabla2_metric1 (I := I) g₁ g₂]

omit [SigmaCompactSpace M] [I.Boundaryless] in
theorem roughLap_reLower_sub (g₁ g₂ : SmoothRiemannianMetric I M)
    (P : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4) :
    roughLap0SField (I := I) g₁ (reLower (I := I) g₂ g₁ P - P) =
      (reLower (I := I) g₂ g₁ (roughLap0SField (I := I) g₁ P) -
          roughLap0SField (I := I) g₁ P) +
        (covDiv0SField (I := I) g₁
            (reLowerPair (I := I) g₁ P
              (lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₂))) +
          metricTraceFirstTwoField (I := I) (M := M) (s := 4) g₁
            (reLowerPair (I := I) g₁ (metricNabla0S (I := I) g₁ P)
              (lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₂)))) := by
  have h := lapComm_reLower_eq (I := I) g₂ g₁ (k := 3) P
  rw [metricNabla_metricTensor_eq_lapDiffFlux (I := I) g₁ g₂] at h
  have h' : roughLap0SField (I := I) g₁ (reLower (I := I) g₂ g₁ P) =
      reLower (I := I) g₂ g₁ (roughLap0SField (I := I) g₁ P) +
        (covDiv0SField (I := I) g₁
            (reLowerPair (I := I) g₁ P
              (lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₂))) +
          metricTraceFirstTwoField (I := I) (M := M) (s := 4) g₁
            (reLowerPair (I := I) g₁ (metricNabla0S (I := I) g₁ P)
              (lapDiffFlux (I := I) g₁ g₂ (metricTensorField (I := I) g₂)))) := by
    rw [← h]; abel
  rw [roughLap0SField_sub, h']
  abel

end DifferentialGeometry.Geometry
