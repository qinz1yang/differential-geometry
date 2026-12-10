module

public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
public import DifferentialGeometry.Geometry.Metric.Trace
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Scaling
public import DifferentialGeometry.Geometry.Metric.Tensor.Scaling

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Curvature.Bounds


open scoped Manifold ContDiff _root_.Topology
open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [IsManifold I ∞ M] [SigmaCompactSpace M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [VectorBundle Real E (TangentSpace I : M → Type _)]
variable [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

noncomputable def ricCovTower
    (g gRef : SmoothRiemannianMetric I M) (s : Nat) :
    TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) (2 + s) :=
  DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) gRef 2
    (DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection
      (I := I) (M := M)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection (I := I) g)
      (DifferentialGeometry.Geometry.Connection.leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g)) s




end DifferentialGeometry.Geometry.Curvature.Bounds

namespace DifferentialGeometry.Geometry.Curvature.Bounds

open scoped _root_.Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [CompleteSpace E] in
theorem ricCovTower_scaleMetric_left (c : ℝ) (hc : 0 < c) (g h : SmoothRiemannianMetric I M)
    (s : ℕ) :
    ricCovTower (I := I) (scaleMetric c hc g) h s = ricCovTower (I := I) g h s := by
  unfold ricCovTower
  simp only [lcConn_scaleMetric]

theorem ricCovTower_scaleMetric_right (c : ℝ) (hc : 0 < c) (g h : SmoothRiemannianMetric I M)
    (s : ℕ) :
    ricCovTower (I := I) g (scaleMetric c hc h) s = ricCovTower (I := I) g h s := by
  unfold ricCovTower
  exact DifferentialGeometry.Geometry.Metric.Tensor.iterCov_scaleMetric h c hc 2 _ s

end DifferentialGeometry.Geometry.Curvature.Bounds

namespace DifferentialGeometry.Geometry.Curvature.Bounds

open scoped Manifold ContDiff _root_.Topology
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem sqrt_normSq0S_ricCovTower_le_curvDerivNorm
    (g : SmoothRiemannianMetric I M) (m : ℕ) (x : M) :
    Real.sqrt (normSq0S g x (2 + m) (ricCovTower g g m x)) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ ((2 + m) + 2)) * CurvatureOperator.Derivatives.curvDerivNorm m g x := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hric : ricCovTower (I := I) g g m =
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.iterCov (I := I) g 2
        (DifferentialGeometry.Geometry.Connection.MetricTrace.metricTraceCovariantFourField
          (I := I) (M := M) g
          (DifferentialGeometry.Geometry.Curvature.metricRm04 (I := I) (M := M) g)) m := by
    unfold ricCovTower
    rw [DifferentialGeometry.Geometry.Curvature.Metric.levi_civita_ricci_section_eq_riemann_trace]
    rfl
  have hsq : normSq0S g x (2 + m) (ricCovTower g g m x) ≤
      (Module.finrank ℝ E : ℝ) ^ ((2 + m) + 2) * CurvatureOperator.Derivatives.curvDerivNormSq m g x := by
    rw [hric]
    have h := DifferentialGeometry.Geometry.Metric.iterRic_normSq_le (I := I) (M := M) g
      (DifferentialGeometry.Geometry.Curvature.metricRm04 (I := I) (M := M) g) m x
    rw [← CurvatureOperator.Derivatives.curvCovDeriv_normSq_eq (I := I) (M := M) g m x] at h
    simpa [CurvatureOperator.Derivatives.curvDerivNormSq] using h
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul (by positivity)] at hsqrt
  exact hsqrt


end DifferentialGeometry.Geometry.Curvature.Bounds
