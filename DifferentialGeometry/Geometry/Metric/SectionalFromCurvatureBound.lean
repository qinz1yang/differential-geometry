import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
import DifferentialGeometry.Geometry.Curvature.Algebraic.Form
import DifferentialGeometry.Geometry.Curvature.Algebraic.Tensor
import DifferentialGeometry.Geometry.Curvature.Algebraic.TensorMetric
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.MetricComparison
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
import DifferentialGeometry.Geometry.Curvature.Algebraic.SectionalLowerBound
import DifferentialGeometry.Geometry.Comparison.SectionalLowerBound
import DifferentialGeometry.Geometry.Curvature.Bounds.SectionalNorm
import DifferentialGeometry.Geometry.Curvature.SectionalOrthonormalization

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Bundle Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian
open scoped _root_.Manifold ContDiff _root_.Topology Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M]

section Algebra

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem metricRm04StandardAt_sub_smul_self
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) (c : Real) :
    metricRm04StandardAt (I := I) (M := M) g x v (w - c • v) (w - c • v) v =
      metricRm04StandardAt (I := I) (M := M) g x v w w v := by
  simpa using
    (DifferentialGeometry.Geometry.IsAlgCurvForm.pair_shear
      (mem_algebraicCurvatureTensorSubmodule.mp
        (metricRm04At_mem_algebraicCurvatureTensorSubmodule (I := I) (M := M) g x))
      v w 1 c)

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [IsManifold I 2 M]
  [IsManifold I 3 M] [SigmaCompactSpace M] [T2Space M] in
theorem abs_metricRm04StandardAt_le
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    |metricRm04StandardAt (I := I) (M := M) g x v w w v| ≤
      Real.sqrt (normSq0S (I := I) g x 4
          (metricRm04At (I := I) (M := M) g x)) *
        (g.inner x v v * g.inner x w w) := by
  classical
  obtain ⟨basis, hON⟩ := exists_orthonormal_basis (I := I) g x
  have hvv : 0 ≤ g.inner x v v :=
    DifferentialGeometry.metric_inner_self_nonneg
      (I := I) (M := M) g x v
  have hww : 0 ≤ g.inner x w w :=
    DifferentialGeometry.metric_inner_self_nonneg
      (I := I) (M := M) g x w
  have hprod :
      (∏ a : Fin 4, Real.sqrt (g.inner x
          ((vec4 (I := I) v w w v) a) ((vec4 (I := I) v w w v) a))) =
        g.inner x v v * g.inner x w w := by
    rw [Fin.prod_univ_four]
    change Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) *
        Real.sqrt (g.inner x w w) * Real.sqrt (g.inner x v v) =
      g.inner x v v * g.inner x w w
    calc Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x w w) *
          Real.sqrt (g.inner x w w) * Real.sqrt (g.inner x v v)
        = Real.sqrt (g.inner x v v) ^ 2 * Real.sqrt (g.inner x w w) ^ 2 := by ring
      _ = g.inner x v v * g.inner x w w := by
          rw [Real.sq_sqrt hvv, Real.sq_sqrt hww]
  have hCS := abs_apply_le_sqrt_normSq0S (I := I) g x 4 basis hON
    (metricRm04At (I := I) (M := M) g x) (vec4 (I := I) v w w v)
  rw [hprod] at hCS
  exact hCS

end Algebra

section Sectional

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem sectionalBoundedBelowAt_neg_sqrt_of_normSq0S_le
    (g : SmoothRiemannianMetric I M) (y : M) {C : Real}
    (hC : normSq0S (I := I) g y 4 (metricRm04At (I := I) (M := M) g y) ≤ C) :
    SectionalBoundedBelowAt (I := I) g y (-Real.sqrt C) := by
  let _h2 : IsManifold I 2 M := inferInstance
  let _h3 : IsManifold I 3 M := inferInstance
  let N : Real :=
    Real.sqrt (normSq0S (I := I) g y 4 (metricRm04At (I := I) (M := M) g y))
  have hN : SectionalBoundedBelowAt (I := I) g y (-N) :=
    DifferentialGeometry.Geometry.Curvature.sectionalBoundedBelowAt_neg_of_sqrt_normSq0S_le
      (I := I) (M := M) g y (C := N) le_rfl
  refine DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelowAt.mono hN ?_
  dsimp only [N]
  linarith [Real.sqrt_le_sqrt hC]

end Sectional

end DifferentialGeometry.RicciFlow

end
