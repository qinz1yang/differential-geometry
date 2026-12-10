module

public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation
public import DifferentialGeometry.Geometry.Curvature.Bounds.SectionalNorm

public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle Set DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Comparison
open scoped _root_.Manifold ContDiff _root_.Topology _root_.Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I 3 M]
  [SigmaCompactSpace M] [T2Space M]

section Algebra

end Algebra

section Sectional

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [IsManifold I 3 M] [SigmaCompactSpace M] in
theorem sectionalBoundedBelowAt_of_curvature_bound
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    {K : Real} (hK : 0 ≤ K) (y : M)
    (hcurv : nablaKRm04NormSqIntrinsic (I := I) S 0 0 y ≤ K ^ 2) :
    SectionalBoundedBelowAt (I := I) (S.metric 0) y (-K) := by
  have hnorm : normSq0S (I := I) (S.metric 0) y 4
      (metricRm04At (I := I) (M := M) (S.metric 0) y) ≤ K ^ 2 := by
    have h : normSq0S (I := I) (S.metric 0) y 4 (S.rm04 0 y) ≤ K ^ 2 := by
      simpa only [nablaKRm04NormSqIntrinsic, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero,
        Nat.add_zero] using hcurv
    simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, metricRm04_apply] using h
  have hroot : Real.sqrt (normSq0S (I := I) (S.metric 0) y 4
      (metricRm04At (I := I) (M := M) (S.metric 0) y)) ≤ K := by
    calc
      Real.sqrt (normSq0S (I := I) (S.metric 0) y 4
          (metricRm04At (I := I) (M := M) (S.metric 0) y)) ≤
          Real.sqrt (K ^ 2) := Real.sqrt_le_sqrt hnorm
      _ = K := Real.sqrt_sq hK
  exact DifferentialGeometry.Geometry.Curvature.sectionalBoundedBelowAt_neg_of_sqrt_normSq0S_le
    (I := I) (M := M) (S.metric 0) y hroot

end Sectional

end DifferentialGeometry.RicciFlow

end
