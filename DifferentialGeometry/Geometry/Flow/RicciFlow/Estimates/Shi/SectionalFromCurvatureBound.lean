import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import DifferentialGeometry.Geometry.Comparison.RadialHessianLowerBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation
import DifferentialGeometry.Geometry.Metric.SectionalFromCurvatureBound
import DifferentialGeometry.Geometry.Metric.SolutionBasic

open DifferentialGeometry.RicciFlow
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

end Algebra

section Sectional

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem sectionalBoundedBelowAt_of_curvature_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {K : Real} (hK : 0 ≤ K) (y : M)
    (hcurv : nablaKRm04NormSqIntrinsic (I := I) S 0 0 y ≤ K ^ 2) :
    SectionalBoundedBelowAt (I := I) (S.base.metric 0) y (-K) := by
  let _h3 : IsManifold I 3 M := inferInstance
  have hnorm : normSq0S (I := I) (S.base.metric 0) y 4
      (metricRm04At (I := I) (M := M) (S.base.metric 0) y) ≤ K ^ 2 := by
    have h : normSq0S (I := I) (S.base.metric 0) y 4 (S.base.rm04 0 y) ≤ K ^ 2 := by
      simpa only [nablaKRm04NormSqIntrinsic, nablaKRm04Field_zero,
        Nat.add_zero] using hcurv
    simpa only [SolutionFamily.rm04, metricRm04_apply] using h
  have hroot : Real.sqrt (normSq0S (I := I) (S.base.metric 0) y 4
      (metricRm04At (I := I) (M := M) (S.base.metric 0) y)) ≤ K := by
    calc
      Real.sqrt (normSq0S (I := I) (S.base.metric 0) y 4
          (metricRm04At (I := I) (M := M) (S.base.metric 0) y)) ≤
          Real.sqrt (K ^ 2) := Real.sqrt_le_sqrt hnorm
      _ = K := Real.sqrt_sq hK
  exact DifferentialGeometry.Geometry.Curvature.sectionalBoundedBelowAt_neg_of_sqrt_normSq0S_le
    (I := I) (M := M) (S.base.metric 0) y hroot

end Sectional

end DifferentialGeometry.RicciFlow

end
