module

public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Topology.Manifold.Background
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Basic
public import DifferentialGeometry.Geometry.Metric.Gluing
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.Sequences.DiagonalSubsequence

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

theorem metricScalarAt_le_nine_abs_of_curvDerivNormSq_zero {M : Type*} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric ThreeModel M) (x : M) {K : ℝ}
    (h : curvDerivNormSq 0 g x ≤ K ^ 2) :
    metricScalarAt g x ≤ 9 * |K| := by
  have hsq : Real.sqrt (normSq0S g x 4 (metricRm04At g x)) ≤ |K| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt h
  have hrank0 : Module.finrank ℝ ThreeSpace = 3 := by simp [ThreeSpace]
  have hrank : Module.finrank ℝ (TangentSpace ThreeModel x) = 3 := hrank0
  have h1 := (le_abs_self _).trans ((scalar_abs_le_rm g x).trans
    (mul_le_mul_of_nonneg_left hsq (by positivity)))
  rw [hrank] at h1
  norm_num at h1
  exact h1

end DifferentialGeometry.RicciFlow.LongTime
