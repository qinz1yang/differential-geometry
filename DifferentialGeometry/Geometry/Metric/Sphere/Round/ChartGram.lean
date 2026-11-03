module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Normed.Module.Alternating.Curry
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
public import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.Tactic.Cases
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
public import DifferentialGeometry.Analysis.Integration.Measure.Jacobian.Derivative
public import DifferentialGeometry.Analysis.Multilinear.PredualBasis
public import DifferentialGeometry.Geometry.Operator.DirectionalDerivative

@[expose] public section

noncomputable section

open Manifold Metric Module Set
open scoped Manifold RealInnerProductSpace
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry
namespace Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n : ℕ} [Fact (finrank ℝ E = n + 1)] [NeZero n]

instance instNeZeroFinrankModel : NeZero (finrank ℝ (EuclideanSpace ℝ (Fin n))) := by
  rw [finrank_euclideanSpace_fin]; infer_instance

omit [NeZero n] in
theorem extChartAt_symm_zero_sphere (x₀ : sphere (0 : E) 1) :
    (extChartAt (𝓡 n) x₀).symm 0 = x₀ := by
  have hchart : (extChartAt (𝓡 n) x₀).symm 0 = (stereographic' n (-x₀)).symm 0 := rfl
  rw [hchart]
  apply Subtype.ext
  have hz : ((OrthonormalBasis.fromOrthogonalSpanSingleton n
      (ne_zero_of_mem_unit_sphere (-x₀))).repr.symm (0 : EuclideanSpace ℝ (Fin n)) : E) = 0 := by
    rw [map_zero]; rfl
  simp only [stereographic'_symm_apply]
  rw [hz]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    smul_zero, zero_sub, coe_neg_sphere]
  module

omit [NeZero n] in
theorem chartGramOnE_roundMetric (x₀ : sphere (0 : E) 1)
    (i j : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) (y : EuclideanSpace ℝ (Fin n)) :
    chartGramOnE (roundMetric (E := E) (n := n)) x₀ i j y =
      ⟪dIncl ((extChartAt (𝓡 n) x₀).symm y)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber x₀ i ((extChartAt (𝓡 n) x₀).symm y)),
        dIncl ((extChartAt (𝓡 n) x₀).symm y)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber x₀ j ((extChartAt (𝓡 n) x₀).symm y))⟫ := by
  rw [chartGramOnE_def, DifferentialGeometry.Tensor.Coordinates.chartGramMatrix_apply, roundMetric_inner]

end Geometry
end DifferentialGeometry
