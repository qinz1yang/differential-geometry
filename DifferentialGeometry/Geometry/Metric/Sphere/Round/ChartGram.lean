import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Geometry.Manifold.DerivationBundle
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.LinearAlgebra.Alternating.DomCoprod
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.Cases
import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric
import DifferentialGeometry.Geometry.Operator.Hessian.Basic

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
