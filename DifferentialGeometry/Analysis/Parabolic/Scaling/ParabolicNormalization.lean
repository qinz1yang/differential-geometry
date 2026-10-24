import Mathlib.Geometry.Manifold.Algebra.LieGroup
import DifferentialGeometry.Analysis.Parabolic.Energy.ParabolicLocalAlgebra
import DifferentialGeometry.Analysis.Parabolic.Operator.Quotient

set_option autoImplicit false
noncomputable section

open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem parabolic_div_at_zero_unit_denominator
    (G : MetricConnectionFamily (I := I) (M := M) ℝ)
    (T t : ℝ) (b d : ℝ → M → ℝ) (x : M)
    (hbtime :
      DifferentiableWithinAt ℝ (fun s => b s x) (Icc 0 T) t)
    (hdtime :
      DifferentiableWithinAt ℝ (fun s => d s x) (Icc 0 T) t)
    (hbspace : ContMDiff I 𝓘(ℝ, ℝ) ∞ (b t))
    (hdspace : ContMDiff I 𝓘(ℝ, ℝ) ∞ (d t))
    (hbzero : b t x = 0)
    (hdone : d t x = 1)
    (hdgrad :
      gradientFun (I := I) (G.metric t) (d t) x = 0) :
    parabolicOperatorWithDrift G T (fun _ _ => 0)
        (fun s y => b s y / d s y) t x =
      parabolicOperatorWithDrift G T (fun _ _ => 0) b t x := by
  exact parabolicOperator_div_eq_of_value_eq_zero_of_gradient_eq_zero
    G T t (fun _ _ => 0) b d x hbzero hdone hdgrad
    hbtime hdtime (hbspace.contMDiffAt.of_le (by simp))
    (hdspace.contMDiffAt.of_le (by simp))

end DifferentialGeometry.Analysis
