import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.SpecificLimits.Basic
import DifferentialGeometry.Analysis.Elliptic.Planar.StreamFunction
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Mollification
import DifferentialGeometry.Analysis.Calculus.DifferentialForms.PlanarPoincare

set_option autoImplicit false

noncomputable section

open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff Convolution

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem exists_contDiff_one_stream_function_of_continuousOn_hasWeakDiv_zero
    (a : V) (R : ℝ) (hR : 0 < R) {F : V → V}
    (hF : ContinuousOn F (ball a R)) (hdiv : DeGiorgi.HasWeakDiv 0 F (ball a R)) :
    ∃ s : V → ℝ, ContDiffOn ℝ 1 s (ball a (R / 2)) ∧ s a = 0 ∧
      ∀ x ∈ ball a (R / 2), HasFDerivAt s (planarFluxForm F x) x := by
  exact exists_contDiff_one_streamFunction_of_continuousOn_hasWeakDiv_zero a R hR hF hdiv

end DifferentialGeometry.Analysis
