import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Ring
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
import DifferentialGeometry.Geometry.Metric.Pullback.Chart

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {V E H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

theorem pullbackMetricCoefficients_comp_add_smul
    (g : SmoothRiemannianMetric I M) {f : V → M} (b : V) (r : ℝ) {y : V}
    (hf : MDifferentiableAt 𝓘(ℝ, V) I f (b + r • y)) (v w : V) :
    pullbackMetricCoefficients g (fun z => f (b + r • z)) y v w =
      r ^ 2 * pullbackMetricCoefficients g f (b + r • y) v w := by
  let S : V → V := fun z => b + r • z
  have hS : HasFDerivAt S (r • ContinuousLinearMap.id ℝ V) y :=
    ((hasFDerivAt_id y).const_smul r).const_add b
  have hchain := pullbackMetricCoefficients_fderiv_of_eventuallyEq (g := g)
    (f := S) (ψ := f) (r := fun z => f (S z)) (x := y)
    hS.differentiableAt hf (by filter_upwards with z; rfl) v w
  rw [← hchain, hS.fderiv]
  simp only [pullbackMetricCoefficients_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

end DifferentialGeometry.Geometry
