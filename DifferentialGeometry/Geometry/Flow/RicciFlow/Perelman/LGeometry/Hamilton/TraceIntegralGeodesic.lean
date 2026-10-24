import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Hamilton.Basic
import DifferentialGeometry.Geometry.Metric.Defs
import DifferentialGeometry.Analysis.Calculus.Integration.WeightedIdentity

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

theorem integral_lHamSq_mul_eq_of_geodesic
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (T : ℝ) (alpha : ℝ → M) {a l r : ℝ}
    (hl : 0 < l) (hlr : l ≤ r)
    (hgeo : IsLRegularizedGeodesicOn S T alpha (Ioo l r))
    (hcont : ContinuousOn (lRegularizedLagrangian S T alpha) (Icc l r))
    (hHam : IntervalIntegrable (lHamSq S T alpha) volume l r) :
    4 * (∫ s in l..r, ((s - a) / s) ^ 2 * lHamSq S T alpha s) =
      (∫ s in l..r, (1 - a ^ 2 / s ^ 2) * lRegularizedLagrangian S T alpha s) -
        (((r - a) ^ 2 / r) * lRegularizedLagrangian S T alpha r -
          ((l - a) ^ 2 / l) * lRegularizedLagrangian S T alpha l) := by
  have hcurve : IsLRegularizedCurveOn S T alpha (Ioo l r) (alpha 0)
      ((1 / 2 : ℝ) • lVelocity (I := I) alpha 0) := by
    refine ⟨rfl, ?_, hgeo⟩
    rw [two_smul, ← add_smul]
    norm_num
  exact DifferentialGeometry.Analysis.Calculus.Integration.integral_weighted_mul_eq_of_hasDerivAt_mul
    (L := lRegularizedLagrangian S T alpha) (H := lHamSq S T alpha)
    hl hlr hcont hHam (fun s hs => lLagMul_deriv S hS T hcurve hs)

end DifferentialGeometry.RicciFlow.Perelman
