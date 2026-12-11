module

public import DifferentialGeometry.Geometry.Metric.Family.Basic
public import DifferentialGeometry.Analysis.Parabolic.ScalarHeat.TimeDependent
public import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.CubicBarrier

public section

set_option autoImplicit false

noncomputable section

open Bundle Set
open scoped Manifold ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Parabolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [IsManifold I 2 M] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem cubic_heat_subsolution_le_curvature_norm_sq_barrier
    [CompactSpace M] [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (G : DifferentialGeometry.Geometry.Metric.Family.MetricConnectionFamily (I := I) (M := M) Real)
    {c0 Q0 T : Real} (hc0 : 0 < c0) (hQ0 : 0 < Q0)
    (hT0 : 0 ≤ T) (hTspan : T ≤ cubicDoublingTime c0 Q0)
    (u : Real -> M -> Real)
    (hsub : IsHeatPotSubsolutionOn (TimeInterval.RealTimeInterval.closed 0 T hT0) G
      (fun t x => c0 * Real.sqrt (u t x)) u)
    (hinit : ∀ x : M, u 0 x ≤ Q0 ^ 2) :
    ∀ t : Real, t ∈ Set.Icc 0 T -> ∀ x : M,
      u t x ≤ DifferentialGeometry.Analysis.Parabolic.cubicBarrier c0 Q0 t := by
  have hTspan' : T ≤ cubicDoublingTime c0 Q0 := hTspan
  have hmain := heat_subsolution_le_of_cubic_reaction (I := I) G hc0 hQ0 hT0 hTspan' u hsub hinit
  intro t ht x
  exact hmain t ht x

end DifferentialGeometry.Analysis.Parabolic
