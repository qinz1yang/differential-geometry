module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.DeTurck.InitialData

@[expose] public section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space M]
  [SigmaCompactSpace M]
omit [SigmaCompactSpace M] in
theorem deTurckRicci_shortTime_existence_of_closed
    (g₀ g_bg : SmoothRiemannianMetric I M) :
    ∃ T : ℝ, ∃ g_DT : ℝ → SmoothRiemannianMetric I M,
      Analysis.Parabolic.QuasiLinear.IsQuasilinearMetricParabolicSolution (I := I)
        (deTurckRicciRHS (I := I) g_bg) g₀ T g_DT := by
  obtain ⟨T, g_DT, hbundle⟩ :=
    deturck_ricci_flow_parabolic_short_time_existence (I := I) g₀ g_bg
  exact ⟨T, g_DT, hbundle.1⟩

end DifferentialGeometry.RicciFlow
