module

public import DifferentialGeometry.Analysis.Elliptic.MetricExtension

public section

open DifferentialGeometry.Geometry.Operator

section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators

namespace DifferentialGeometry.Analysis.Elliptic.TensorRegularity.ChartPullbackSmoothness





variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [NeZero (Module.finrank ℝ E)] in
theorem chartInvGramMatrix_pullback_contDiffOn_chartTarget
    (g : SmoothRiemannianMetric I M) (α : M)
    (k l : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        chartInvGramMatrix (I := I) g α
          ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) k l)
      (chartTargetEuclid (I := I) (M := M) α) :=
  invGramOnEuclid_contDiffOn (I := I) g α k l




end DifferentialGeometry.Analysis.Elliptic.TensorRegularity.ChartPullbackSmoothness

end
