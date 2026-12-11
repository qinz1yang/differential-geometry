module

public import DifferentialGeometry.Geometry.Comparison.DistanceFamily
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic

public section

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

theorem exists_ricci_bound_on_distance_ball_on_compact
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) {J : Set ℝ} (hJ : IsCompact J)
    (hslab : J ⊆ D.carrier)
    (hcomplete : ∀ t ∈ J, RiemannianMetricComplete (I := I) (S.metric t))
    (O : M) (R : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ J, ∀ y : M,
      riemannianEDistOf (I := I) (S.metric t) O y ≤ ENNReal.ofReal R →
      ∀ v : TangentSpace I y, |ricciTensor (I := I) (S.metric t) y v v| ≤
        K * (S.metric t).inner y v v := by
  obtain ⟨K, hK, hbound⟩ := exists_uniform_tensor_quadratic_bound_on_distance_ball
    (I := I) (M := M) S.metric (fun t y => S.ricci t y) hJ
    (hS.smoothMetric.metricTensor_cont.mono hslab) (hS.ricciCont.mono hslab)
    hcomplete O R
  refine ⟨K, hK, ?_⟩
  intro t ht y hy v
  have hquad : tensorQuadraticForm (I := I) (M := M) (S.ricci t y) v =
      ricciTensor (I := I) (S.metric t) y v v := by
    simp only [tensorQuadraticForm, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricci_apply, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt]
    convert metricRicciAt_apply_eq_ricciTensor (I := I) (S.metric t) y v v using 2
    funext i
    fin_cases i <;> rfl
  rw [← hquad]
  exact hbound t ht y hy v

end DifferentialGeometry.RicciFlow
