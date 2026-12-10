module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.ImageLine
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.CurvatureKernel

public section

noncomputable section

open Bundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_parallel_curvatureOperatorImageLine_at_later_time
    [ConnectedSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hdim : Module.finrank ℝ E = 3)
    {s t : ℝ} (hst : s < t) (hreg : Set.Icc s t ⊆ D.regular)
    (hR : ∀ r ∈ Set.Icc s t, ∀ x,
      (⟨metricRm04At (S.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {x₀ : M} (hrank : Module.finrank ℝ (curvatureOperatorImageAt (S.metric t) x₀
      ⟨metricRm04At (S.metric t) x₀,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x₀⟩) = 1) :
    ∃ L : ContMDiffVectorSubbundle (I := I) (F := E) (V := TangentSpace I) (n := ∞),
      L.rank = 1 ∧
      (∀ x, L.fiber x = curvatureOperatorImageAnnihilatorAt (S.metric t) x
        ⟨metricRm04At (S.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x⟩) ∧
      IsParallelSubmoduleFamily (S.metric t) L.fiber := by
  exact exists_smooth_parallel_curvatureOperatorImageLine hdim (S.metric t)
    (metricRm04 (S.metric t))
    (fun x => metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x)
    (fun x => (curvatureOperatorImageAt_finrank_eq_at_later_time S hS hdim hst hreg hR x x₀).trans hrank)
    (curvatureOperatorKernelAt_parallel_at_later_time S hS hdim hst hreg hR)

theorem exists_local_product_of_curvatureOperatorImage_rank_eq_one_at_later_time
    [ConnectedSpace M]
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    (hdim : Module.finrank ℝ E = 3)
    {s t : ℝ} (hst : s < t) (hreg : Set.Icc s t ⊆ D.regular)
    (hR : ∀ r ∈ Set.Icc s t, ∀ x,
      (⟨metricRm04At (S.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {x₀ : M} (hrank : Module.finrank ℝ (curvatureOperatorImageAt (S.metric t) x₀
      ⟨metricRm04At (S.metric t) x₀,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x₀⟩) = 1)
    (x : M) :
    ∃ e : TangentSpace I x,
      e ∈ curvatureOperatorImageAnnihilatorAt (S.metric t) x
        ⟨metricRm04At (S.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.metric t) x⟩ ∧
      (S.metric t).inner x e e = 1 ∧
      HasLocalRiemannianProductAt (S.metric t) x e := by
  obtain ⟨L, hLrank, hLfiber, hLparallel⟩ :=
    exists_parallel_curvatureOperatorImageLine_at_later_time S hS hdim hst hreg hR hrank
  obtain ⟨U, X, hU, hx, hmem, hunit, -, hproduct⟩ :=
    L.exists_local_product_of_rank_eq_one (S.metric t) hLrank hLparallel x
  exact ⟨X x, hLfiber x ▸ hmem x hx, hunit x hx, hproduct⟩

end DifferentialGeometry.RicciFlow
