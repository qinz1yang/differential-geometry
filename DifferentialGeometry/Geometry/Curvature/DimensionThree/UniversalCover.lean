import DifferentialGeometry.Geometry.Curvature.DimensionThree.ExteriorRank
import DifferentialGeometry.Geometry.Metric.UniversalCover.Curvature
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRankNaturality
import DifferentialGeometry.Geometry.Curvature.UniversalCover

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]

theorem metricCurvatureOperatorRankAt_lifted_eq
    (g : SmoothRiemannianMetric I M) (x' : UniversalCover M)
    (hdim : Module.finrank ℝ E = 3) :
    metricCurvatureOperatorRankAt (liftedMetric (I := I) g) x' hdim =
      metricCurvatureOperatorRankAt g (proj x') hdim := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [DifferentialGeometry.Geometry.universalCover_liftedMetric_eq_localPull (I := I) (M := M) g]
  exact metricCurvatureOperatorRankAt_localPull g (proj : UniversalCover M → M)
    (proj_localDiffeo (I := I) (M := M)) x' hdim hdim

theorem curvatureOperatorImageAt_finrank_liftedMetric
    (g : SmoothRiemannianMetric I M) (x' : UniversalCover M)
    (hdim : Module.finrank ℝ E = 3) :
    Module.finrank ℝ (curvatureOperatorImageAt (liftedMetric (I := I) g) x'
      ⟨metricRm04At (liftedMetric (I := I) g) x',
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (liftedMetric (I := I) g) x'⟩) =
      Module.finrank ℝ (curvatureOperatorImageAt g (proj x')
        ⟨metricRm04At g (proj x'), metricRm04At_mem_algebraicCurvatureTensorSubmodule g (proj x')⟩) := by
  rw [← metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank _ x' hdim,
    metricCurvatureOperatorRankAt_lifted_eq g x' hdim]
  exact metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank g (proj x') hdim

end DifferentialGeometry.Geometry.Riemannian.Topology.UniversalCover
