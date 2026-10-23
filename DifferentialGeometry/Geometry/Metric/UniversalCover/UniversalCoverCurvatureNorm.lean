import DifferentialGeometry.Geometry.Curvature.Metric.SectionalCone
import DifferentialGeometry.Geometry.Metric.UniversalCover.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Bundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Convex
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [LocallyPathConnectedSpace M]
  [SemilocallySimplyConnectedSpace M] [Inhabited M]

theorem metricRmNormSq_lifted_bound_on
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (C : ℝ)
    (hbound : ∀ t ∈ J, ∀ x : M,
      normSq0S (I := I) (g t) x 4 (metricRm04At (I := I) (g t) x) ≤ C) :
    ∀ t ∈ J, ∀ x' : UniversalCover M,
      normSq0S (I := I) (UniversalCover.liftedMetric (I := I) (g t)) x' 4
        (metricRm04At (I := I) (UniversalCover.liftedMetric (I := I) (g t)) x') ≤
          C := by
  intro t ht x'
  rw [UniversalCover.normSq0S_metricRm04At_liftedMetric]
  exact hbound t ht (UniversalCover.proj x')

theorem metricRm04_lifted_mem_sectionalNonnegativeCone_iff
    (g : SmoothRiemannianMetric I M) (x' : UniversalCover M) :
    metricRm04At (I := I) (UniversalCover.liftedMetric (I := I) g) x' ∈
        tensor04SectionalNonnegativeCone (I := I) ↔
      metricRm04At (I := I) g (UniversalCover.proj x') ∈
        tensor04SectionalNonnegativeCone (I := I) := by
  rw [metricRm04At_mem_tensor04SectionalNonnegativeCone_iff,
    metricRm04At_mem_tensor04SectionalNonnegativeCone_iff]
  constructor
  · intro h v w
    exact (h v w).trans_eq (UniversalCover.metricRm_lifted (I := I) g x' v w w v)
  · intro h v w
    exact (h v w).trans_eq (UniversalCover.metricRm_lifted (I := I) g x' v w w v).symm


end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
