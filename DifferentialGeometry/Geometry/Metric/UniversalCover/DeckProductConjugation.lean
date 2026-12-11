module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Subpath
public import DifferentialGeometry.Geometry.Metric.ProductIsometry

public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Metric.UniversalCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [T2Space N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ E' K}
  {U : Type*} [TopologicalSpace U] [ChartedSpace K U]
  [IsManifold J ∞ U] [T2Space U]

theorem exists_affine_product_conjugate_of_isometry
    [ConnectedSpace N]
    (g : SmoothRiemannianMetric I N) (hdim : Module.finrank ℝ E = 2)
    (hscalar : ∀ x, Curvature.metricScalarAt g x ≠ 0)
    (G : SmoothRiemannianMetric J U)
    (F : Diffeomorph (I.prod 𝓘(ℝ, ℝ)) J (N × ℝ) U ∞)
    (hF : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross G F =
      g.prod (euclideanMetric (E := ℝ)))
    (Φ : Diffeomorph J J U U ∞)
    (hΦ : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross G Φ = G) :
    ∃ (φ : N ≃ₘ⟮I, I⟯ N) (ε c : ℝ),
      (ε = 1 ∨ ε = -1) ∧ DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g φ = g ∧
        ∀ y r, (F.trans (Φ.trans F.symm)) (y, r) = (φ y, ε * r + c) := by
  have hFsym : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (g.prod (euclideanMetric (E := ℝ))) F.symm = G :=
    (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_symm_eq_iff.mp hF)
  have hconj : DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
      (g.prod (euclideanMetric (E := ℝ)))
      (F.trans (Φ.trans F.symm)) = g.prod (euclideanMetric (E := ℝ)) := by
    calc
      DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (g.prod (euclideanMetric (E := ℝ)))
          (F.trans (Φ.trans F.symm)) =
        DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
            (g.prod (euclideanMetric (E := ℝ))) (Φ.trans F.symm)) F := by
          exact (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans
            (g.prod (euclideanMetric (E := ℝ))) F (Φ.trans F.symm)).symm
      _ = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
            (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
              (g.prod (euclideanMetric (E := ℝ))) F.symm) Φ) F := by
          exact congrArg (fun q => DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross q F)
            (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetricCross_trans
              (g.prod (euclideanMetric (E := ℝ))) Φ F.symm).symm
      _ = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross
          (DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross G Φ) F := by rw [hFsym]
      _ = DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross G F := by rw [hΦ]
      _ = g.prod (euclideanMetric (E := ℝ)) := hF
  exact exists_prod_affine_isometry_of_scalar_ne_zero g hdim hscalar
    (F.trans (Φ.trans F.symm)) hconj

end DifferentialGeometry.Geometry.Metric.UniversalCover
