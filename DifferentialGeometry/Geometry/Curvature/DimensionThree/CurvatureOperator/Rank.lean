module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.SurfaceProductRank

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem curvatureOperatorImageAt_finrank_prod_real_eq_one_and_ne_two_of_scalar_ne_zero
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    (x : M × ℝ) (hscalar : metricScalarAt g x.1 ≠ 0) :
    (Module.finrank ℝ
        (curvatureOperatorImageAt (g.prod (euclideanMetric (E := ℝ))) x
          ⟨metricRm04At (g.prod (euclideanMetric (E := ℝ))) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (g.prod (euclideanMetric (E := ℝ))) x⟩) = 1) ∧
      (Module.finrank ℝ
        (curvatureOperatorImageAt (g.prod (euclideanMetric (E := ℝ))) x
          ⟨metricRm04At (g.prod (euclideanMetric (E := ℝ))) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule
              (g.prod (euclideanMetric (E := ℝ))) x⟩) ≠ 2) :=
  ⟨curvatureOperatorImageAt_finrank_prod_real_eq_one_of_scalar_ne_zero g hdim x hscalar,
    by
      rw [curvatureOperatorImageAt_finrank_prod_real_eq_one_of_scalar_ne_zero g hdim x hscalar]
      omega⟩

end DifferentialGeometry.Geometry.Curvature.DimensionThree

end
