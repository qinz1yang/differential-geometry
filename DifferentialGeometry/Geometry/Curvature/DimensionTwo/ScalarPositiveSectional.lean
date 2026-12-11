module

public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SectionalCurvature
public import DifferentialGeometry.Geometry.Curvature.PositiveSectional

public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature.DimensionTwo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

theorem hasPositiveSectionalCurvature_of_forall_metricScalarAt_pos_of_finrank_eq_two
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    (hscalar : ∀ x : M, 0 < DifferentialGeometry.Geometry.Curvature.metricScalarAt (I := I) g x) :
    DifferentialGeometry.Geometry.HasPositiveSectionalCurvature (I := I) g := by
  intro x v w hvw
  have hpos := sectionalCurvature_pos_of_metricScalarAt_pos_of_finrank_eq_two
    (I := I) g hdim x (hscalar x) v w hvw
  rw [Riemann.sectionalCurvature_eq_metricRm04StandardAt_div (I := I) g x v w] at hpos
  exact (div_pos_iff_of_pos_right
    (DifferentialGeometry.Geometry.gram_determinant_pos (I := I) g x v w hvw)).mp hpos

end DifferentialGeometry.Geometry.Curvature.DimensionTwo
