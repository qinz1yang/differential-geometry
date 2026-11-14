module

public import DifferentialGeometry.Geometry.Curvature.Metric.Conditions
public import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
public import DifferentialGeometry.Geometry.Curvature.Bounds.PersistGeom

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

theorem constantPositiveSectionalCurvatureMetric_iff [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) :
    constantPositiveSectionalCurvatureMetric g ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x (v w : TangentSpace I x),
        LinearIndependent ℝ ![v, w] → Riemannian.sectionalCurvature g x v w = c := by
  constructor
  · rintro ⟨c, hc, hsec⟩
    refine ⟨c, hc, fun x v w hLI => ?_⟩
    have hden : 0 < g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
      simpa only [Riemannian.sectionalCurvatureDenominator_def]
        using Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hLI
    rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div, hsec x v w]
    field_simp [ne_of_gt hden]
  · rintro ⟨c, hc, hsec⟩
    refine ⟨c, hc, fun x v w => ?_⟩
    by_cases hLI : LinearIndependent ℝ ![v, w]
    · have hden : 0 < g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
        simpa only [Riemannian.sectionalCurvatureDenominator_def]
          using Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hLI
      have hcurv := hsec x v w hLI
      rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div] at hcurv
      field_simp [ne_of_gt hden] at hcurv
      linarith
    · rw [Geometry.metricRm04StandardAt_eq_zero_of_not_linearIndependent g x v w hLI]
      have hden := DifferentialGeometry.Geometry.Curvature.gram_eq_zero_of_not_li g x v w hLI
      have hden' : g.inner x v v * g.inner x w w -
          g.inner x v w * g.inner x v w = 0 := by
        simpa only [pow_two] using hden
      rw [hden', mul_zero]

end DifferentialGeometry.Geometry.Curvature
