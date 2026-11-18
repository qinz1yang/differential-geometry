module

public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropy

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem totalScalarCurvature_eq_area_mul_of_spatially_constant
    (g : SmoothRiemannianMetric I M)
    (hconstant : ∃ c : Real, ∀ y : M, metricScalarAt (I := I) g y = c) (x : M) :
    totalScalarCurvature g = surfaceArea g * metricScalarAt (I := I) g x := by
  obtain ⟨c, hc⟩ := hconstant
  have heq : (fun y : M => metricScalarAt (I := I) g y) =
      fun _ : M => metricScalarAt (I := I) g x := by
    funext y
    exact (hc y).trans (hc x).symm
  unfold totalScalarCurvature
  rw [heq, integral_const, smul_eq_mul]
  rfl

end DifferentialGeometry.Geometry.Curvature

end
