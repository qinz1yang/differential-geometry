module

public import DifferentialGeometry.Analysis.Integration.MulLogMinimum
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyBasic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def totalScalarCurvature (g : SmoothRiemannianMetric I M) : ℝ :=
  ∫ x, metricScalarAt (I := I) g x ∂(riemannianVolumeMeasure (I := I) (M := M) g)

def meanScalarCurvature (g : SmoothRiemannianMetric I M) : ℝ :=
  totalScalarCurvature g / surfaceArea g

def surfaceEntropy (g : SmoothRiemannianMetric I M) : ℝ :=
  ∫ x, metricScalarAt (I := I) g x *
    Real.log (metricScalarAt (I := I) g x * surfaceArea g)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)

theorem exists_totalScalarCurvature_le_scalar_mul_area (g : SmoothRiemannianMetric I M)
    [Nonempty M] : ∃ x, totalScalarCurvature g ≤ metricScalarAt g x * surfaceArea g := by
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := M))
    (metricScalar_smooth g).continuous.continuousOn
  refine ⟨x, ?_⟩
  let μ := riemannianVolumeMeasure I M g
  let _ : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hint : Integrable (metricScalarAt g) μ :=
    (metricScalar_smooth g).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc totalScalarCurvature g = ∫ y, metricScalarAt g y ∂μ := rfl
    _ ≤ ∫ _y, metricScalarAt g x ∂μ :=
        integral_mono hint (integrable_const _) fun y => hx (Set.mem_univ y)
    _ = metricScalarAt g x * surfaceArea g := by
        rw [integral_const, smul_eq_mul, mul_comm]
        rfl

end DifferentialGeometry.Geometry.Curvature

end
