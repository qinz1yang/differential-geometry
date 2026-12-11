module

public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropy
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyBasic
public import DifferentialGeometry.Geometry.Comparison.Volume.DiffeomorphVolume
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Pullback

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open MeasureTheory
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 1 N := IsManifold.of_le (n := ∞) (by decide)

variable [BoundarylessManifold I M] [BoundarylessManifold I N]

theorem totalScalarCurvature_pullbackMetric
    (g : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N) :
    totalScalarCurvature (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Phi) = totalScalarCurvature g := by
  unfold totalScalarCurvature
  simp_rw [metricScalarAt_pullback]
  exact integral_pullbackMetric_comp g Phi (fun y => metricScalarAt (I := I) g y)

theorem surfaceEntropy_pullbackMetric
    (g : SmoothRiemannianMetric I N) (Phi : M ≃ₘ⟮I, I⟯ N) :
    surfaceEntropy (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric g Phi) = surfaceEntropy g := by
  unfold surfaceEntropy
  simp_rw [metricScalarAt_pullback, surfaceArea_pullbackMetric]
  exact integral_pullbackMetric_comp g Phi
    (fun y => metricScalarAt (I := I) g y *
      Real.log (metricScalarAt (I := I) g y * surfaceArea g))

end DifferentialGeometry.Geometry.Curvature
