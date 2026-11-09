module

public import DifferentialGeometry.Geometry.Metric.Coordinates.LowerAllUpperIndices
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfaceEntropyBasic
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropy
public import DifferentialGeometry.Topology.Order.Interval

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor0SBundle
open MeasureTheory Filter Topology Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
  {T : ℝ} {hT : 0 < T}

private local instance a4Measurable : MeasurableSpace M := borel M
private local instance a4Borel : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [ConnectedSpace M] in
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

end DifferentialGeometry.Geometry
