module

public import DifferentialGeometry.Analysis.Integration.MulLogMinimum
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyBasic
public import DifferentialGeometry.Geometry.Neck.ModelWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic
public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropy

@[expose] public section



set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open MeasureTheory
open DifferentialGeometry.Analysis.Integration
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [CompactSpace M] in
theorem metricScalarAt_scaleMetric
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (x : M) :
    metricScalarAt (I := I) (scaleMetric c hc g) x = c⁻¹ * metricScalarAt (I := I) g x := by
  let S : SolutionOn (I := I) (M := M) ancientTimeInterval :=
    ⟨⟨fun _ => g⟩⟩
  have h := congrFun (congrFun (parabolicSolution_scalar (I := I) S 0 c hc
    (by change (0 : ℝ) ≤ 0; exact le_rfl)) 0) x
  change metricScalarAt (I := I) (scaleMetric c hc g) x =
    c⁻¹ * metricScalarAt (I := I) g x at h
  exact h

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
