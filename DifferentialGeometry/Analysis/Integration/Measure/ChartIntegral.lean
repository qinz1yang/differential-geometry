module

public import DifferentialGeometry.Analysis.Integration.Measure.Family.Decomposition
public import DifferentialGeometry.Analysis.Integration.Measure.Family.TimeDerivative
public import DifferentialGeometry.Analysis.Integration.Measure.LocalRestriction

@[expose] public section

noncomputable section

open Manifold MeasureTheory Set
open scoped ContDiff Manifold

namespace DifferentialGeometry.Analysis.Integration.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E] [FiniteDimensional Real E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
local instance ChartIntegral.instMeasurableSpace_differentialGeometry_1 : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_riemannianVolumeMeasure_eq_chartDensity_of_tsupport_subset
    [T2Space M] [SigmaCompactSpace M] (g : SmoothRiemannianMetric I M) (alpha : M)
    {f : M → Real} (hf : HasCompactSupport f) (hs : tsupport f ⊆ (chartAt H alpha).source)
    (hm : AEStronglyMeasurable f (Chart.chartLocalMeasure g alpha)) :
    ∫ x, f x ∂Riemannian.riemannianVolumeMeasure (I := I) (M := M) g =
      ∫ y in (extChartAt I alpha).target,
        Chart.chartDensity g alpha ((extChartAt I alpha).symm y) * f ((extChartAt I alpha).symm y)
        ∂Chart.modelHaar := by
  have hvol : ∫ x, f x ∂Riemannian.riemannianVolumeMeasure (I := I) (M := M) g =
      ∫ x, f x ∂Chart.chartLocalMeasure g alpha := by
    have hzero (x : M) (hx : x ∉ tsupport f) : f x = 0 := image_eq_zero_of_notMem_tsupport hx
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
      riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g alpha hf hs,
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  rw [hvol]
  exact Family.integral_chart_ae g alpha f hm

end DifferentialGeometry.Analysis.Integration.Measure
