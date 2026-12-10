module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Conjugate.Sard
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.CutLocus.Defs
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.ChartNull

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle _root_.Manifold MeasureTheory Set
open scoped ContDiff _root_.Manifold _root_.Topology

open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
theorem lConjugateImage_null
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) (x : M) (tau : Real) (g : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure (I := I) (M := M) g
      {y : M | ∃ Z : TangentSpace I x,
        IsLConjugate S D T x Z tau ∧ lExp S D T x Z tau = y} = 0 := by
  classical
  change riemannianMeasure (I := I) g (chartAtlasPOU I M)
    {y : M | ∃ Z : TangentSpace I x,
      IsLConjugate S D T x Z tau ∧ lExp S D T x Z tau = y} = 0
  apply DifferentialGeometry.Analysis.Integration.Measure.Chart.riemannianMeasure_null_of_chartLocalMeasure
  intro alpha
  apply DifferentialGeometry.Analysis.Integration.Measure.Chart.chartLocalMeasure_null_of_chart_image_null
  apply measure_mono_null _ (lConjugateChart_null S hS T x tau alpha)
  rintro _ ⟨y, ⟨hy, hysource⟩, rfl⟩
  rcases hy with ⟨Z, hconj, hend⟩
  refine ⟨(Z : E), ⟨hconj, ?_⟩, ?_⟩
  · simpa only [hend] using hysource
  · simp only [hend]

omit [NeZero (Module.finrank ℝ E)] in
theorem lCutConj_null
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn (I := I) S D)
    (T : Real) (x : M) (tau : Real) (g : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure (I := I) (M := M) g
      (lCutConj S D T x tau) = 0 := by
  apply measure_mono_null _ (lConjugateImage_null S hS T x tau g)
  rintro y ⟨Z, _hcut, hconj, hend⟩
  exact ⟨Z, hconj, hend⟩

end DifferentialGeometry.RicciFlow.Perelman
