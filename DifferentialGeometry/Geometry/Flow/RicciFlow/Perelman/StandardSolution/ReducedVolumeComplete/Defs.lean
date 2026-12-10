module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.Defs

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [PseudoMetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {D : Analysis.TimeInterval.RealTimeInterval}

private local instance redVolumeMeasurableSpaceE : MeasurableSpace E := borel E
private local instance redVolumeBorelSpaceE : BorelSpace E := ⟨rfl⟩
private local instance redVolumeMeasurableSpaceM : MeasurableSpace M := borel M
private local instance redVolumeBorelSpaceM : BorelSpace M := ⟨rfl⟩

section VolumeDefinition

variable [T2Space M] [SigmaCompactSpace M]

noncomputable def redVolume
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (T : ℝ) (x : M) (tau : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal
    (DifferentialGeometry.RicciFlow.Perelman.redDensity S T x y tau)
    ∂riemannianVolumeMeasure (I := I) (M := M)
      (S.metric (T - tau))

end VolumeDefinition

end DifferentialGeometry.RicciFlow

end
