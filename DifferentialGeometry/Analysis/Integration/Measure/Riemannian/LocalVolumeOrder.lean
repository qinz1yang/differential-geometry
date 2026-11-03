module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.MetricComparison

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Bundle Manifold Set MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance localVolumeOrderModelMeasurable : MeasurableSpace E := borel E
private local instance localVolumeOrderModelBorel : BorelSpace E := ⟨rfl⟩
local instance localVolumeOrderMeasurable : MeasurableSpace M := borel M
private local instance localVolumeOrderBorel : BorelSpace M := ⟨rfl⟩

theorem riemannianVolumeMeasure_le_on
    (g h : SmoothRiemannianMetric I M) {U : Set M} (hU : MeasurableSet U)
    {Q : ℝ} (hQ : 0 < Q)
    (hcomp : ∀ x ∈ U, ∀ v : TangentSpace I x,
      h.inner x v v ≤ Q * g.inner x v v) :
    riemannianVolumeMeasure (I := I) (M := M) h U ≤
      ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) *
        riemannianVolumeMeasure (I := I) (M := M) g U := by
  have h := DifferentialGeometry.Integral.Measure.volumeMeasure_restrict_le
    (I := I) (M := M) g h hQ hU hcomp
  have h' := Measure.le_iff.mp h U hU
  simpa only [Measure.restrict_apply hU, Measure.smul_apply, smul_eq_mul, inter_self] using h'

theorem riemannianVolumeMeasure_restrict_le_of_inner_le_on
    (g h : SmoothRiemannianMetric I M) {U : Set M} (hU : MeasurableSet U)
    {Q : ℝ} (hQ : 0 < Q)
    (hcomp : ∀ x ∈ U, ∀ v : TangentSpace I x,
      h.inner x v v ≤ Q * g.inner x v v) :
    (riemannianVolumeMeasure (I := I) (M := M) h).restrict U ≤
      ENNReal.ofReal (Real.sqrt (Q ^ Module.finrank ℝ E)) •
        (riemannianVolumeMeasure (I := I) (M := M) g).restrict U :=
  DifferentialGeometry.Integral.Measure.volumeMeasure_restrict_le g h hQ hU hcomp

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
