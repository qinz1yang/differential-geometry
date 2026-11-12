module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

@[expose] public section

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.RicciSoliton

open MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def normalizedShrinkerMass (g : SmoothRiemannianMetric I M) (f : M → ℝ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (Real.exp
    (-f x - ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
    ∂riemannianVolumeMeasure (I := I) (M := M) g

theorem normalizedShrinkerMass_scaleMetric (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) {c : ℝ} (hc : 0 < c) :
    normalizedShrinkerMass (scaleMetric c hc g) f =
      ENNReal.ofReal (Real.sqrt c) ^ Module.finrank ℝ E * normalizedShrinkerMass g f := by
  unfold normalizedShrinkerMass
  rw [volume_scaleMetric, lintegral_smul_measure, smul_eq_mul]

end DifferentialGeometry.Geometry.Metric.RicciSoliton
