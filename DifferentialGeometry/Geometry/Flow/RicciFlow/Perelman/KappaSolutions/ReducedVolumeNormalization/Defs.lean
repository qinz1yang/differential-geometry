module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Cost.Defs

@[expose] public section

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.MeasureTheory
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped _root_.Manifold ContDiff _root_.Topology

section Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance defsMeasurableSpace : MeasurableSpace M := borel M
private local instance defsBorelSpace : BorelSpace M := ⟨rfl⟩

def intrinsicReducedVolume
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (T : ℝ) (p : M) (tau : ℝ) : ENNReal :=
  ∫⁻ x, ENNReal.ofReal (Real.exp
    (-(lCost S T p x tau / (2 * Real.sqrt tau)) -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log tau -
      ((Module.finrank ℝ E : ℝ) / 2) * Real.log (4 * Real.pi)))
    ∂riemannianVolumeMeasure (I := I) (M := M) (S.metric (T - tau))

def IsHamiltonNormalizedPotential (g : SmoothRiemannianMetric I M) (f : M → ℝ) : Prop :=
  ∀ x : M, metricScalarAt g x +
    g.inner x (gradientFun g f x) (gradientFun g f x) = f x

end Intrinsic

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
