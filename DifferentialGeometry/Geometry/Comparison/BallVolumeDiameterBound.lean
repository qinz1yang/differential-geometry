module

public import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SurfaceEntropyBasic
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
public import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
public import DifferentialGeometry.Geometry.Metric.Packing
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Order.CompletePartialOrder

@[expose] public section


open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open MeasureTheory Topology Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]

private local instance packingMeasurable : MeasurableSpace M := borel M
private local instance packingBorel : BorelSpace M := ⟨rfl⟩

section

open _root_.Bundle

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem riemannianEDistOf_toReal_lt_of_ball_volume (g : SmoothRiemannianMetric I M) {r v : ℝ}
    (hr : 0 < r) (hv : 0 < v)
    (hball : ∀ z, ENNReal.ofReal v ≤
      riemannianVolumeMeasure I M g {w | riemannianEDistOf g z w < ENNReal.ofReal r})
    (x y : M) : (riemannianEDistOf g x y).toReal < 2 * r * (surfaceArea g / v) := by
  let μ := riemannianVolumeMeasure I M g
  let _ : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  let : ConnectedSpace M := ‹ConnectedSpace M›
  have h := DifferentialGeometry.Geometry.Metric.edist_lt_of_ball_measure_ge
    (X := M) (μ := μ) hr hv ?_ x y
  · have h' : riemannianEDistOf g x y < ENNReal.ofReal (2 * r * μ.real univ / v) := h
    calc
      (riemannianEDistOf g x y).toReal < 2 * r * μ.real univ / v :=
        ENNReal.toReal_lt_of_lt_ofReal h'
      _ = 2 * r * (surfaceArea g / v) := by
        rw [surfaceArea]
        dsimp only [μ]
        ring
  · intro z
    have hset : Metric.eball z (ENNReal.ofReal r) =
        {w | riemannianEDistOf g z w < ENNReal.ofReal r} := by
      ext w
      rw [Metric.mem_eball, edist_comm]
      change riemannianEDistOf g z w < ENNReal.ofReal r ↔
        riemannianEDistOf g z w < ENNReal.ofReal r
      rfl
    rw [hset]
    exact hball z

end

end DifferentialGeometry.Geometry
