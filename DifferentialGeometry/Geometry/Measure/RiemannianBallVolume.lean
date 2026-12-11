module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
public import DifferentialGeometry.Geometry.Metric.Distance.Ball

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Measure

open DifferentialGeometry (SmoothRiemannianMetric)

universe u

noncomputable def riemannianBallVolume {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) M) (p : M) (r : ℝ) : ℝ :=
  ((DifferentialGeometry.Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure (I := (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) (M := M) g)
    (DifferentialGeometry.riemannianBallOf (I := (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) g p r)).toReal

end DifferentialGeometry.Geometry.Measure

namespace DifferentialGeometry.Geometry.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

def ballVolume (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) : ℝ≥0∞ :=
  (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M g) (riemannianBallOf g p r)

end DifferentialGeometry.Geometry.Measure
