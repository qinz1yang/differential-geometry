module

public import DifferentialGeometry.Analysis.Parabolic.Energy.Caccioppoli

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Analysis.Parabolic.Moser

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Parabolic.Energy
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

def cutoffMass {g : SmoothRiemannianMetric I M} (cutoff : SmoothScalar g) : ℝ :=
  ∫ x, cutoff.toFun x ^ 2 ∂(riemannianVolumeMeasure (I := I) (M := M) g)

def localizedAverage {g : SmoothRiemannianMetric I M}
    (cutoff u : SmoothScalar g) : ℝ :=
  localizedIntegral (I := I) (M := M) cutoff u /
    cutoffMass (I := I) (M := M) cutoff

def localizedL2Deviation {g : SmoothRiemannianMetric I M}
    (cutoff u : SmoothScalar g) (center : ℝ) : ℝ :=
  ∫ x, cutoff.toFun x ^ 2 * (u.toFun x - center) ^ 2
    ∂(riemannianVolumeMeasure (I := I) (M := M) g)

def localizedL2Oscillation {g : SmoothRiemannianMetric I M}
    (cutoff u : SmoothScalar g) : ℝ :=
  localizedL2Deviation (I := I) (M := M) cutoff u
    (localizedAverage (I := I) (M := M) cutoff u)

def HasLocalizedPoincare (g : SmoothRiemannianMetric I M)
    (averagingCutoff energyCutoff : SmoothScalar g) (C : ℝ) : Prop :=
  ∀ u : SmoothScalar g,
    localizedL2Oscillation (I := I) (M := M) averagingCutoff u ≤
      C * localizedDirichletEnergy (I := I) (M := M) energyCutoff u

def HasLocalizedPoincareAtAverage (g : SmoothRiemannianMetric I M)
    (deviationCutoff averagingCutoff : SmoothScalar g) (C : ℝ) : Prop :=
  ∀ u : SmoothScalar g,
    localizedL2Deviation (I := I) (M := M) deviationCutoff u
        (localizedAverage (I := I) (M := M) averagingCutoff u) ≤
      C * localizedDirichletEnergy (I := I) (M := M) averagingCutoff u

end DifferentialGeometry.Analysis.Parabolic.Moser

end
