module

public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
public import DifferentialGeometry.Geometry.Comparison.Volume.VolumeNaturality
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Integration.Measure.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M]
  [CompactSpace M] [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem volReal_cross_le (gBase g₀ : SmoothRiemannianMetric I M) {Λ : ℝ}
    (hEq : MetricUniformEquivalentOn (I := I) Set.univ gBase g₀ Λ) :
    (riemannianVolumeMeasure (I := I) (M := M) g₀).real Set.univ ≤
      Real.sqrt (Λ ^ Module.finrank ℝ E) *
        (riemannianVolumeMeasure (I := I) (M := M) gBase).real Set.univ := by
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) gBase) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) gBase
  have hmeas :=
    DifferentialGeometry.Geometry.Comparison.Volume.riemannianVolumeMeasure_apply_le_of_inner_le_on
      (I := I) (M := M) gBase g₀ (A := Set.univ) MeasurableSet.univ
      (Q := Λ) (zero_lt_one.trans_le hEq.1) (fun x _ v => (hEq.2 x (Set.mem_univ x) v).2)
  have hne : ENNReal.ofReal (Real.sqrt (Λ ^ Module.finrank ℝ E)) *
      (riemannianVolumeMeasure (I := I) (M := M) gBase) Set.univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have htoReal := ENNReal.toReal_mono hne hmeas
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at htoReal
  exact htoReal

end DifferentialGeometry.Analysis.Integration.Measure.Riemannian

end
