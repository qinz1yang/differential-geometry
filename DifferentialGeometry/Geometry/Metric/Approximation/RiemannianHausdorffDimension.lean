module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import DifferentialGeometry.Geometry.Metric.Approximation.RiemannianHausdorffVolume
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem dimH_univ_le_finrank_inducedMetricSpace {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T3Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    [CompactSpace M] (g : SmoothRiemannianMetric I M) :
    letI := inducedMetricSpace g
    dimH (univ : Set M) ≤ Module.finrank ℝ E := by
  let _ := inducedMetricSpace g
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hRM, hEnorm, hcont⟩ := inducedMetricSpace_riemannian g
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have h := normalizedHausdorffMeasure_eq_riemannianVolumeMeasure g hEnorm
  have _ := DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I := I) g
  have hne : (normalizedHausdorffMeasure (Module.finrank ℝ E) : Measure M) univ ≠ ⊤ := by
    rw [h]
    exact measure_ne_top _ _
  have hμ : μH[(Module.finrank ℝ E : ℝ)] (univ : Set M) ≠ ⊤ := by
    intro htop
    apply hne
    simp only [normalizedHausdorffMeasure, Measure.smul_apply]
    rw [htop]
    exact ENNReal.mul_top (by exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure (volume : Measure (EuclideanSpace ℝ (Fin _))) _).ne')
  have hd := dimH_le_of_hausdorffMeasure_ne_top (d := (Module.finrank ℝ E : NNReal))
    (s := (univ : Set M)) (by simpa only [NNReal.coe_natCast] using hμ)
  simpa only [ENNReal.coe_natCast] using hd

end DifferentialGeometry.Geometry.Metric
