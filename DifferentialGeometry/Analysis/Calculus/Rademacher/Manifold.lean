module

public import DifferentialGeometry.Analysis.Integration.Measure.Differentiation.Rademacher
public import DifferentialGeometry.Analysis.Integration.Measure.Chart.ChartNull

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem ae_mdifferentiableAt_of_locallyLipschitzOn_charts
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) {U : Set M} (hU : IsOpen U)
    (hf : ∀ α : M, LocallyLipschitzOn
      ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' U)
      (f ∘ (extChartAt I α).symm)) :
    ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) g,
      x ∈ U → MDifferentiableAt I 𝓘(ℝ, ℝ) f x := by
  rw [riemannianVolumeMeasure_def]
  rw [ae_iff]
  have hset : {x : M | ¬ (x ∈ U → MDifferentiableAt I 𝓘(ℝ, ℝ) f x)} =
      {x : M | x ∈ U ∧ ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x} := by
    ext x
    simp only [not_imp]
  rw [hset]
  change riemannianMeasure (I := I) g (chartAtlasPOU I M)
    {x : M | x ∈ U ∧ ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x} = 0
  apply DifferentialGeometry.Analysis.Integration.Measure.Chart.riemannianMeasure_null_of_chartLocalMeasure
  intro α
  apply DifferentialGeometry.Analysis.Integration.Measure.Chart.chartLocalMeasure_null_of_chart_image_null
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [LocallyLipschitzOn.ae_differentiableWithinAt_of_mem (hf α)] with y hy
  rintro ⟨x, ⟨⟨hxU, hx⟩, hxs⟩, rfl⟩
  have hxt : extChartAt I α x ∈ (extChartAt I α).target :=
    (extChartAt I α).map_source (by simpa only [extChartAt_source] using hxs)
  have hxext : x ∈ (extChartAt I α).source := by simpa only [extChartAt_source] using hxs
  have hpre : extChartAt I α x ∈ (extChartAt I α).symm ⁻¹' U := by
    change (extChartAt I α).symm (extChartAt I α x) ∈ U
    rwa [(extChartAt I α).left_inv hxext]
  have hn : (extChartAt I α).symm ⁻¹' U ∈ 𝓝[(extChartAt I α).target] (extChartAt I α x) :=
    (continuousOn_extChartAt_symm (I := I) α (extChartAt I α x) hxt).preimage_mem_nhdsWithin
      (hU.mem_nhds hpre)
  have hdiff := (hy ⟨hxt, hpre⟩).congr_nhds (nhdsWithin_inter_of_mem' hn)
  have hdiff' := hdiff.congr_nhds (nhdsWithin_extChartAt_target_eq_of_mem hxt)
  apply hx
  rw [mdifferentiableAt_iff_source_of_mem_source hxs,
    mdifferentiableWithinAt_iff_differentiableWithinAt]
  exact hdiff'

end Analysis
end DifferentialGeometry

end
