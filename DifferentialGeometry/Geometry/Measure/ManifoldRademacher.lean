import DifferentialGeometry.Analysis.Integration.Measure.Differentiation.Rademacher
import DifferentialGeometry.Geometry.Measure.ChartNull
import DifferentialGeometry.Analysis.Calculus.Rademacher.Manifold

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem riemannianVolumeMeasure_nondiff_null_on
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) {U : Set M} (hU : IsOpen U)
    (hf : ∀ α : M, LocallyLipschitzOn
      ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' U)
      (f ∘ (extChartAt I α).symm)) :
    riemannianVolumeMeasure (I := I) (M := M) g
      {x : M | x ∈ U ∧ ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [DifferentialGeometry.Analysis.ae_mdifferentiableAt_of_locallyLipschitzOn_charts
    (I := I) g f hU hf] with x hx
  intro h
  exact h.2 (hx h.1)

theorem riemannianVolumeMeasure_nondiff_null
    (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (f ∘ (extChartAt I α).symm)) :
    riemannianVolumeMeasure (I := I) (M := M) g
      {x : M | ¬ MDifferentiableAt I 𝓘(ℝ, ℝ) f x} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  have h := DifferentialGeometry.Analysis.ae_mdifferentiableAt_of_locallyLipschitzOn_charts
    (I := I) g f (U := Set.univ) isOpen_univ ?_
  · filter_upwards [h] with x hx
    intro hnd
    exact hnd (hx (Set.mem_univ x))
  · simpa only [preimage_univ, inter_univ] using hf

end DifferentialGeometry.Geometry.Measure

end
