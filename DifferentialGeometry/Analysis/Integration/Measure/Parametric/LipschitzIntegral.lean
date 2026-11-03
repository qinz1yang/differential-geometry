module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace DifferentialGeometry.Integral.Measure

theorem lipschitzOn_integral_of_forall_lipschitzOn
    {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {F : V → X → W} {s : Set V} {L : ℝ≥0}
    (hF : ∀ x, LipschitzOnWith L (fun v ↦ F v x) s)
    (hint : ∀ v ∈ s, Integrable (F v) μ) :
    LipschitzOnWith (L * ⟨μ.real Set.univ, measureReal_nonneg⟩)
      (fun v ↦ ∫ x, F v x ∂μ) s := by
  let vol : ℝ≥0 := ⟨μ.real Set.univ, measureReal_nonneg⟩
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro u hu v hv
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(∫ x, F u x ∂μ) - ∫ x, F v x ∂μ‖ ≤
    ((L * vol : ℝ≥0) : ℝ) * ‖u - v‖
  rw [← integral_sub (hint u hu) (hint v hv)]
  have hbound : ∀ᵐ x ∂μ, ‖F u x - F v x‖ ≤ (L : ℝ) * ‖u - v‖ := by
    filter_upwards with x
    simpa only [dist_eq_norm] using (hF x).dist_le_mul u hu v hv
  calc
    ‖∫ x, (F u x - F v x) ∂μ‖ ≤ ((L : ℝ) * ‖u - v‖) * μ.real Set.univ :=
      norm_integral_le_of_norm_le_const hbound
    _ = ((L * vol : ℝ≥0) : ℝ) * ‖u - v‖ := by
      rw [NNReal.coe_mul]
      rw [show (vol : ℝ) = μ.real Set.univ by rfl]
      ring

end DifferentialGeometry.Integral.Measure
