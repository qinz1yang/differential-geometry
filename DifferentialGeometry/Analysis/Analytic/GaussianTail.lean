module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import DifferentialGeometry.Analysis.Analytic.GaussianMollifier

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.Analytic

section Tail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

def gaussTail (ρ : ℝ) : ℝ := ∫ w : E, {w : E | ρ < ‖w‖}.indicator gaussProfile w

theorem gaussTail_eq_integral (ρ : ℝ) :
    (∫ w : E, {w : E | ρ < ‖w‖}.indicator gaussProfile w) = gaussTail (E := E) ρ := rfl

theorem gaussTail_nonneg (ρ : ℝ) : 0 ≤ gaussTail (E := E) ρ :=
  integral_nonneg fun w => Set.indicator_nonneg (fun w _ => gaussProfile_nonneg w) w

theorem tendsto_gaussTail : Tendsto (gaussTail (E := E)) atTop (𝓝 0) := by
  have hmeas : ∀ ρ : ℝ, MeasurableSet {w : E | ρ < ‖w‖} := fun ρ =>
    measurableSet_lt measurable_const measurable_norm
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := atTop)
    (F := fun (ρ : ℝ) (w : E) => {w : E | ρ < ‖w‖}.indicator gaussProfile w)
    (f := fun _ => (0 : ℝ)) gaussProfile
    (Eventually.of_forall fun ρ =>
      (continuous_gaussProfile.aestronglyMeasurable).indicator (hmeas ρ))
    (Eventually.of_forall fun ρ => Eventually.of_forall fun w => by
      refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [Real.norm_of_nonneg (gaussProfile_nonneg w)])
    integrable_gaussProfile
    (Eventually.of_forall fun w => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖w‖] with ρ hρ
      exact (Set.indicator_of_notMem (by simpa using hρ) _).symm)
  have h0 : (∫ w : E, (0 : ℝ)) = 0 := by simp
  rw [h0] at h
  exact h

end Tail

end DifferentialGeometry.Analysis.Analytic
