module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import DifferentialGeometry.Analysis.Integration.Measure.HalfSpaceBall

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace DifferentialGeometry.Geometry.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measure_ball_inter_positive_halfspace (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (ell : E →L[ℝ] ℝ) (hell : ell ≠ 0) (r : ℝ) :
    μ (ball (0 : E) r ∩ {x | 0 < ell x}) = μ (ball (0 : E) r) / 2 := by
  simpa only [sub_zero] using
    MeasureTheory.Measure.measure_ball_inter_halfspace μ ell hell 0 r

theorem measure_ball_inter_nonnegative_halfspace (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (ell : E →L[ℝ] ℝ) (hell : ell ≠ 0) (r : ℝ) :
    μ (ball (0 : E) r ∩ {x | 0 ≤ ell x}) = μ (ball (0 : E) r) / 2 := by
  have hker : μ {x | ell x = 0} = 0 := by
    apply Measure.addHaar_submodule μ (LinearMap.ker ell.toLinearMap)
    intro ht
    apply hell
    ext x
    have hx : x ∈ LinearMap.ker ell.toLinearMap := ht.symm ▸ Submodule.mem_top
    exact hx
  have hd : (ball (0 : E) r ∩ {x | 0 ≤ ell x}) \ {x | ell x = 0} =
      ball (0 : E) r ∩ {x | 0 < ell x} := by
    ext x
    simp only [mem_sdiff, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx, hh⟩, hn⟩
      exact ⟨hx, lt_of_le_of_ne hh (Ne.symm hn)⟩
    · rintro ⟨hx, hh⟩
      exact ⟨⟨hx, hh.le⟩, hh.ne'⟩
  rw [← measure_sdiff_null (s := ball (0 : E) r ∩ {x | 0 ≤ ell x}) hker,
    hd]
  simpa only [sub_zero] using
    MeasureTheory.Measure.measure_ball_inter_halfspace μ ell hell 0 r

end DifferentialGeometry.Geometry.Measure
