module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.EMetricSpace.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MeasureTheory

theorem exists_radius_bound_of_volume_lower {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {w : ℝ} (hw : 0 < w) :
    ∃ R : ℝ, 0 < R ∧ ∀ (p : X) (r : ℝ), 0 < r →
      ENNReal.ofReal (w * r ^ 3) ≤ μ (Metric.eball p (ENNReal.ofReal r)) → r ≤ R := by
  let V : ℝ := (μ Set.univ).toReal
  refine ⟨max 1 (V / w), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro p r hr hvol
  have htotal : ENNReal.ofReal (w * r ^ 3) ≤ μ Set.univ :=
    hvol.trans (measure_mono (Set.subset_univ _))
  have hreal := ENNReal.toReal_mono (measure_lt_top μ Set.univ).ne htotal
  rw [ENNReal.toReal_ofReal (mul_nonneg hw.le (pow_nonneg hr.le 3))] at hreal
  have hcube : r ^ 3 ≤ V / w := (le_div_iff₀ hw).mpr (by simpa [mul_comm, V] using hreal)
  by_cases hsmall : r ≤ 1
  · exact hsmall.trans (le_max_left _ _)
  · have hrone : 1 ≤ r := le_of_not_ge hsmall
    have hpow : r ≤ r ^ 3 := by nlinarith [sq_nonneg (r - 1)]
    exact hpow.trans (hcube.trans (le_max_right _ _))

end MeasureTheory
