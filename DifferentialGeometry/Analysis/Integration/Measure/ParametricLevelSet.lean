module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Measure

theorem intervalIntegrable_measure_superlevel {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {F : ℝ → X → ℝ} (hF : Continuous (fun p : ℝ × X => F p.1 p.2))
    {level : ℝ → ℝ} (hlevel : Continuous level) (a b : ℝ) :
    IntervalIntegrable (fun t => μ.real {x | level t < F t x}) volume a b := by
  let S : Set (ℝ × X) := {p | level p.1 < F p.1 p.2}
  let G : ℝ × X → ℝ := S.indicator (fun _ => 1)
  let inner : ℝ → ℝ := fun t => ∫ x, G (t, x) ∂μ
  have hS : MeasurableSet S :=
    (isOpen_lt (hlevel.comp continuous_fst) hF).measurableSet
  have hG : StronglyMeasurable G :=
    (stronglyMeasurable_const : StronglyMeasurable (fun _ : ℝ × X => (1 : ℝ))).indicator hS
  have hinner_meas : StronglyMeasurable inner := hG.integral_prod_right'
  have hinner_eq : ∀ t, inner t = μ.real {x | level t < F t x} := by
    intro t
    let St : Set X := {x | level t < F t x}
    have hSt : MeasurableSet St :=
      (isOpen_lt continuous_const
        (hF.comp (continuous_const.prodMk continuous_id))).measurableSet
    change (∫ x, G (t, x) ∂μ) = μ.real St
    rw [← integral_indicator_one hSt]
    apply integral_congr_ae
    filter_upwards with x
    rfl
  have hinner_nonneg : ∀ t, 0 ≤ inner t := by
    intro t
    rw [hinner_eq]
    exact measureReal_nonneg
  have hinner_le : ∀ t, inner t ≤ μ.real univ := by
    intro t
    rw [hinner_eq]
    exact measureReal_mono (subset_univ _)
  have hinner_int : IntegrableOn inner (uIcc a b) volume := by
    apply Measure.integrableOn_of_bounded isCompact_uIcc.measure_lt_top.ne
      hinner_meas.aestronglyMeasurable
    exact ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hinner_nonneg t)]
      exact hinner_le t
  have hmass_int : IntegrableOn
      (fun t => μ.real {x | level t < F t x}) (uIcc a b) volume := by
    exact hinner_int.congr_fun (fun t ht => hinner_eq t) measurableSet_uIcc
  exact hmass_int.intervalIntegrable

end Measure
end Analysis
end DifferentialGeometry

end
