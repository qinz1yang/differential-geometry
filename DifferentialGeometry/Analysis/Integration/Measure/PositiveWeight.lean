module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

namespace DifferentialGeometry.Analysis.Integration.Measure

open MeasureTheory
open scoped Topology

theorem eq_zero_of_integral_mul_pos_weight_eq_zero {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]
    {ρ Sq : X → ℝ} (hρc : Continuous ρ) (hρpos : ∀ x, 0 < ρ x)
    (hSqc : Continuous Sq) (hSq0 : ∀ x, 0 ≤ Sq x)
    (hint : Integrable (fun x => ρ x * Sq x) μ)
    (hzero : ∫ x, ρ x * Sq x ∂μ = 0) : ∀ x, Sq x = 0 := by
  have hprod : Continuous (fun x => ρ x * Sq x) := hρc.mul hSqc
  have hae : (fun x => ρ x * Sq x) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun x => mul_nonneg (hρpos x).le (hSq0 x)) hint).mp hzero
  have heq : (fun x => ρ x * Sq x) = 0 :=
    (Continuous.ae_eq_iff_eq μ hprod continuous_const).mp hae
  intro x
  have hall : ρ x * Sq x = 0 := congrFun heq x
  rcases mul_eq_zero.mp hall with h | h
  · exact absurd h (hρpos x).ne'
  · exact h

end DifferentialGeometry.Analysis.Integration.Measure
