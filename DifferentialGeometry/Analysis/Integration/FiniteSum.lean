module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace DifferentialGeometry.Analysis.Integration

theorem abs_sum_integral_le_of_pointwise_bound {iota alpha : Type*} [Fintype iota]
    [MeasurableSpace alpha] (mu : Measure alpha) (F : iota → iota → alpha → ℝ)
    (P Q : iota → alpha → ℝ) {a b : ℝ}
    (hF : ∀ i j, Integrable (F i j) mu) (hP : ∀ j, Integrable (P j) mu)
    (hQ : ∀ i, Integrable (Q i) mu)
    (h : ∀ i j x, |F i j x| ≤ a * P j x + b * Q i x) :
    |∑ i, ∑ j, ∫ x, F i j x ∂mu| ≤
      (Fintype.card iota : ℝ) * (a * ∫ x, ∑ j, P j x ∂mu) +
      (Fintype.card iota : ℝ) * (b * ∫ x, ∑ i, Q i x ∂mu) := by
  classical
  let C : ℝ := (Fintype.card iota : ℝ)
  have hP_int (j : iota) : Integrable (fun x => a * P j x) mu :=
    (hP j).const_mul a
  have hQ_int (i : iota) : Integrable (fun x => b * Q i x) mu :=
    (hQ i).const_mul b
  have hPsum_int : Integrable (fun x => ∑ j, P j x) mu :=
    integrable_finsetSum Finset.univ (fun j _ => hP j)
  have hQsum_int : Integrable (fun x => ∑ i, Q i x) mu :=
    integrable_finsetSum Finset.univ (fun i _ => hQ i)
  have hPsum_eq : (∫ x, ∑ j, P j x ∂mu) = ∑ j, ∫ x, P j x ∂mu :=
    integral_finsetSum Finset.univ (fun j _ => hP j)
  have hQsum_eq : (∫ x, ∑ i, Q i x ∂mu) = ∑ i, ∫ x, Q i x ∂mu :=
    integral_finsetSum Finset.univ (fun i _ => hQ i)
  have hpair (i j : iota) :
      |∫ x, F i j x ∂mu| ≤ a * ∫ x, P j x ∂mu + b * ∫ x, Q i x ∂mu := by
    calc
      |∫ x, F i j x ∂mu| ≤ ∫ x, |F i j x| ∂mu := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := mu) (f := F i j)
      _ ≤ ∫ x, (a * P j x + b * Q i x) ∂mu := by
        refine integral_mono_ae ?_ ((hP_int j).add (hQ_int i)) ?_
        · simpa only [Real.norm_eq_abs] using (hF i j).abs
        · exact Filter.Eventually.of_forall (fun x => h i j x)
      _ = a * ∫ x, P j x ∂mu + b * ∫ x, Q i x ∂mu := by
        rw [integral_add (hP_int j) (hQ_int i), integral_const_mul, integral_const_mul]
  have hinner (i : iota) :
      |∑ j, ∫ x, F i j x ∂mu| ≤
        a * ∑ j, ∫ x, P j x ∂mu + C * (b * ∫ x, Q i x ∂mu) := by
    calc
      |∑ j, ∫ x, F i j x ∂mu| ≤ ∑ j, |∫ x, F i j x ∂mu| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (a * ∫ x, P j x ∂mu + b * ∫ x, Q i x ∂mu) :=
        Finset.sum_le_sum (fun j _ => hpair i j)
      _ = a * ∑ j, ∫ x, P j x ∂mu + C * (b * ∫ x, Q i x ∂mu) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const]
        simp only [C, Finset.card_univ, nsmul_eq_mul]
  calc
    |∑ i, ∑ j, ∫ x, F i j x ∂mu| ≤ ∑ i, |∑ j, ∫ x, F i j x ∂mu| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (a * ∑ j, ∫ x, P j x ∂mu + C * (b * ∫ x, Q i x ∂mu)) :=
      Finset.sum_le_sum (fun i _ => hinner i)
    _ = C * (a * ∫ x, ∑ j, P j x ∂mu) + C * (b * ∫ x, ∑ i, Q i x ∂mu) := by
      have hsumQ : (∑ i : iota, b * ∫ x, Q i x ∂mu) =
          b * ∑ i : iota, ∫ x, Q i x ∂mu := by
        rw [← Finset.mul_sum]
      rw [hPsum_eq, hQsum_eq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [show (Finset.univ.card : ℝ) = C by simp [C]]
      rw [← Finset.mul_sum Finset.univ (fun i => b * ∫ x, Q i x ∂mu) C]
      rw [hsumQ]

end DifferentialGeometry.Analysis.Integration
