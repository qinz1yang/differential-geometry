module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace DifferentialGeometry.Analysis

theorem grid_l2_jet_sum_le {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] (μ : Measure α) (f : ℕ → α → V)
    (g : ℕ → α → ℝ) (C K : ℕ → ℝ) (N : ℕ) (n : ℕ → ℕ)
    (hfi : ∀ i, Integrable (fun x => ‖f i x‖ ^ 2) μ)
    (hg : ∀ k, Integrable (g k) μ)
    (hK : ∀ k, ∫ x, g k x ∂μ ≤ K k)
    (hC : ∀ i, 0 ≤ C i)
    (h : ∀ i < N, ∀ x, ‖f i x‖ ^ 2 ≤ C i * ∑ k ∈ Finset.range (n i), g k x) :
    (∑ i ∈ Finset.range N, ∫ x, ‖f i x‖ ^ 2 ∂μ) ≤
      ∑ i ∈ Finset.range N, C i * ∑ k ∈ Finset.range (n i), K k := by
  classical
  apply Finset.sum_le_sum
  intro i hi
  have hiN : i < N := Finset.mem_range.mp hi
  have hsumInt : Integrable
      (fun x => ∑ k ∈ Finset.range (n i), g k x) μ :=
    MeasureTheory.integrable_finsetSum (Finset.range (n i)) (fun k _ => hg k)
  have hscaled : Integrable
      (fun x => C i * ∑ k ∈ Finset.range (n i), g k x) μ :=
    hsumInt.const_mul (C i)
  calc
    ∫ x, ‖f i x‖ ^ 2 ∂μ ≤
        ∫ x, C i * ∑ k ∈ Finset.range (n i), g k x ∂μ :=
      MeasureTheory.integral_mono (hfi i) hscaled (fun x => h i hiN x)
    _ = C i * ∫ x, ∑ k ∈ Finset.range (n i), g k x ∂μ := by
      rw [MeasureTheory.integral_const_mul]
    _ = C i * ∑ k ∈ Finset.range (n i), ∫ x, g k x ∂μ := by
      rw [MeasureTheory.integral_finsetSum _ (fun k _ => hg k)]
    _ ≤ C i * ∑ k ∈ Finset.range (n i), K k :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => hK k) (hC i)

end DifferentialGeometry.Analysis
