module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace DifferentialGeometry
namespace Analysis

theorem norm_l2_le_of_pointwise_convolution_bound {α V : Type*} [MeasurableSpace α]
    [NormedAddCommGroup V] (μ : Measure α) [IsFiniteMeasure μ]
    (Z : α → V) (C D : ℕ → α → V) (j : ℕ) (G R Λ : ℝ) (cC cCS cD cDS : ℕ → ℝ)
    (hG : 0 ≤ G) (_hR : 0 ≤ R) (hΛ : 0 ≤ Λ)
    (_hC_nn : ∀ i, 0 ≤ cC i) (_hCS_nn : ∀ i, 0 ≤ cCS i)
    (_hD_nn : ∀ l, 0 ≤ cD l) (_hDS_nn : ∀ l, 0 ≤ cDS l)
    (hZint : Integrable (fun x => ‖Z x‖ ^ 2) μ)
    (_hCint : ∀ i, Integrable (fun x => ‖C i x‖ ^ 2) μ)
    (hDint : ∀ l, Integrable (fun x => ‖D l x‖ ^ 2) μ)
    (hpt : ∀ᵐ x ∂μ, ‖Z x‖ ^ 2 ≤ G * ∑ i ∈ Finset.range (j + 1),
      ‖C i x‖ ^ 2 * ∑ l ∈ Finset.range (j + 1 - i), ‖D l x‖ ^ 2)
    (_hCL2 : ∀ i, (∫ x, ‖C i x‖ ^ 2 ∂μ) ≤ (cC i * (1 + R)) ^ 2)
    (hCsup : ∀ i x, ‖C i x‖ ≤ cCS i * (1 + R))
    (hDL2 : ∀ l, (∫ x, ‖D l x‖ ^ 2 ∂μ) ≤ (cD l * Λ) ^ 2)
    (_hDsup : ∀ l x, ‖D l x‖ ≤ cDS l * Λ) :
    Real.sqrt (∫ x, ‖Z x‖ ^ 2 ∂μ) ≤
      Real.sqrt (G * ((∑ i ∈ Finset.range (j + 1), (cCS i * (1 + R)) ^ 2) *
          (∑ l ∈ Finset.range (j + 1), (cD l) ^ 2) +
        (∑ i ∈ Finset.range (j + 1), (cC i) ^ 2) *
          ((∑ l ∈ Finset.range (j + 1), (cDS l) ^ 2) * (1 + R) ^ 2))) * Λ := by
  classical
  set A : ℝ := ∑ i ∈ Finset.range (j + 1), (cCS i * (1 + R)) ^ 2 with hA_def
  set B : ℝ := ∑ l ∈ Finset.range (j + 1), (cD l) ^ 2 with hB_def
  set Cc : ℝ := ∑ i ∈ Finset.range (j + 1), (cC i) ^ 2 with hCc_def
  set Dd : ℝ := ∑ l ∈ Finset.range (j + 1), (cDS l) ^ 2 with hDd_def
  have hA_nn : 0 ≤ A := by
    rw [hA_def]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hB_nn : 0 ≤ B := by
    rw [hB_def]; exact Finset.sum_nonneg (fun l _ => sq_nonneg _)
  have hCc_nn : 0 ≤ Cc := by
    rw [hCc_def]; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hDd_nn : 0 ≤ Dd := by
    rw [hDd_def]; exact Finset.sum_nonneg (fun l _ => sq_nonneg _)
  have hDsum_int : Integrable (fun x => ∑ l ∈ Finset.range (j + 1), ‖D l x‖ ^ 2) μ :=
    MeasureTheory.integrable_finsetSum (Finset.range (j + 1)) (fun l _ => hDint l)
  have hRHSint : Integrable (fun x => G * A *
      ∑ l ∈ Finset.range (j + 1), ‖D l x‖ ^ 2) μ :=
    hDsum_int.const_mul (G * A)
  have hpt' : ∀ᵐ x ∂μ, ‖Z x‖ ^ 2 ≤ G * A *
      ∑ l ∈ Finset.range (j + 1), ‖D l x‖ ^ 2 := by
    filter_upwards [hpt] with x hx
    have hStot_nn : 0 ≤ ∑ l ∈ Finset.range (j + 1), ‖D l x‖ ^ 2 :=
      Finset.sum_nonneg (fun l _ => sq_nonneg _)
    have hSle : ∀ i ∈ Finset.range (j + 1),
        (∑ l ∈ Finset.range (j + 1 - i), ‖D l x‖ ^ 2) ≤
          ∑ l ∈ Finset.range (j + 1), ‖D l x‖ ^ 2 := by
      intro i hi
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro l hl
        rw [Finset.mem_range] at hl ⊢
        have hi' := Finset.mem_range.mp hi
        omega
      · intro l _ _
        exact sq_nonneg _
    have hCsum_le : (∑ i ∈ Finset.range (j + 1), ‖C i x‖ ^ 2) ≤ A := by
      rw [hA_def]
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (norm_nonneg _) (hCsup i x) 2
    have hinner : (∑ i ∈ Finset.range (j + 1),
          ‖C i x‖ ^ 2 * ∑ l ∈ Finset.range (j + 1 - i), ‖D l x‖ ^ 2) ≤
        A * ∑ l ∈ Finset.range (j + 1), ‖D l x‖ ^ 2 := by
      calc (∑ i ∈ Finset.range (j + 1),
            ‖C i x‖ ^ 2 * ∑ l ∈ Finset.range (j + 1 - i), ‖D l x‖ ^ 2)
          ≤ ∑ i ∈ Finset.range (j + 1),
              (cCS i * (1 + R)) ^ 2 *
                (∑ l ∈ Finset.range (j + 1 - i), ‖D l x‖ ^ 2) := by
            apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hCsup i x) 2)
              (Finset.sum_nonneg (fun l _ => sq_nonneg _))
        _ ≤ ∑ i ∈ Finset.range (j + 1),
              (cCS i * (1 + R)) ^ 2 * (∑ l ∈ Finset.range (j + 1), ‖D l x‖ ^ 2) := by
            apply Finset.sum_le_sum
            intro i hi
            exact mul_le_mul_of_nonneg_left (hSle i hi) (sq_nonneg _)
        _ = A * ∑ l ∈ Finset.range (j + 1), ‖D l x‖ ^ 2 := by
            rw [hA_def, Finset.sum_mul]
    rw [mul_assoc]
    exact le_trans hx (mul_le_mul_of_nonneg_left hinner hG)
  have hInt_le : (∫ x, ‖Z x‖ ^ 2 ∂μ) ≤
      ∫ x, G * A * ∑ l ∈ Finset.range (j + 1), ‖D l x‖ ^ 2 ∂μ :=
    integral_mono_ae hZint hRHSint hpt'
  have hInt_eval : (∫ x, G * A * ∑ l ∈ Finset.range (j + 1), ‖D l x‖ ^ 2 ∂μ) =
      G * A * ∑ l ∈ Finset.range (j + 1), ∫ x, ‖D l x‖ ^ 2 ∂μ := by
    rw [MeasureTheory.integral_const_mul]
    congr 1
    rw [MeasureTheory.integral_finsetSum (Finset.range (j + 1)) (fun l _ => hDint l)]
  have hDsum_le : (∑ l ∈ Finset.range (j + 1), ∫ x, ‖D l x‖ ^ 2 ∂μ) ≤
      ∑ l ∈ Finset.range (j + 1), (cD l * Λ) ^ 2 :=
    Finset.sum_le_sum (fun l _ => hDL2 l)
  have hDsum_eq : (∑ l ∈ Finset.range (j + 1), (cD l * Λ) ^ 2) = B * Λ ^ 2 := by
    rw [hB_def, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hmain : (∫ x, ‖Z x‖ ^ 2 ∂μ) ≤
      G * A * B * Λ ^ 2 := by
    calc (∫ x, ‖Z x‖ ^ 2 ∂μ)
        ≤ ∫ x, G * A * ∑ l ∈ Finset.range (j + 1), ‖D l x‖ ^ 2 ∂μ := hInt_le
      _ = G * A * ∑ l ∈ Finset.range (j + 1), ∫ x, ‖D l x‖ ^ 2 ∂μ := hInt_eval
      _ ≤ G * A * (∑ l ∈ Finset.range (j + 1), (cD l * Λ) ^ 2) := by
          exact mul_le_mul_of_nonneg_left hDsum_le (mul_nonneg hG hA_nn)
      _ = G * A * B * Λ ^ 2 := by rw [hDsum_eq]; ring
  have hExtra_nn : 0 ≤ Cc * (Dd * (1 + R) ^ 2) :=
    mul_nonneg hCc_nn (mul_nonneg hDd_nn (sq_nonneg _))
  have hAB_le : G * A * B * Λ ^ 2 ≤
      G * (A * B + Cc * (Dd * (1 + R) ^ 2)) * Λ ^ 2 := by
    have hAB : A * B ≤ A * B + Cc * (Dd * (1 + R) ^ 2) := le_add_of_nonneg_right hExtra_nn
    calc G * A * B * Λ ^ 2 = G * (A * B) * Λ ^ 2 := by ring
      _ ≤ G * (A * B + Cc * (Dd * (1 + R) ^ 2)) * Λ ^ 2 := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB hG) (sq_nonneg _)
  have hsq : (∫ x, ‖Z x‖ ^ 2 ∂μ) ≤
      G * (A * B + Cc * (Dd * (1 + R) ^ 2)) * Λ ^ 2 := le_trans hmain hAB_le
  have hbase_nn : 0 ≤ G * (A * B + Cc * (Dd * (1 + R) ^ 2)) :=
    mul_nonneg hG (add_nonneg (mul_nonneg hA_nn hB_nn) hExtra_nn)
  calc Real.sqrt (∫ x, ‖Z x‖ ^ 2 ∂μ)
      ≤ Real.sqrt (G * (A * B + Cc * (Dd * (1 + R) ^ 2)) * Λ ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (G * (A * B + Cc * (Dd * (1 + R) ^ 2))) * Λ := by
        rw [Real.sqrt_mul hbase_nn, Real.sqrt_sq hΛ]
    _ = Real.sqrt (G * ((∑ i ∈ Finset.range (j + 1), (cCS i * (1 + R)) ^ 2) *
          (∑ l ∈ Finset.range (j + 1), (cD l) ^ 2) +
        (∑ i ∈ Finset.range (j + 1), (cC i) ^ 2) *
          ((∑ l ∈ Finset.range (j + 1), (cDS l) ^ 2) * (1 + R) ^ 2))) * Λ := by
        rw [hA_def, hB_def, hCc_def, hDd_def]

end Analysis
end DifferentialGeometry
