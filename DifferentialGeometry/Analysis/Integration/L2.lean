module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Integration

theorem abs_integral_mul_le_of_memLp_two {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {F v : α → ℝ} (hF : MemLp F 2 μ)
    (hv : MemLp v 2 μ) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    |∫ x, F x * v x ∂μ| ≤
      (epsilon / 2) * ∫ x, (v x) ^ 2 ∂μ + (1 / (2 * epsilon)) * ∫ x, (F x) ^ 2 ∂μ := by
  have hHolder : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := by
    constructor
    rw [show (1 : ℝ≥0∞)⁻¹ = 1 from inv_one]
    rw [ENNReal.inv_two_add_inv_two]
  have hFv : Integrable (fun x => F x * v x) μ := by
    have := hHolder
    exact MemLp.integrable_mul hF hv
  have hFsq : Integrable (fun x => (F x) ^ 2) μ := hF.integrable_sq
  have hvsq : Integrable (fun x => (v x) ^ 2) μ := hv.integrable_sq
  have hRHS : Integrable
      (fun x => (epsilon / 2) * (v x) ^ 2 + (1 / (2 * epsilon)) * (F x) ^ 2) μ :=
    (hvsq.const_mul (epsilon / 2)).add (hFsq.const_mul (1 / (2 * epsilon)))
  have hpt : ∀ x : α,
      |F x * v x| ≤ (epsilon / 2) * (v x) ^ 2 + (1 / (2 * epsilon)) * (F x) ^ 2 := by
    intro x
    have h := two_mul_le_add_mul_sq (a := |v x|) (b := |F x|) hepsilon
    rw [sq_abs, sq_abs] at h
    have h2 : |F x * v x| = |v x| * |F x| := by rw [abs_mul, mul_comm]
    rw [h2]
    have h1 : (1 : ℝ) / (2 * epsilon) = epsilon⁻¹ / 2 := by
      field_simp
    rw [h1]
    nlinarith [h]
  calc |∫ x, F x * v x ∂μ| ≤ ∫ x, |F x * v x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, ((epsilon / 2) * (v x) ^ 2 + (1 / (2 * epsilon)) * (F x) ^ 2) ∂μ :=
        integral_mono_ae hFv.abs hRHS (Filter.Eventually.of_forall hpt)
    _ = (epsilon / 2) * ∫ x, (v x) ^ 2 ∂μ + (1 / (2 * epsilon)) * ∫ x, (F x) ^ 2 ∂μ := by
        rw [integral_add (hvsq.const_mul (epsilon / 2)) (hFsq.const_mul (1 / (2 * epsilon))),
          integral_const_mul, integral_const_mul]

end DifferentialGeometry.Analysis.Integration
