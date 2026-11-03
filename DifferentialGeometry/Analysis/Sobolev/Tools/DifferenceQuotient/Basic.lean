module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem integral_slope_mul_eq_neg_integral_mul_slope (T : α ≃ᵐ α)
    (hT : MeasurePreserving T μ μ) {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {h : ℝ} (hh : h ≠ 0) :
    ∫ x, ((f (T x) - f x) / h) * g x ∂μ =
      -∫ x, f x * ((g x - g (T.symm x)) / h) ∂μ := by
  have hHolder : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 := by
    constructor
    rw [show (1 : ℝ≥0∞)⁻¹ = 1 from inv_one]
    rw [ENNReal.inv_two_add_inv_two]
  have hTsymm : MeasurePreserving T.symm μ μ := hT.symm T
  have hfT : MemLp (fun x => f (T x)) 2 μ := hf.comp_measurePreserving hT
  have hgTs : MemLp (fun x => g (T.symm x)) 2 μ := hg.comp_measurePreserving hTsymm
  have hfg : Integrable (fun x => f x * g x) μ := by
    have := hHolder
    exact MemLp.integrable_mul hf hg
  have hfTg : Integrable (fun x => f (T x) * g x) μ := by
    have := hHolder
    exact MemLp.integrable_mul hfT hg
  have hfgTs : Integrable (fun x => f x * g (T.symm x)) μ := by
    have := hHolder
    exact MemLp.integrable_mul hf hgTs
  have hsubst : ∫ x, f (T x) * g x ∂μ = ∫ x, f x * g (T.symm x) ∂μ := by
    have hcv := hT.integral_comp' (fun y => f y * g (T.symm y))
    simpa only [T.symm_apply_apply] using hcv
  have hLHS :
      ∫ x, ((f (T x) - f x) / h) * g x ∂μ =
        (∫ x, f (T x) * g x ∂μ - ∫ x, f x * g x ∂μ) / h := by
    rw [← integral_sub hfTg hfg, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    field_simp [hh]
  have hRHS :
      ∫ x, f x * ((g x - g (T.symm x)) / h) ∂μ =
        (∫ x, f x * g x ∂μ - ∫ x, f x * g (T.symm x) ∂μ) / h := by
    rw [← integral_sub hfg hfgTs, ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    ring
  rw [hLHS, hRHS, hsubst]
  ring

end MeasureTheory
