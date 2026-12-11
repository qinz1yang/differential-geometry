module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Operator.Basic

public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped NNReal

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X Y : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {T : ℝ}

theorem timeOp_weak_lim
    (A : ℕ → ℝ → X →L[ℝ] Y) (A_lim : ℝ → X →L[ℝ] Y)
    (hA : ∀ n, AEStronglyMeasurable (A n) (timeMeasure T))
    (hA_lim : AEStronglyMeasurable A_lim (timeMeasure T))
    (C : ℕ → NNReal) (C_lim : NNReal)
    (hC : ∀ n, ∀ᵐ t ∂timeMeasure T, ‖A n t‖ ≤ (C n : ℝ))
    (hC_lim : ∀ᵐ t ∂timeMeasure T, ‖A_lim t‖ ≤ (C_lim : ℝ))
    (ε : ℕ → NNReal) (hε : Tendsto ε atTop (nhds 0))
    (hconv : ∀ n, ∀ᵐ t ∂timeMeasure T, ‖A n t - A_lim t‖ ≤ (ε n : ℝ))
    (u : ℕ → timeL2 X T) (u_lim : timeL2 X T)
    (hu : ∀ z, Tendsto (fun n ↦ inner ℝ (u n) z) atTop
      (nhds (inner ℝ u_lim z))) :
    ∀ z, Tendsto
      (fun n ↦ inner ℝ (timeOp (A n) (hA n) (C n) (hC n) (u n)) z) atTop
      (nhds (inner ℝ (timeOp A_lim hA_lim C_lim hC_lim u_lim) z)) := by
  have huniform : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ᵐ t ∂timeMeasure T, ‖A n t - A_lim t‖ ≤ δ := by
    intro δ hδ
    have hεδ : ∀ᶠ n in atTop, (ε n : ℝ) < δ := by
      have hcoe : Tendsto (fun n => (ε n : ℝ)) atTop (nhds 0) := NNReal.tendsto_coe.2 hε
      exact hcoe.eventually (Iio_mem_nhds hδ)
    filter_upwards [hεδ] with n hn
    filter_upwards [hconv n] with t ht
    exact ht.trans hn.le
  simpa only [timeOp] using
    DifferentialGeometry.Analysis.Integration.Lp.multiplicationOperator_weak_tendsto
      A A_lim hA hA_lim C C_lim hC hC_lim huniform u u_lim hu

theorem timeOp_weak_uniform
    (A : ℕ → ℝ → X →L[ℝ] Y) (A_lim : ℝ → X →L[ℝ] Y)
    (hA : ∀ n, AEStronglyMeasurable (A n) (timeMeasure T))
    (hA_lim : AEStronglyMeasurable A_lim (timeMeasure T))
    (C : ℕ → NNReal) (C_lim : NNReal)
    (hC : ∀ n, ∀ᵐ t ∂timeMeasure T, ‖A n t‖ ≤ (C n : ℝ))
    (hC_lim : ∀ᵐ t ∂timeMeasure T, ‖A_lim t‖ ≤ (C_lim : ℝ))
    (hconv : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∀ᵐ t ∂timeMeasure T, ‖A n t - A_lim t‖ ≤ δ)
    (u : ℕ → timeL2 X T) (u_lim : timeL2 X T)
    (hu : ∀ z, Tendsto (fun n ↦ inner ℝ (u n) z) atTop
      (nhds (inner ℝ u_lim z))) :
    ∀ z, Tendsto
      (fun n ↦ inner ℝ (timeOp (A n) (hA n) (C n) (hC n) (u n)) z) atTop
      (nhds (inner ℝ (timeOp A_lim hA_lim C_lim hC_lim u_lim) z)) := by
  simpa only [timeOp] using
    DifferentialGeometry.Analysis.Integration.Lp.multiplicationOperator_weak_tendsto
      A A_lim hA hA_lim C C_lim hC hC_lim hconv u u_lim hu

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
