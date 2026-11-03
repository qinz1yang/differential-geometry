module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

noncomputable section

open MeasureTheory

namespace DifferentialGeometry.Analysis.Integration.Measure

theorem hasDerivAt_weighted_average_centered
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (w : α → ℝ) (u : ℝ → α → ℝ) (h : ℝ → α → ℝ)
    (M N : ℝ → ℝ) (t : ℝ)
    (hM : HasDerivAt M (∫ x, w x * h t x ∂μ) t)
    (hN : HasDerivAt N
      (∫ x, w x * (deriv (fun s => u s x) t + h t x * u t x) ∂μ) t)
    (hN_eq : N t = ∫ x, w x * u t x ∂μ)
    (hM0 : M t ≠ 0)
    (hA : Integrable (fun x => w x * deriv (fun s => u s x) t) μ)
    (hB : Integrable (fun x => w x * h t x * u t x) μ)
    (hC : Integrable (fun x => w x * h t x) μ) :
    HasDerivAt (fun s => N s / M s)
      ((∫ x, w x * (deriv (fun s => u s x) t +
          h t x * (u t x - N t / M t)) ∂μ) / M t) t := by
  let D : ℝ := M t
  have hquot := hN.div hM hM0
  have hAB : Integrable (fun x => w x *
      (deriv (fun s => u s x) t + h t x * u t x)) μ := by
    refine (hA.add hB).congr (ae_of_all μ fun x => ?_)
    simp only [Pi.add_apply]
    ring
  have hsum : (∫ x, w x *
      (deriv (fun s => u s x) t + h t x * u t x) ∂μ) =
      (∫ x, w x * deriv (fun s => u s x) t ∂μ) +
        ∫ x, w x * h t x * u t x ∂μ := by
    calc
      _ = ∫ x, w x * deriv (fun s => u s x) t +
          w x * h t x * u t x ∂μ := by
        refine integral_congr_ae (ae_of_all μ fun x => ?_)
        ring
      _ = _ := integral_add hA hB
  have hcentered :
      (∫ x, w x * (deriv (fun s => u s x) t +
          h t x * (u t x - N t / D)) ∂μ) =
        (∫ x, w x * deriv (fun s => u s x) t ∂μ) +
          ∫ x, w x * h t x * u t x ∂μ - (N t / D) *
            ∫ x, w x * h t x ∂μ := by
    calc
      _ = ∫ x, w x * (deriv (fun s => u s x) t + h t x * u t x) -
          (N t / D) * (w x * h t x) ∂μ := by
        refine integral_congr_ae (ae_of_all μ fun x => ?_)
        ring
      _ = _ := by
        rw [integral_sub hAB (hC.const_mul (N t / D)),
          integral_const_mul, hsum]
  refine hquot.congr_deriv ?_
  change ((∫ x, w x *
      (deriv (fun s => u s x) t + h t x * u t x) ∂μ) * M t - N t *
        ∫ x, w x * h t x ∂μ) / M t ^ 2 =
    (∫ x, w x * (deriv (fun s => u s x) t +
      h t x * (u t x - N t / M t)) ∂μ) / M t
  dsimp only [D] at hcentered ⊢
  rw [hcentered, hsum, hN_eq]
  field_simp [hM0]

end DifferentialGeometry.Analysis.Integration.Measure

end
