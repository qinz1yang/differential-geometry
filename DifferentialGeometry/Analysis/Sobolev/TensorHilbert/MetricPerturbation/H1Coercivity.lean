module

public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

noncomputable section

open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev

theorem h1_coercive_of_metric_perturbation
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (C : ℝ≥0∞) (_hC0 : C ≠ 0) (_hCtop : C ≠ ⊤)
    {mass massH form formH : V → ℝ} {δ : ℝ}
    (hδ_half : δ < 1 / 2) (hδ_nn : 0 ≤ δ)
    (hmass0 : ∀ S, 0 ≤ mass S)
    (hmass : ∀ S, mass S ≤ C.toReal * massH S)
    (hform : ∀ S, (1 - δ / (1 - δ)) * form S ≤ C.toReal * formH S)
    (hnorm : ∀ S, ‖S‖ ^ 2 = mass S + form S)
    (S : V) :
    (1 - δ / (1 - δ)) * ‖S‖ ^ 2 ≤
      C.toReal * (massH S + formH S) := by
  have hδ_lt : δ < 1 := lt_trans hδ_half (by norm_num)
  have hden : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have hfrac0 : 0 ≤ δ / (1 - δ) := div_nonneg hδ_nn hden.le
  have hfrac1 : δ / (1 - δ) < 1 := (div_lt_one hden).2 (by linarith only [hδ_half])
  have hα0 : 0 ≤ 1 - δ / (1 - δ) := by linarith only [hfrac1]
  have hα1 : 1 - δ / (1 - δ) ≤ 1 := by linarith only [hfrac0]
  have hmasspart : (1 - δ / (1 - δ)) * mass S ≤ C.toReal * massH S := by
    exact (mul_le_of_le_one_left (hmass0 S) hα1).trans (hmass S)
  have hformpart : (1 - δ / (1 - δ)) * form S ≤ C.toReal * formH S := hform S
  rw [hnorm S]
  nlinarith only [hmasspart, hformpart]

end DifferentialGeometry.Analysis.Sobolev
