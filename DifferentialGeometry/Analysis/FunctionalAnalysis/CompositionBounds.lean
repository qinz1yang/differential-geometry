module

public import Mathlib.Analysis.Normed.Operator.NNNorm

@[expose] public section

noncomputable section

open scoped NNReal

namespace DifferentialGeometry
namespace Analysis

theorem lipschitzWith_add_comp_explicit {W H₁ H₂ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (D : W →L[ℝ] W) (Rmap : H₁ →L[ℝ] W) (E : W →L[ℝ] H₂)
    {N : H₂ → H₁} {K : ℝ≥0} (hN : LipschitzWith K N) :
    LipschitzWith (‖D‖₊ + ‖Rmap‖₊ * K * ‖E‖₊)
        (fun w => D w + Rmap (N (E w))) ∧
      ∀ w, ‖D w + Rmap (N (E w))‖ ≤
        ‖Rmap‖ * ‖N 0‖ + (‖D‖ + ‖Rmap‖ * (K : ℝ) * ‖E‖) * ‖w‖ := by
  constructor
  · have hD : LipschitzWith ‖D‖₊ D := D.lipschitzWith
    have hR : LipschitzWith ‖Rmap‖₊ Rmap := Rmap.lipschitzWith
    have hE : LipschitzWith ‖E‖₊ E := E.lipschitzWith
    simpa [mul_assoc] using hD.add (hR.comp (hN.comp hE))
  · intro w
    have hNw : ‖N (E w)‖ ≤ ‖N 0‖ + (K : ℝ) * ‖E w‖ := by
      have hdist := hN.dist_le_mul (E w) 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at hdist
      calc ‖N (E w)‖ = ‖N (E w) - N 0 + N 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖N (E w) - N 0‖ + ‖N 0‖ := norm_add_le _ _
        _ ≤ (K : ℝ) * ‖E w‖ + ‖N 0‖ := by
              simpa [add_comm] using add_le_add_right hdist ‖N 0‖
        _ = ‖N 0‖ + (K : ℝ) * ‖E w‖ := by ring
    have hD_bd : ‖D w‖ ≤ ‖D‖ * ‖w‖ := D.le_opNorm w
    have hR_bd : ‖Rmap (N (E w))‖ ≤ ‖Rmap‖ * ‖N (E w)‖ := Rmap.le_opNorm _
    have hE_bd : ‖E w‖ ≤ ‖E‖ * ‖w‖ := E.le_opNorm w
    have hRnn : 0 ≤ ‖Rmap‖ := norm_nonneg Rmap
    calc ‖D w + Rmap (N (E w))‖
        ≤ ‖D w‖ + ‖Rmap (N (E w))‖ := norm_add_le _ _
      _ ≤ ‖D‖ * ‖w‖ + ‖Rmap‖ * (‖N 0‖ + (K : ℝ) * ‖E w‖) := by
            exact add_le_add hD_bd (le_trans hR_bd (mul_le_mul_of_nonneg_left hNw hRnn))
      _ ≤ ‖D‖ * ‖w‖ + ‖Rmap‖ * (‖N 0‖ + (K : ℝ) * (‖E‖ * ‖w‖)) := by
            gcongr
      _ = ‖Rmap‖ * ‖N 0‖ + (‖D‖ + ‖Rmap‖ * (K : ℝ) * ‖E‖) * ‖w‖ := by ring

theorem lipschitzWith_add_comp {W H₁ H₂ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    (D : W →L[ℝ] W) (Rmap : H₁ →L[ℝ] W) (E : W →L[ℝ] H₂)
    {N : H₂ → H₁} {K : ℝ≥0} (hN : LipschitzWith K N) :
    ∃ K' : ℝ≥0, LipschitzWith K' (fun w => D w + Rmap (N (E w))) ∧
      ∀ w, ‖D w + Rmap (N (E w))‖ ≤
        ‖Rmap‖ * ‖N 0‖ + (‖D‖ + ‖Rmap‖ * (K : ℝ) * ‖E‖) * ‖w‖ := by
  exact ⟨_, lipschitzWith_add_comp_explicit D Rmap E hN⟩

end Analysis
end DifferentialGeometry

end
