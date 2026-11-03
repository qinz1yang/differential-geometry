module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DifferentialGeometry.Analysis.FunctionalAnalysis

variable {X : Type*} [NormedAddCommGroup X]

theorem norm_sub_le_of_continuousOn_of_ae_eq
    {T C : ℝ} (hT : 0 < T)
    {W V F G : ℝ → X}
    (hW : ContinuousOn W (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T))
    (hWF : W =ᵐ[timeMeasure T] F) (hVG : V =ᵐ[timeMeasure T] G)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖F t - G t‖ ≤ C) :
    ∀ t ∈ Icc 0 T, ‖W t - V t‖ ≤ C := by
  have hWV : ∀ᵐ t ∂timeMeasure T, ‖W t - V t‖ ≤ C := by
    filter_upwards [hWF, hVG, hC] with t hWt hVt hCt
    rw [hWt, hVt]
    exact hCt
  have hnorm : ContinuousOn (fun t => ‖W t - V t‖) (Icc 0 T) :=
    (hW.sub hV).norm
  have hmin : (fun t => min ‖W t - V t‖ C) =ᵐ[timeMeasure T]
      fun t => ‖W t - V t‖ :=
    hWV.mono fun t ht => min_eq_left ht
  intro t ht
  exact min_eq_left_iff.mp
    (Measure.eqOn_Icc_of_ae_eq (μ := volume) hT.ne hmin
      (hnorm.inf continuousOn_const) hnorm ht)

end DifferentialGeometry.Analysis.FunctionalAnalysis

end
