import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Operator.Basic
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.WeakDerivative.FundamentalTheorem
import DifferentialGeometry.Analysis.Calculus.Variations.MomentumPrimitive

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {T : ℝ}

theorem mom_primitive_l1
    (hT : 0 < T)
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (u : timeH1 X T) (F : ℝ → X)
    (hF : IntegrableOn F (Icc (0 : ℝ) T) volume)
    (hEuler : ∀ v : timeH1 X T, v.initial = 0 → v.toFun T = 0 →
      2 * inner ℝ (timeOp A hA C hC u.deriv) v.deriv +
        ∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (v.toFun t) = 0) :
    ∃ c : X, (fun t ↦ (2 : ℝ) • A t (u.deriv t))
      =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
        fun t ↦ c + ∫ r in (0 : ℝ)..t, F r := by
  exact DifferentialGeometry.Analysis.Calculus.Variations.exists_primitive_of_weak_euler
    hT A hA C hC u F hF hEuler

theorem mom_rep_cont_l1
    (hT : 0 < T)
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (u : timeH1 X T) (F : ℝ → X)
    (hF : IntegrableOn F (Icc (0 : ℝ) T) volume)
    (hEuler : ∀ v : timeH1 X T, v.initial = 0 → v.toFun T = 0 →
      2 * inner ℝ (timeOp A hA C hC u.deriv) v.deriv +
        ∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (v.toFun t) = 0) :
    ∃ c : X,
      ((fun t ↦ (2 : ℝ) • A t (u.deriv t))
        =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
          fun t ↦ c + ∫ r in (0 : ℝ)..t, F r) ∧
      ContinuousOn (fun t ↦ c + ∫ r in (0 : ℝ)..t, F r)
        (Icc (0 : ℝ) T) := by
  obtain ⟨c, hc⟩ := mom_primitive_l1 hT A hA C hC u F hF hEuler
  refine ⟨c, hc, continuousOn_const.add ?_⟩
  have hcont := continuousOn_primitive_interval (a := (0 : ℝ)) (b := T)
    (f := F) (μ := volume) (by
      rw [uIcc_of_le hT.le]
      exact hF)
  rwa [uIcc_of_le hT.le] at hcont

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
