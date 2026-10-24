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

theorem mom_primitive
    (hT : 0 < T)
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (u : timeH1 X T) (F : timeL2 X T)
    (hEuler : ∀ v : timeH1 X T, v.initial = 0 → v.toFun T = 0 →
      2 * inner ℝ (timeOp A hA C hC u.deriv) v.deriv +
        inner ℝ F v.toFunL2 = 0) :
    ∃ c : X, (fun t ↦ (2 : ℝ) • A t (u.deriv t))
      =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
        fun t ↦ c + ∫ r in (0 : ℝ)..t, F r := by
  have hFint : IntegrableOn (fun t ↦ F t) (Icc (0 : ℝ) T) volume :=
    (Lp.memLp F).integrable (by norm_num)
  have hEulerInt : ∀ v : timeH1 X T, v.initial = 0 → v.toFun T = 0 →
      2 * inner ℝ (timeOp A hA C hC u.deriv) v.deriv +
        ∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (v.toFun t) = 0 := by
    intro v hv0 hvT
    have h := hEuler v hv0 hvT
    have hinner : inner ℝ F v.toFunL2 =
        ∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (v.toFun t) := by
      rw [TimeSobolev.inner_def]
      apply MeasureTheory.integral_congr_ae
      filter_upwards [show v.toFunL2 =ᵐ[volume.restrict (Icc (0 : ℝ) T)] v.toFun by
        simpa only [timeMeasure, timeH1.toFunL2] using
          (TimeSobolev.coeFn_ofContinuousOn v.continuousOn_toFun)] with t ht
      rw [ht]
    rw [hinner] at h
    exact h
  exact DifferentialGeometry.Analysis.Calculus.Variations.exists_primitive_of_weak_euler
    hT A hA C hC u (fun t ↦ F t) hFint hEulerInt

theorem mom_rep_cont
    (hT : 0 < T)
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (u : timeH1 X T) (F : timeL2 X T)
    (hEuler : ∀ v : timeH1 X T, v.initial = 0 → v.toFun T = 0 →
      2 * inner ℝ (timeOp A hA C hC u.deriv) v.deriv +
        inner ℝ F v.toFunL2 = 0) :
    ∃ c : X,
      ((fun t ↦ (2 : ℝ) • A t (u.deriv t))
        =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
          fun t ↦ c + ∫ r in (0 : ℝ)..t, F r) ∧
      ContinuousOn (fun t ↦ c + ∫ r in (0 : ℝ)..t, F r)
        (Icc (0 : ℝ) T) := by
  obtain ⟨c, hc⟩ := mom_primitive hT A hA C hC u F hEuler
  refine ⟨c, hc, continuousOn_const.add ?_⟩
  have hFIcc : IntegrableOn (fun t ↦ F t) (Icc (0 : ℝ) T) volume :=
    (Lp.memLp F).integrable (by norm_num)
  have hcont := continuousOn_primitive_interval (a := (0 : ℝ)) (b := T)
    (f := fun t ↦ F t) (μ := volume) (by
      rw [uIcc_of_le hT.le]
      exact hFIcc)
  rwa [uIcc_of_le hT.le] at hcont

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
