module

public import DifferentialGeometry.Analysis.Calculus.IntervalIntegral.Primitive
public import DifferentialGeometry.Analysis.Calculus.Variations.MomentumPrimitive

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*}
variable {T : ℝ}

section Primitive

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem primitive_c1
    (hT : 0 < T) (F : ℝ → X)
    (hF : ContinuousOn F (Icc (0 : ℝ) T)) (c : X) :
    ContDiffOn ℝ 1 (fun t ↦ c + ∫ r in (0 : ℝ)..t, F r)
        (Icc (0 : ℝ) T) ∧
      EqOn (derivWithin (fun t ↦ c + ∫ r in (0 : ℝ)..t, F r)
        (Icc (0 : ℝ) T)) F (Icc (0 : ℝ) T) := by
  exact DifferentialGeometry.Analysis.Calculus.contDiffOn_one_intervalIntegral hT F hF c

end Primitive

section Inner

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

theorem mom_rep_c1
    (hT : 0 < T)
    (A : ℝ → X →L[ℝ] X)
    (hA : AEStronglyMeasurable A (timeMeasure T))
    (C : NNReal)
    (hC : ∀ᵐ t ∂timeMeasure T, ‖A t‖ ≤ (C : ℝ))
    (u : timeH1 X T) (F : ℝ → X)
    (hF : ContinuousOn F (Icc (0 : ℝ) T))
    (hEuler : ∀ v : timeH1 X T, v.initial = 0 → v.toFun T = 0 →
      2 * inner ℝ (timeOp A hA C hC u.deriv) v.deriv +
        ∫ t in Icc (0 : ℝ) T, inner ℝ (F t) (v.toFun t) = 0) :
    ∃ c : X,
      ((fun t ↦ (2 : ℝ) • A t (u.deriv t))
        =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
          fun t ↦ c + ∫ r in (0 : ℝ)..t, F r) ∧
      ContDiffOn ℝ 1 (fun t ↦ c + ∫ r in (0 : ℝ)..t, F r)
        (Icc (0 : ℝ) T) ∧
      EqOn (derivWithin (fun t ↦ c + ∫ r in (0 : ℝ)..t, F r)
        (Icc (0 : ℝ) T)) F (Icc (0 : ℝ) T) := by
  have hFint : IntegrableOn F (Icc (0 : ℝ) T) volume :=
    hF.integrableOn_compact isCompact_Icc
  obtain ⟨c, hc⟩ :=
    DifferentialGeometry.Analysis.Calculus.Variations.exists_primitive_of_weak_euler
      hT A hA C hC u F hFint hEuler
  obtain ⟨hc1, hderiv⟩ :=
    DifferentialGeometry.Analysis.Calculus.contDiffOn_one_intervalIntegral hT F hF c
  exact ⟨c, hc, hc1, hderiv⟩

end Inner

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
