module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import DifferentialGeometry.Analysis.Calculus.Variation.MomentumPrimitive

public section

section

noncomputable section

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Quadratic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T : ℝ}

theorem contDiffOn_one_intervalIntegral
    (hT : 0 < T) (F : ℝ → X)
    (hF : ContinuousOn F (Set.Icc (0 : ℝ) T)) (c : X) :
    ContDiffOn ℝ 1 (fun t ↦ c + ∫ r in (0 : ℝ)..t, F r)
        (Set.Icc (0 : ℝ) T) ∧
      EqOn (derivWithin (fun t ↦ c + ∫ r in (0 : ℝ)..t, F r)
        (Set.Icc (0 : ℝ) T)) F (Set.Icc (0 : ℝ) T) := by
  have hFint : IntegrableOn F (Set.Icc (0 : ℝ) T) volume :=
    hF.integrableOn_compact isCompact_Icc
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt (fun s ↦ c + ∫ r in (0 : ℝ)..s, F r) (F t)
        (Set.Icc (0 : ℝ) T) t := by
    intro t ht
    have : Fact (t ∈ Set.Icc (0 : ℝ) T) := ⟨ht⟩
    have hint : IntervalIntegrable F volume 0 t :=
      IntegrableOn.intervalIntegrable (by
        rw [uIcc_of_le ht.1]
        exact hFint.mono_set (Icc_subset_Icc le_rfl ht.2))
    have hmeas : StronglyMeasurableAtFilter F
        (𝓝[Set.Icc (0 : ℝ) T] t) volume :=
      ⟨Set.Icc (0 : ℝ) T, self_mem_nhdsWithin,
        hF.aestronglyMeasurable measurableSet_Icc⟩
    exact (intervalIntegral.integral_hasDerivWithinAt_right hint hmeas
      (hF t ht)).const_add c
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  have heq : EqOn
      (derivWithin (fun t ↦ c + ∫ r in (0 : ℝ)..t, F r)
        (Set.Icc (0 : ℝ) T)) F (Set.Icc (0 : ℝ) T) := by
    intro t ht
    exact (hd t ht).derivWithin (huniq.uniqueDiffWithinAt ht)
  refine ⟨?_, heq⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_derivWithin huniq]
  refine ⟨fun t ht ↦ (hd t ht).differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact hF.congr fun _ ht ↦ heq ht

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Quadratic

end
end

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
  exact DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Quadratic.contDiffOn_one_intervalIntegral hT F hF c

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
    DifferentialGeometry.Analysis.Calculus.Variation.exists_primitive_of_weak_euler
      hT A hA C hC u F hFint hEuler
  obtain ⟨hc1, hderiv⟩ :=
    DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Quadratic.contDiffOn_one_intervalIntegral hT F hF c
  exact ⟨c, hc, hc1, hderiv⟩

end Inner

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev

end
