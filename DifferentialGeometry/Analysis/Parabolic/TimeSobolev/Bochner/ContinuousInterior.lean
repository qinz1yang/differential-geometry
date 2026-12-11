module

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TimeSobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable {T : ℝ} {f : ℝ → X}

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem aestronglyMeasurable_of_continuousOn_Ioo
    (hf : ContinuousOn f (Set.Ioo (0 : ℝ) T)) :
    AEStronglyMeasurable f (timeMeasure T) := by
  have hrestrict : timeMeasure T = volume.restrict (Set.Ioo (0 : ℝ) T) := by
    rw [timeMeasure, Measure.restrict_congr_set (MeasureTheory.Ioo_ae_eq_Icc).symm]
  rw [hrestrict]
  exact hf.aestronglyMeasurable measurableSet_Ioo

def ofContinuousOnIoo (hf : ContinuousOn f (Set.Ioo (0 : ℝ) T)) {M : ℝ}
    (hM : ∀ᵐ t ∂(timeMeasure T), ‖f t‖ ≤ M) : timeL2 X T :=
  (MemLp.of_bound (aestronglyMeasurable_of_continuousOn_Ioo hf) M hM).toLp f

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem coeFn_ofContinuousOnIoo (hf : ContinuousOn f (Set.Ioo (0 : ℝ) T)) {M : ℝ}
    (hM : ∀ᵐ t ∂(timeMeasure T), ‖f t‖ ≤ M) :
    ofContinuousOnIoo hf hM =ᵐ[timeMeasure T] f :=
  (MemLp.of_bound (aestronglyMeasurable_of_continuousOn_Ioo hf) M hM).coeFn_toLp

omit [NormedSpace ℝ X] [CompleteSpace X] in
theorem exists_timeL2_of_continuousOn_Ioo
    (hf : ContinuousOn f (Set.Ioo (0 : ℝ) T)) {M : ℝ}
    (hM : ∀ᵐ t ∂(timeMeasure T), ‖f t‖ ≤ M) :
    ∃ F : timeL2 X T, (F : ℝ → X) =ᵐ[timeMeasure T] f :=
  ⟨ofContinuousOnIoo hf hM, coeFn_ofContinuousOnIoo hf hM⟩

end TimeSobolev
end Parabolic
end Analysis
end DifferentialGeometry
