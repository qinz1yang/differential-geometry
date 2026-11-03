module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Bochner.L2

@[expose] public section

noncomputable section

open MeasureTheory Set
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DifferentialGeometry.Analysis

theorem exists_timeL2_clm_apply_of_uniform_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ} (A : ℝ → H →L[ℝ] H)
    (hA : ∀ v, AEStronglyMeasurable (fun t => A t v) (timeMeasure T))
    {C : ℝ} (hC : ∀ t ∈ Icc 0 T, ‖A t‖ ≤ C)
    (u : timeL2 H T) :
    ∃ w : timeL2 H T, w =ᵐ[timeMeasure T] fun t => A t (u t) := by
  have hmeas : AEStronglyMeasurable (fun t => A t (u t)) (timeMeasure T) :=
    AEStronglyMeasurable.clm_apply_of_apply_aestronglyMeasurable
      A hA u (Lp.aestronglyMeasurable u)
  have hmem : MemLp (fun t => A t (u t)) 2 (timeMeasure T) := by
    refine MemLp.of_le_mul (c := max 0 C) (Lp.memLp u) hmeas ?_
    unfold timeMeasure
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    calc
      ‖A t (u t)‖ ≤ ‖A t‖ * ‖u t‖ := (A t).le_opNorm (u t)
      _ ≤ max 0 C * ‖u t‖ := by
        gcongr
        exact (hC t ht).trans (le_max_right 0 C)
  exact ⟨hmem.toLp (fun t => A t (u t)), hmem.coeFn_toLp⟩

end DifferentialGeometry.Analysis
