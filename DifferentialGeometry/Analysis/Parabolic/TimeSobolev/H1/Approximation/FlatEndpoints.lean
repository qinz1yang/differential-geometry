module

public import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Approximation.Density

@[expose] public section

noncomputable section

open Set Filter

open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis.Parabolic.TimeSobolev

variable {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]

omit [CompleteSpace X] in
theorem exists_contDiff_one_approximation_flat_at_endpoints
    {L : Real} (hL : 0 ≤ L) (u : timeH1 X L) :
    ∃ w : Nat → timeH1 X L, ∃ f : Nat → Real → X,
      (∀ n, ContDiff Real 1 (f n)) ∧
        (∀ n, EqOn (w n).toFun (f n) (Icc (0 : Real) L)) ∧
        (∀ n, f n 0 = u.toFun 0) ∧ (∀ n, f n L = u.toFun L) ∧
        (∀ n, f n =ᶠ[nhds (0 : Real)] fun _ ↦ u.toFun 0) ∧
        (∀ n, f n =ᶠ[nhds L] fun _ ↦ u.toFun L) ∧
        Tendsto w atTop (nhds u) := by
  rcases hL.eq_or_lt with hL0 | hLpos
  · subst L
    refine ⟨fun _ ↦ u, fun _ _ ↦ u.toFun 0, fun _ ↦ contDiff_const, ?_,
      fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, tendsto_const_nhds⟩
    · intro n r hr
      have hr0 : r = 0 := le_antisymm hr.2 hr.1
      subst r
      rfl
    · exact fun _ ↦ Eventually.of_forall fun _ ↦ rfl
    · exact fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  · obtain ⟨w, f, hf, hwf, hf0, hfL, hfg0, hfgL, hw, _⟩ :=
      exists_flat_dense hLpos u
    exact ⟨w, f, hf, hwf, hf0, hfL, hfg0, hfgL, hw⟩

end DifferentialGeometry.Analysis.Parabolic.TimeSobolev
