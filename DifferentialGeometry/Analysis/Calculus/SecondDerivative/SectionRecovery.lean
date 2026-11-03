module

public import DifferentialGeometry.Analysis.Calculus.SecondDerivative.SectionComposition
public import DifferentialGeometry.Analysis.Calculus.Inverse.PartialDerivative

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace DifferentialGeometry
namespace Analysis

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem exists_secondDerivative_recovery_on_ball
    [CompleteSpace X]
    {F : P × X → Y} {p : P} {x : X}
    (hF : ContDiffAt ℝ 2 F (p, x))
    (hJ : (partialFDeriv₂ F p x).IsInvertible) :
    ∃ r > 0,
      ∀ (v : P → X) (z a b : P),
        (z, v z) ∈ Metric.closedBall (p, x) r →
        ContDiffAt ℝ 2 F (z, v z) →
        ContDiffAt ℝ 2 v z →
        (partialFDeriv₂ F z (v z)).inverse
            (fderiv ℝ (fderiv ℝ (fun y => F (y, v y))) z a b -
              fderiv ℝ (fderiv ℝ F) (z, v z)
                (a, fderiv ℝ v z a) (b, fderiv ℝ v z b)) =
          fderiv ℝ (fderiv ℝ v) z a b := by
  obtain ⟨r, hr, hinv, -⟩ :=
    exists_isInvertible_partialFDeriv₂_on_closedBall hF hJ
  exact ⟨r, hr, fun v z a b hz hFz hvz =>
    sectionD2_cancel F v z a b hFz hvz (hinv (z, v z) hz)⟩

end Analysis
end DifferentialGeometry

end
