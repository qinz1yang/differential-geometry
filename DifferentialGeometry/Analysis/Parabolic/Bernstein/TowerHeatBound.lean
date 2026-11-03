module

public import DifferentialGeometry.Analysis.Parabolic.Bernstein.Reaction

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic

open scoped BigOperators

variable {M : Type*}

theorem iteratedTower_heatBound
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {w wLap : ℕ → ℝ → M → ℝ} {reaction : ℝ → M → ℝ} {c : ℝ} {k : ℕ}
    (hHeatEq : ∀ (t : D.RegularTime) (x : M),
      HasDerivWithinAt (fun s : ℝ => w k s x)
        (wLap k (t : ℝ) x + (-2 * w (k + 1) (t : ℝ) x + reaction (t : ℝ) x))
        D.carrier (t : ℝ))
    (hReact : ∀ (t : D.RegularTime) (x : M),
      |reaction (t : ℝ) x| ≤
        ∑ j ∈ Finset.range (k + 1),
          c * Real.sqrt (w j (t : ℝ) x) * Real.sqrt (w (k - j) (t : ℝ) x) *
            Real.sqrt (w k (t : ℝ) x)) :
    TowerHeatBoundOn (D := D) w wLap c k := by
  intro t x
  refine ⟨_, hHeatEq t x, ?_⟩
  have hle : reaction (t : ℝ) x ≤
      towerReactionSum (M := M) w c k (t : ℝ) x := by
    simpa only [towerReactionSum] using
      (le_abs_self (reaction (t : ℝ) x)).trans (hReact t x)
  linarith

end Parabolic
end Analysis
end DifferentialGeometry

end
