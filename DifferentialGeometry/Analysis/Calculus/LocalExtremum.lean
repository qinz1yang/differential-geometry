module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

@[expose] public section

set_option autoImplicit false

open Set

noncomputable section

namespace DifferentialGeometry.Analysis

theorem exists_isLocalMin_of_eqOn_compl_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {g g0 : E → ℝ} {x0 : E} {R : ℝ}
    (hg : Continuous g)
    (hbelow : ∃ x₁ ∈ Metric.ball x0 R, ∀ y, ‖y - x0‖ = R → g x₁ < g0 y)
    (heq : Set.EqOn g g0 (Metric.ball x0 R)ᶜ) :
    ∃ x ∈ Metric.ball x0 R, IsLocalMin g x := by
  obtain ⟨x₁, hx₁, hlt⟩ := hbelow
  refine Metric.exists_isLocalMin_mem_ball (a := x0) (z := x₁) hg.continuousOn
    (Metric.mem_closedBall.2 ?_) ?_
  · exact (Metric.mem_ball.1 hx₁).le
  · intro y hy
    rw [Metric.mem_sphere, dist_eq_norm] at hy
    have hyout : y ∈ (Metric.ball x0 R)ᶜ := by
      rw [mem_compl_iff, Metric.mem_ball, dist_eq_norm]
      exact not_lt.2 hy.symm.le
    rw [heq hyout]
    exact hlt y hy

end DifferentialGeometry.Analysis
