module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import DifferentialGeometry.Analysis.Calculus.CompactDerivativeBound

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Calculus

theorem exists_iteratedFDeriv_bound_on_ball {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {R : ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Metric.ball 0 R))
    {σ : ℝ} (hσ : σ < R) (q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Metric.ball 0 σ, ‖iteratedFDeriv ℝ q f z‖ ≤ C := by
  have hsub : Metric.closedBall (0 : E) σ ⊆ Metric.ball (0 : E) R := by
    intro z hz
    rw [Metric.mem_closedBall] at hz
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt hz hσ
  obtain ⟨C, hC0, hC⟩ :=
    exists_iteratedFDeriv_bound_on_compact Metric.isOpen_ball
      (isCompact_closedBall (0 : E) σ) hsub hf (q + 1)
  exact ⟨C, hC0, fun z hz =>
    hC q (Nat.lt_succ_self q) z (Metric.ball_subset_closedBall hz)⟩

end DifferentialGeometry.Analysis.Calculus
