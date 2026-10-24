import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Shift
import DifferentialGeometry.Analysis.Complex.LogarithmicGradient
import DifferentialGeometry.Analysis.Elliptic.Harmonic.GradientEstimate

noncomputable section

open Set Metric InnerProductSpace Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem norm_gradient_le_of_harmonicOnNhd_ball
    {u : ℂ → ℝ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (ball c R))
    (hbound : ∀ z ∈ ball c R, |u z| ≤ M) :
    ‖gradient u c‖ ≤ 8 * M / R := by
  exact (norm_gradient_le_of_harmonicOnNhd_ball_of_finiteDimensional
    (E := ℂ) hR hu hbound).2 Complex.finrank_real_complex

end DifferentialGeometry.Analysis

end
