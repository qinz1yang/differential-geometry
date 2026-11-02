import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceTracedPositiveWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaScalarWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.ShortTimeTerminalWindow

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem ksw {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀2 : θ₀ ≤ 1 / 2) : KappaScalarWindow.{u} θ₀ :=
  kappa_scalar_window_of_short_time_scalar_bound hθ₀ hθ₀2 (short_time_scalar_bound hθ₀)

theorem ksw_pos {θ : ℝ} (hθ : 0 < θ) : KappaScalarWindow.{u} θ :=
  KappaScalarWindow.mono (min_le_left θ (1 / 2)) (ksw (lt_min hθ one_half_pos) (min_le_right _ _))

end DifferentialGeometry.RicciFlow.Surgery.Topology
