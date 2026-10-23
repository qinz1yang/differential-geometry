import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceTracedPositiveWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6KSWShortWindowC11KS
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Local.BoundedCurvatureAtDistanceSliceTerminalWindow_C11KS2

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem ksw_C11KS2 {θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀2 : θ₀ ≤ 1 / 2) : KSW_C11KS.{u} θ₀ :=
  ksw_of_shortSLT_C11KS hθ₀ hθ₀2 (shortSLT_C11KS2 hθ₀)

theorem ksw_pos_C11KS2 {θ : ℝ} (hθ : 0 < θ) : KSW_C11KS.{u} θ :=
  KSW_C11KS.mono (min_le_left θ (1 / 2)) (ksw_C11KS2 (lt_min hθ one_half_pos) (min_le_right _ _))

end DifferentialGeometry.RicciFlow.Surgery.Topology
