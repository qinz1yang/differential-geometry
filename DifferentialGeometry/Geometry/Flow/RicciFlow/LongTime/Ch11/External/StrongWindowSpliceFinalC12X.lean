import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.StrongWindowSpliceGlueC12X
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.StrongWindowSplicePostCC12X

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_hwinFar_radial_C12X {ε : ℝ} (hε : 0 < ε) (hε11 : ε < 1 / 11) {θ : ℝ}
    (hθ : 1 < θ) {θ₀ : ℝ} (hθ₀ : θ₀ < 1) :
    ∃ D₀ CS : ℝ, 0 < D₀ ∧ 1 ≤ CS ∧ HwinFar_C12X (RecordHypFar_C12X.{u} θ) ε θ₀ D₀ CS :=
  hwinFar_of_splicePost_C12X hε hε11 hθ hθ₀ fun r _ hη _ hL =>
    RetainedCoreHistory.exists_splicePost_C12X hθ₀ r hη hL

theorem exists_hwinYoungDeep_theta_of_far_radial_C12X {ε : ℝ} (hε : 0 < ε)
    (hε11 : ε < 1 / 11) {θ : ℝ} (hθ : 1 < θ) :
    ∃ D₀ θ₀ Cu : ℝ, 0 < D₀ ∧ 0 < θ₀ ∧ θ₀ < 1 ∧ 1 ≤ Cu ∧
      HwinYoungDeep_C12X (RecordHypFar_C12X.{u} θ) ε D₀ θ₀ Cu :=
  exists_hwinYoungDeep_of_far_C12X hε hε11 _ fun _ _ hθ₀ =>
    exists_hwinFar_radial_C12X hε hε11 hθ hθ₀

end DifferentialGeometry.RicciFlow.Surgery.Topology
