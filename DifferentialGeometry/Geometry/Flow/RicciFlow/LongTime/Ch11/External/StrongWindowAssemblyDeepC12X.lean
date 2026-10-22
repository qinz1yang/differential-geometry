import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.StrongWindowAssemblyC12X
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.StrongWindowDeepC12X

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def DeepBackwardNecks_C12X (θ : ℝ) : RecordHyp_C12X.{u} :=
  fun H _ records => ∀ (i : Fin H.eventCount)
    (α : (H.toHistory.event i).transition.trace.tubes.Index),
    Nonempty (IncomingBackwardNeckDeep_C12X H.toHistory i ((records i).neck α)
      ((records i).nominalRadius ⟨α⟩) θ)

theorem exists_hwinYoungDeep_theta_of_far_C12X {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11)
    {θ : ℝ} (hθ : 1 < θ)
    (hfar : ∀ θ' : ℝ, 1 < θ' → ∀ θ₀ : ℝ, 0 < θ₀ → θ₀ < 1 →
      ∃ D₀ CS : ℝ, 0 < D₀ ∧ 1 ≤ CS ∧ HwinFar_C12X (DeepBackwardNecks_C12X.{u} θ') ε θ₀ D₀ CS) :
    ∃ D₀ θ₀ Cu : ℝ, 0 < D₀ ∧ 0 < θ₀ ∧ θ₀ < 1 ∧ 1 ≤ Cu ∧
      HwinYoungDeep_C12X (DeepBackwardNecks_C12X.{u} θ) ε D₀ θ₀ Cu :=
  exists_hwinYoungDeep_of_far_C12X hε hε' _ (hfar θ hθ)

theorem exists_hwinYoungDeep_fiveQuarters_C12X {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11)
    (hfar : ∀ θ₀ : ℝ, 0 < θ₀ → θ₀ < 1 →
      ∃ D₀ CS : ℝ, 0 < D₀ ∧ 1 ≤ CS ∧
        HwinFar_C12X (DeepBackwardNecks_C12X.{u} (5 / 4)) ε θ₀ D₀ CS) :
    ∃ D₀ θ₀ Cu : ℝ, 0 < D₀ ∧ 0 < θ₀ ∧ θ₀ < 1 ∧ 1 ≤ Cu ∧
      HwinYoungDeep_C12X (DeepBackwardNecks_C12X.{u} (5 / 4)) ε D₀ θ₀ Cu :=
  exists_hwinYoungDeep_of_far_C12X hε hε' _ hfar

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
