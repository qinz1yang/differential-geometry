module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StrongWindowDeep

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

def DeepBackwardNecks (θ : ℝ) : RecordHyp.{u} :=
  fun H _ records => ∀ (i : Fin H.eventCount)
    (α : (H.toHistory.event i).transition.trace.tubes.Index),
    Nonempty (IncomingBackwardNeckDeep H.toHistory i ((records i).neck α)
      ((records i).nominalRadius ⟨α⟩) θ)

theorem exists_hwinYoungDeep_theta_of_far {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11)
    {θ : ℝ} (hθ : 1 < θ)
    (hfar : ∀ θ' : ℝ, 1 < θ' → ∀ θ₀ : ℝ, 0 < θ₀ → θ₀ < 1 →
      ∃ D₀ CS : ℝ, 0 < D₀ ∧ 1 ≤ CS ∧ HwinFar (DeepBackwardNecks.{u} θ') ε θ₀ D₀ CS) :
    ∃ D₀ θ₀ Cu : ℝ, 0 < D₀ ∧ 0 < θ₀ ∧ θ₀ < 1 ∧ 1 ≤ Cu ∧
      HwinYoungDeep (DeepBackwardNecks.{u} θ) ε D₀ θ₀ Cu :=
  exists_hwinYoungDeep_of_far hε hε' _ (hfar θ hθ)

theorem exists_hwinYoungDeep_fiveQuarters {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11)
    (hfar : ∀ θ₀ : ℝ, 0 < θ₀ → θ₀ < 1 →
      ∃ D₀ CS : ℝ, 0 < D₀ ∧ 1 ≤ CS ∧
        HwinFar (DeepBackwardNecks.{u} (5 / 4)) ε θ₀ D₀ CS) :
    ∃ D₀ θ₀ Cu : ℝ, 0 < D₀ ∧ 0 < θ₀ ∧ θ₀ < 1 ∧ 1 ≤ Cu ∧
      HwinYoungDeep (DeepBackwardNecks.{u} (5 / 4)) ε D₀ θ₀ Cu :=
  exists_hwinYoungDeep_of_far hε hε' _ hfar

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
