module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

theorem finalMetric_join {N J Kp : ObservedHistory.{u}} {a b c : ℝ} (hba : b = a + c)
    (hJ : ∀ t : ℝ, HEq (J.stageMetric (Fin.last J.eventCount) (t + b))
      (N.stageMetric (Fin.last N.eventCount) t))
    (hK : ∀ t : ℝ, HEq (Kp.stageMetric (Fin.last Kp.eventCount) (t + a))
      (N.stageMetric (Fin.last N.eventCount) t)) (t : ℝ) :
    HEq (J.stageMetric (Fin.last J.eventCount) (t + c))
      (Kp.stageMetric (Fin.last Kp.eventCount) t) := by
  have e1 : t + c = (t - a) + b := by rw [hba]; ring
  have e2 : (t - a) + a = t := sub_add_cancel t a
  have h1 := hJ (t - a)
  have h2 := hK (t - a)
  rw [← e1] at h1
  rw [e2] at h2
  exact h1.trans h2.symm

end DifferentialGeometry.RicciFlow.Surgery

end
