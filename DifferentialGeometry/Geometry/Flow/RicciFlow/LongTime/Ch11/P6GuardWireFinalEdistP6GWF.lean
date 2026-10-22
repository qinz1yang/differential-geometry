import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Dist.SmoothDistortionC11D
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.SliceDichotomyFinalP6HF

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem RetainedCoreHistory.edist_le_add_of_final_ricci_P6GWF (K : RetainedCoreHistory.{u})
    (h : K.time (Fin.last K.eventCount) < K.horizon) {s t ℓ : ℝ} (hℓ : 0 < ℓ) (hst : s ≤ t)
    (hs : K.time (Fin.last K.eventCount) < s) (ht : t < K.horizon)
    (p q : (K.stage (Fin.last K.eventCount)).Carrier)
    (hRic : ∀ r ∈ Ioo s t, ∀ z : (K.stage (Fin.last K.eventCount)).Carrier,
      ∀ ξ : TangentSpace ThreeModel z,
      (riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric r)
          p z < ENNReal.ofReal ℓ ∨
        riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric r)
          q z < ENNReal.ofReal ℓ) →
      ricciTensor (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric r) z ξ ξ ≤
        (3 / ℓ ^ 2) *
          (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric r).inner z ξ ξ) :
    riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric s) p q ≤
      riemannianEDistOf (((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow.base.metric t)
          p q +
        ENNReal.ofReal ((8 / ℓ) * (t - s)) :=
  ObservedHistory.edist_le_add_of_endpoint_ricci_solution_C11D
    ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).flow
    ((K.finalSlab h).restrictIncoming le_rfl h le_rfl).equation hst hℓ
    (fun _ hr => ⟨hs.le.trans hr.1, lt_of_le_of_lt hr.2 ht⟩)
    (fun _ hr => ⟨hs.trans hr.1, hr.2.trans ht⟩) p q hRic

theorem RetainedCoreHistory.edist_le_add_of_final_ricci_stage_P6GWF (K : RetainedCoreHistory.{u})
    (h : K.time (Fin.last K.eventCount) < K.horizon) {s t ℓ : ℝ} (hℓ : 0 < ℓ) (hst : s ≤ t)
    (hs : K.time (Fin.last K.eventCount) < s) (ht : t < K.horizon)
    (p q : (K.stage (Fin.last K.eventCount)).Carrier)
    (hRic : ∀ r ∈ Ioo s t, ∀ z : (K.stage (Fin.last K.eventCount)).Carrier,
      ∀ ξ : TangentSpace ThreeModel z,
      (riemannianEDistOf (K.toHistory.stageMetric (Fin.last K.eventCount) r) p z <
          ENNReal.ofReal ℓ ∨
        riemannianEDistOf (K.toHistory.stageMetric (Fin.last K.eventCount) r) q z <
          ENNReal.ofReal ℓ) →
      ricciTensor (K.toHistory.stageMetric (Fin.last K.eventCount) r) z ξ ξ ≤
        (3 / ℓ ^ 2) * (K.toHistory.stageMetric (Fin.last K.eventCount) r).inner z ξ ξ) :
    riemannianEDistOf (K.toHistory.stageMetric (Fin.last K.eventCount) s) p q ≤
      riemannianEDistOf (K.toHistory.stageMetric (Fin.last K.eventCount) t) p q +
        ENNReal.ofReal ((8 / ℓ) * (t - s)) := by
  simp only [K.stageMetric_last_restrict_P6HF h] at hRic ⊢
  exact K.edist_le_add_of_final_ricci_P6GWF h hℓ hst hs ht p q hRic

end DifferentialGeometry.RicciFlow.Surgery.Topology
