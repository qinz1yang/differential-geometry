module

public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TracedRegion

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u

theorem isTracedRegion.recenter {H : ObservedHistory.{u}}
    {t : Icc (0 : ℝ) H.horizon} {p q : (H.stageAt t).Carrier} {ρ τ K r : ℝ}
    (h : H.isTracedRegion t p ρ τ K) (hr : 0 < r)
    (hbuffer : riemannianEDistOf (H.stageMetric (H.activeStage t) t) p q +
      ENNReal.ofReal r ≤ ENNReal.ofReal ρ) :
    H.isTracedRegion t q r τ K := by
  obtain ⟨_, hτ, a, hat, ha, htrace⟩ := h
  let em : EMetricSpace (H.stageAt t).Carrier :=
    inducedEMetricSpace (H.stageMetric (H.activeStage t) t)
  have hem : ∀ a b : (H.stageAt t).Carrier,
      em.edist a b = riemannianEDistOf (H.stageMetric (H.activeStage t) t) a b :=
    fun _ _ => rfl
  have hdist : em.edist q p ≠ ⊤ := by
    rw [hem q p, riemannianEDistOf_comm]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((le_add_right le_rfl).trans hbuffer)
  have hle : em.edist q p + ENNReal.ofReal r ≤ ENNReal.ofReal ρ := by
    rw [hem q p, riemannianEDistOf_comm]
    exact hbuffer
  have hsub : @Metric.eball (H.stageAt t).Carrier em.toEDist q (ENNReal.ofReal r) ⊆
      @Metric.eball (H.stageAt t).Carrier em.toEDist p (ENNReal.ofReal ρ) :=
    @Metric.eball_subset (H.stageAt t).Carrier (H.stageAt t).topology
      (@PseudoEMetricSpace.toWeakPseudoEMetricSpace (H.stageAt t).Carrier em.toPseudoEMetricSpace)
      q p (ENNReal.ofReal r) (ENNReal.ofReal ρ) hle hdist
  refine ⟨hr, hτ, a, hat, ha, fun x hx => htrace x ?_⟩
  have hx' : x ∈ @Metric.eball (H.stageAt t).Carrier em.toEDist q (ENNReal.ofReal r) := by
    change em.edist x q < ENNReal.ofReal r
    rw [hem x q, riemannianEDistOf_comm]
    exact hx
  have hres := hsub hx'
  change em.edist x p < ENNReal.ofReal ρ at hres
  rw [hem x p, riemannianEDistOf_comm] at hres
  exact hres

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
