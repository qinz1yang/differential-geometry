module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffDataRescaling
public import DifferentialGeometry.Analysis.ODE.DerivWithinScaling

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.derivativeBoundBefore_min_rescale
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) {c : ℝ} (hc : 0 < c)
    {Ctime : ℝ≥0} {qcan t₀ t₁ : ℝ} (h : G.DerivativeBoundBefore Ctime qcan (min t₀ t₁)) :
    (G.rescale c hc).DerivativeBoundBefore Ctime (c * qcan) (min (t₀ / c) (t₁ / c)) := by
  rw [min_div_div_right hc.le]
  exact G.derivativeBoundBefore_rescale hc h

namespace RetainedCoreHistory

variable (K : RetainedCoreHistory.{u}) {c : ℝ} (hc : 0 < c)

theorem eventSlabsDerivT_rescale {Ctime : ℝ≥0} {Q tK : ℝ}
    (h : ∀ j : Fin K.eventCount,
      (K.toHistory.event j).incoming.DerivativeBoundBefore Ctime Q (min (K.time j.succ) tK)) :
    ∀ j : Fin (K.rescale c hc).eventCount,
      ((K.rescale c hc).toHistory.event j).incoming.DerivativeBoundBefore Ctime (c * Q)
        (min ((K.rescale c hc).time j.succ) (tK / c)) :=
  fun j => (K.toHistory.event j).incoming.derivativeBoundBefore_min_rescale hc (h j)

theorem derivativeBoundBefore_finalSlab_min_rescale {Ctime : ℝ≥0} {qcan tK : ℝ}
    (h : ∀ hK : K.time (Fin.last K.eventCount) < K.horizon,
      ((K.finalSlab hK).restrictIncoming le_rfl hK le_rfl).DerivativeBoundBefore Ctime qcan
        (min K.horizon tK))
    (hfin : (K.rescale c hc).time (Fin.last (K.rescale c hc).eventCount) <
      (K.rescale c hc).horizon) :
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.DerivativeBoundBefore
      (((K.rescale c hc).finalSlab hfin).restrictIncoming le_rfl hfin le_rfl)
      Ctime (c * qcan) (min (K.rescale c hc).horizon (tK / c)) := by
  have h' : K.time (Fin.last K.eventCount) < K.horizon :=
    (div_lt_div_iff_of_pos_right hc).mp hfin
  have hG := h h'
  intro y t ht hq
  have hs : ∀ v, (((K.rescale c hc).finalSlab hfin).restrictIncoming le_rfl hfin
      le_rfl).flow.scalar v y =
      c * ((K.finalSlab h').restrictIncoming le_rfl h' le_rfl).flow.scalar (c * v) y := by
    intro v
    suffices key : ∀ z : (K.stage (Fin.last K.eventCount)).Carrier,
        metricScalarAt (((K.finalSlab h').rescale c hc).flow.metric v) z =
          c * metricScalarAt ((K.finalSlab h').flow.metric (c * v)) z from key y
    intro z
    rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.rescale_metric, metricScalarAt_scaleMetric, inv_inv]
  have hct : c * t ∈ Ioo (K.time (Fin.last K.eventCount)) (min K.horizon tK) := by
    obtain ⟨h1, h2⟩ := ht
    change K.time (Fin.last K.eventCount) / c < t at h1
    change t < min (K.horizon / c) (tK / c) at h2
    rw [div_lt_iff₀ hc] at h1
    rw [lt_min_iff, lt_div_iff₀ hc, lt_div_iff₀ hc] at h2
    exact ⟨by linarith, lt_min (by linarith [h2.1]) (by linarith [h2.2])⟩
  rw [hs] at hq
  have hq' : qcan < ((K.finalSlab h').restrictIncoming le_rfl h' le_rfl).flow.scalar (c * t) y :=
    (mul_lt_mul_iff_right₀ hc).mp hq
  have hD := hG y (c * t) hct hq'
  have hfun : (fun v => (((K.rescale c hc).finalSlab hfin).restrictIncoming le_rfl hfin
      le_rfl).flow.scalar v y) =
      fun s => c * ((K.finalSlab h').restrictIncoming le_rfl h' le_rfl).flow.scalar (c * s) y :=
    funext fun v => hs v
  simpa only [hfun, hs] using
    (derivWithin_const_mul_comp_mul_le_sq
      (f := fun u => ((K.finalSlab h').restrictIncoming le_rfl h' le_rfl).flow.scalar u y)
      (C := (Ctime : ℝ)) hc hD)

theorem eventSlabsDerivT_of_full {Ctime : ℝ≥0} {Q : ℝ}
    (h : K.EventSlabsDerivative Ctime Q (Fin.last K.eventCount)) (tK : ℝ) :
    ∀ j : Fin K.eventCount,
      (K.toHistory.event j).incoming.DerivativeBoundBefore Ctime Q (min (K.time j.succ) tK) :=
  fun j => (K.toHistory.event j).incoming.derivativeBoundBefore_mono (min_le_left _ _)
    (h j (Fin.castSucc_lt_last j))

theorem finalSlabDerivT_of_full {Ctime : ℝ≥0} {Q : ℝ}
    (h : ∀ hK : K.time (Fin.last K.eventCount) < K.horizon,
      ((K.finalSlab hK).restrictIncoming le_rfl hK le_rfl).DerivativeBoundBefore Ctime Q K.horizon)
    (tK : ℝ) :
    ∀ hK : K.time (Fin.last K.eventCount) < K.horizon,
      ((K.finalSlab hK).restrictIncoming le_rfl hK le_rfl).DerivativeBoundBefore Ctime Q
        (min K.horizon tK) :=
  fun hK => ((K.finalSlab hK).restrictIncoming le_rfl hK le_rfl).derivativeBoundBefore_mono
    (min_le_left _ _) (h hK)

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
