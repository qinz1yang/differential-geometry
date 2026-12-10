module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction

public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry.Geometry.Curvature
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem RetainedCoreHistory.stageMetric_last_restrict (K : RetainedCoreHistory.{u})
    (hfin : K.time (Fin.last K.eventCount) < K.horizon) (v : ℝ) :
    K.toHistory.stageMetric (Fin.last K.eventCount) v =
      ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).flow.metric v := by
  rw [EventData.ObservedHistory.stageMetric_last_of_lt (H := K.toHistory) (h := hfin) v]
  rfl

theorem RetainedCoreHistory.hbound (K : RetainedCoreHistory.{u}) {C : ℝ≥0} {q : ℝ}
    (hfin : K.time (Fin.last K.eventCount) < K.horizon)
    (hslab : K.EventSlabsDerivative C q (Fin.last K.eventCount))
    (hderF : ((K.finalSlab hfin).restrictIncoming le_rfl hfin le_rfl).DerivativeBoundBefore C q
      K.horizon)
    {a t : Icc (0 : ℝ) K.toHistory.horizon} (hat : a ≤ t)
    {y : (K.toHistory.stageAt t).Carrier}
    (A : BackwardPointTrace K.toHistory (K.toHistory.activeStage a) (K.toHistory.activeStage t)
      (K.toHistory.activeStage_mono hat) y) :
    ∀ (v : Icc (0 : ℝ) K.toHistory.horizon) (hav : a ≤ v) (hvt : v ≤ t),
      K.toHistory.time (K.toHistory.activeStage v) < (v : ℝ) → (v : ℝ) < K.toHistory.horizon →
      q < metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
        (A.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
          (K.toHistory.activeStage_mono hvt)) →
      |derivWithin (fun s => metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) s)
        (A.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
          (K.toHistory.activeStage_mono hvt))) (Iic (v : ℝ)) v| ≤
        C * metricScalarAt (K.toHistory.stageMetric (K.toHistory.activeStage v) v)
          (A.point (K.toHistory.activeStage v) (K.toHistory.activeStage_mono hav)
            (K.toHistory.activeStage_mono hvt)) ^ 2 := by
  intro v hav hvt htv hvH hq
  by_cases hlast : K.toHistory.activeStage v = Fin.last K.eventCount
  · have hgenF : ∀ (m : Fin (K.eventCount + 1)) (hm : m = Fin.last K.eventCount)
        (h1 : K.toHistory.activeStage a ≤ m) (h2 : m ≤ K.toHistory.activeStage t),
        K.toHistory.time m < (v : ℝ) →
        q < metricScalarAt (K.toHistory.stageMetric m v) (A.point m h1 h2) →
        |derivWithin (fun s => metricScalarAt (K.toHistory.stageMetric m s) (A.point m h1 h2))
            (Iic (v : ℝ)) v| ≤
          C * metricScalarAt (K.toHistory.stageMetric m v) (A.point m h1 h2) ^ 2 := by
      intro m hm h1 h2 htm hqm
      subst hm
      simp only [K.stageMetric_last_restrict hfin] at hqm ⊢
      exact hderF _ v ⟨htm, hvH⟩ hqm
    exact hgenF _ hlast _ _ htv hq
  · have hlt : K.toHistory.activeStage v < Fin.last K.eventCount :=
      lt_of_le_of_ne (Fin.le_last _) hlast
    obtain ⟨e, he⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hlt)
    have hvlt : (K.toHistory.activeStage v).val < K.eventCount := by
      rw [← he]
      exact e.isLt
    have hnext := K.toHistory.activeStage_before_next v hvlt
    have hfin' : (⟨(K.toHistory.activeStage v).val + 1, by omega⟩ : Fin (K.eventCount + 1)) =
        e.succ := by
      apply Fin.ext
      change (K.toHistory.activeStage v).val + 1 = e.succ.val
      rw [Fin.val_succ, ← he, Fin.val_castSucc]
    have hv2 : (v : ℝ) < K.toHistory.time e.succ :=
      hnext.trans_eq (congrArg K.toHistory.time hfin')
    have hgen : ∀ (m : Fin (K.eventCount + 1)) (hm : e.castSucc = m)
        (h1 : K.toHistory.activeStage a ≤ m) (h2 : m ≤ K.toHistory.activeStage t),
        K.toHistory.time m < (v : ℝ) →
        q < metricScalarAt (K.toHistory.stageMetric m v) (A.point m h1 h2) →
        |derivWithin (fun s => metricScalarAt (K.toHistory.stageMetric m s) (A.point m h1 h2))
            (Iic (v : ℝ)) v| ≤
          C * metricScalarAt (K.toHistory.stageMetric m v) (A.point m h1 h2) ^ 2 := by
      intro m hm h1 h2 htm hqm
      subst hm
      simp only [EventData.ObservedHistory.stageMetric_castSucc_apply] at hqm ⊢
      exact hslab e (Fin.castSucc_lt_last e) _ v ⟨htm, hv2⟩ hqm
    exact hgen _ he _ _ htv hq

end DifferentialGeometry.RicciFlow.Surgery.Topology
