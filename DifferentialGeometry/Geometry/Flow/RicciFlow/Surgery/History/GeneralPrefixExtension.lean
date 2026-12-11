module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.ConcatenationHorizon
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.GeneralCanonicalProduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordAccuracy
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordAccuracy
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry

public section

section CutoffRecordDelayedRadiusPortSource

set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

open DifferentialGeometry.RicciFlow.Surgery (affine_future_neckRadius_budget)

theorem exists_delayed_canonical_radius_records_at_join
    {H K J : RetainedCoreHistory.{u}}
    (F : AffineEventPrefix K J (H.time (Fin.last H.eventCount)) H.eventCount
      (Fin.last K.eventCount))
    (pH pK q : CutoffParameters)
    (hqneck : q.neckRadius = (pH.spliceAfter
      (translateCutoffParameters pK (H.time (Fin.last H.eventCount))) H.horizon).neckRadius)
    {rOld rNew A : ℝ} (hrNew : 0 < rNew) (hrNewOld : rNew ≤ rOld)
    (hanti : AntitoneOn pH.neckRadius (Ici 0))
    (hflat : ∀ t : ℝ, H.horizon ≤ t → pH.neckRadius t = rOld)
    (hA : H.horizon ≤ A)
    (hcut : ∀ i : Fin K.eventCount, pK.neckRadius (K.time i.succ) ≤ rNew) :
    let oldRadius : CutoffParameters := { q with
      neckRadius := pH.neckRadius, neckRadius_pos := pH.neckRadius_pos }
    let newRadius : CutoffParameters := { q with
      neckRadius := fun _ => rNew, neckRadius_pos := fun _ _ => hrNew }
    let p := oldRadius.spliceAfter newRadius A
    AntitoneOn p.neckRadius (Ici 0) ∧
      p.delta = q.delta ∧ p.protectedRadius = q.protectedRadius ∧
      p.fixed = q.fixed ∧ p.modelRadius = q.modelRadius ∧
      p.modelOrder = q.modelOrder ∧ p.modelAccuracy = q.modelAccuracy ∧
      p.recenterConstant = q.recenterConstant ∧
      (∀ t : ℝ, t ≤ A → p.neckRadius t = pH.neckRadius t) ∧
      (∀ t : ℝ, A < t → p.neckRadius t = rNew) ∧
      (∀ t : ℝ, t ≤ H.horizon → p.delta t = q.delta t ∧
        p.neckRadius t = q.neckRadius t ∧ p.protectedRadius t = q.protectedRadius t) ∧
      (∀ i : Fin J.eventCount,
        q.neckRadius (J.time i.succ) ≤ p.neckRadius (J.time i.succ)) ∧
      ∀ R : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i q,
        (∀ i b, ((R i).static b).hasCanonicalWindow) →
        ∃ S : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i p,
          (∀ i, (S i).nominalRadius = (R i).nominalRadius ∧
            (S i).delta = (R i).delta ∧ (S i).order = (R i).order ∧
            HEq (S i).neck (R i).neck ∧ HEq (S i).backward (R i).backward ∧
            HEq (S i).static (R i).static) ∧
          ∀ i b, ((S i).static b).hasCanonicalWindow := by
  classical
  dsimp only
  let oldRadius : CutoffParameters := { q with
    neckRadius := pH.neckRadius, neckRadius_pos := pH.neckRadius_pos }
  let newRadius : CutoffParameters := { q with
    neckRadius := fun _ => rNew, neckRadius_pos := fun _ _ => hrNew }
  let p := oldRadius.spliceAfter newRadius A
  have hdelta : p.delta = q.delta := by
    funext t
    simp only [p, oldRadius, newRadius, CutoffParameters.spliceAfter, ite_self]
  have hprotected : p.protectedRadius = q.protectedRadius := by
    funext t
    simp only [p, oldRadius, newRadius, CutoffParameters.spliceAfter, ite_self]
  have hbefore : ∀ t : ℝ, t ≤ A → p.neckRadius t = pH.neckRadius t := by
    intro t ht
    exact (oldRadius.spliceAfter_eval_of_le newRadius ht).2.1
  have hafter : ∀ t : ℝ, A < t → p.neckRadius t = rNew := by
    intro t ht
    exact (oldRadius.spliceAfter_eval_of_lt newRadius ht).2.1
  have hqbefore : ∀ t : ℝ, t ≤ H.horizon → q.neckRadius t = pH.neckRadius t := by
    intro t ht
    rw [hqneck]
    exact (pH.spliceAfter_eval_of_le
      (translateCutoffParameters pK (H.time (Fin.last H.eventCount))) ht).2.1
  have hpast : ∀ t : ℝ, t ≤ H.horizon → p.delta t = q.delta t ∧
      p.neckRadius t = q.neckRadius t ∧ p.protectedRadius t = q.protectedRadius t := by
    intro t ht
    exact ⟨congrFun hdelta t, (hbefore t (ht.trans hA)).trans (hqbefore t ht).symm,
      congrFun hprotected t⟩
  have hboundary : newRadius.neckRadius A ≤ oldRadius.neckRadius A := by
    change rNew ≤ pH.neckRadius A
    rw [hflat A hA]
    exact hrNewOld
  have hantitone : AntitoneOn p.neckRadius (Ici 0) :=
    oldRadius.spliceAfter_neckRadius_antitone newRadius A
      (fun _ hs _ ht hst => hanti hs.1 ht.1 hst)
      (fun _ _ _ _ _ => le_rfl) hboundary
  have hfuture : ∀ i : Fin J.eventCount, H.horizon < J.time i.succ →
      q.neckRadius (J.time i.succ) ≤ rNew := by
    intro i hi
    rw [hqneck]
    exact affine_future_neckRadius_budget F pH pK hcut i hi
  have hbudget : ∀ i : Fin J.eventCount,
      q.neckRadius (J.time i.succ) ≤ p.neckRadius (J.time i.succ) := by
    intro i
    by_cases hi : J.time i.succ ≤ H.horizon
    · exact ((hpast _ hi).2.1).symm.le
    · have hHlt := lt_of_not_ge hi
      by_cases htimeA : J.time i.succ ≤ A
      · rw [hbefore _ htimeA, hflat _ hHlt.le]
        exact (hfuture i hHlt).trans hrNewOld
      · rw [hafter _ (lt_of_not_ge htimeA)]
        exact hfuture i hHlt
  refine ⟨hantitone, hdelta, hprotected, rfl, rfl, rfl, rfl, rfl,
    hbefore, hafter, hpast, hbudget, ?_⟩
  intro R hwin
  have hnew := fun i => (R i).exists_of_delta_le_of_neckRadius_le (q := p)
    (congrFun hdelta _).symm.le (hbudget i) (congrFun hprotected _).symm
    rfl rfl rfl rfl rfl
  choose S hS using hnew
  refine ⟨S, hS, ?_⟩
  intro i
  exact EventData.MetricCutCapEvent.PresentedStaticCap.hasCanonicalWindow_of_family_heq
    rfl rfl rfl rfl HEq.rfl rfl rfl rfl rfl
    (R i).static (S i).static (hS i).2.2.2.2.2 (hwin i)

end DifferentialGeometry.RicciFlow.Surgery
end
end CutoffRecordDelayedRadiusPortSource

set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem general_controlled_history_extension
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (H : RetainedCoreHistory.{u}) (A : InitialIdentification P g H.toHistory)
    (hH : HistoryEventControl H) (B : ℝ) (hB : H.horizon < B) :
    ∃ (J : RetainedCoreHistory.{u}) (A' : InitialIdentification P g J.toHistory),
      J.horizon = B ∧ A.IsPrefixOf A' ∧ HistoryEventControl J ∧
      ∀ i, DifferentialGeometry.RicciFlow.Surgery.MetricEventGeometry (J.coreEvent i).toMetricCutCapEvent := by
  let Q := H.stage (Fin.last H.eventCount)
  let m := H.initialMetric (Fin.last H.eventCount)
  let c := H.time (Fin.last H.eventCount)
  have hlen : 0 < B-c := sub_pos.mpr (H.time_le_horizon.trans_lt hB)
  obtain ⟨K,A₀,p,hKB,hprefix,⟨records⟩,hbfr,hdisc,-⟩ :=
    general_finite_geometric_horizon Q m (B-c) hlen
  have hs : K.stage 0 = H.stage (Fin.last H.eventCount) := by
    simpa only [Fin.cast_zero,EventData.ObservedHistory.restrict_stage_zero]
      using hprefix.1.presentation.stage_eq 0
  have hm : HEq (K.initialMetric 0) (H.initialMetric (Fin.last H.eventCount)) := by
    simpa only [Fin.cast_zero,EventData.ObservedHistory.restrict_initialMetric_zero,
      EventData.ObservedHistory.restrict_stage_zero] using hprefix.1.presentation.initialMetric_heq 0
  have hK : HistoryEventControl K := fun i => ⟨(records i).singular,hbfr i,hdisc i⟩
  have htarget : K.horizon+c = B := by rw [hKB];ring
  have hbefore : H.horizon ≤ K.horizon + H.time (Fin.last H.eventCount) := by
    rw [htarget]
    exact hB.le
  obtain ⟨J,A',ha,hj,-,hc,hgeom⟩ :=
    marked_finite_history_concatenation H A K hH hK hs hm hbefore
  exact ⟨J,A',hj.trans htarget,ha,hc,hgeom⟩

end DifferentialGeometry.RicciFlow.Surgery
