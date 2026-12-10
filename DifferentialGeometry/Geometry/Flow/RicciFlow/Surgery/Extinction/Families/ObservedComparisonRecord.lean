module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.ObservedComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.Families.ObservedComparisonRecord
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Width.SurgeryWidthEvolution
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Eq
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section


open DifferentialGeometry.Analysis.Calculus DifferentialGeometry.Analysis.ODE

set_option autoImplicit false

noncomputable section

open Set Filter
open Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Topology ENNReal Manifold ContDiff


namespace DifferentialGeometry.RicciFlow.Surgery.Extinction.Families
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem historyWidth_eventJump_ereal (H : EventData.ObservedHistory.{u}) (parameters : Surgery.Topology.CutoffParameters)
    (cutoff : ∀ i : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H i parameters)
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (i : Fin H.eventCount) :
    ((Extinction.Families.horizonExtend H.horizon H.horizon_nonneg (Extinction.Width.historyWidth H h0 terminal)
        (H.time i.succ) : ℝ) : EReal) ≤
      liminf (fun s : ℝ => ((Extinction.Families.horizonExtend H.horizon H.horizon_nonneg
        (Extinction.Width.historyWidth H h0 terminal) s : ℝ) : EReal))
        (𝓝[<] (H.time i.succ)) := by
  have he : H.time i.succ ∈ Ioc (0 : ℝ) H.horizon :=
    EventData.ObservedHistory.eventTimes_subset_Ioc H ⟨i, rfl⟩
  have hp : Extinction.Width.historyStageTime H i.succ =
      (⟨H.time i.succ, ⟨he.1.le, he.2⟩⟩ : Icc (0 : ℝ) H.horizon) :=
    Subtype.ext rfl
  have hbase := Extinction.Width.historyWidth_event_jump H parameters cutoff h0 terminal i
  rw [hp] at hbase
  exact Extinction.Families.horizonExtend_eventJump_ereal H.horizon_nonneg
    (fun t => Extinction.Width.historyWidth_nonneg H h0 terminal t) he hbase

def observedHistoryWidthValue (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) : ℝ → ℝ :=
  Extinction.Families.horizonExtend H.horizon H.horizon_nonneg (Extinction.Width.historyWidth H h0 terminal)

theorem observedHistoryWidthValue_apply (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) H.horizon) :
    observedHistoryWidthValue H h0 terminal t =
      Extinction.Width.historyWidth H h0 terminal ⟨t, ht⟩ :=
  Extinction.Families.horizonExtend_apply H.horizon_nonneg _ ht

theorem observedHistoryWidthValue_initial (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) :
    observedHistoryWidthValue H h0 terminal 0 =
      Extinction.Width.historyWidth H h0 terminal (Extinction.Width.historyStageTime H 0) := by
  have hmem : (0 : ℝ) ∈ Icc (0 : ℝ) H.horizon := ⟨le_rfl, H.horizon_nonneg⟩
  have hstage : Extinction.Width.historyStageTime H 0 =
      (⟨0, hmem⟩ : Icc (0 : ℝ) H.horizon) := Subtype.ext H.time_zero
  rw [observedHistoryWidthValue, Extinction.Families.horizonExtend_apply H.horizon_nonneg _ hmem, ← hstage]

theorem observedHistoryWidthValue_not_event_continuousAt (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (t : Icc (0 : ℝ) H.horizon) (ht : t.1 ∉ H.eventTimes) :
    ContinuousAt (Extinction.Width.historyWidth H h0 terminal) t :=
  Extinction.Width.historyWidth_continuousAt_of_not_event H h0 terminal t
    (fun i h => ht ⟨i, h.symm⟩)

theorem observedHistoryWidthValue_nonneg (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (t : ℝ) : 0 ≤ observedHistoryWidthValue H h0 terminal t :=
  Extinction.Families.horizonExtend_nonneg H.horizon_nonneg _
    (fun s => Extinction.Width.historyWidth_nonneg H h0 terminal s) t

theorem observedComparisonRecord_of_historyWidth (H : EventData.ObservedHistory.{u})
    (h0 : ∀ c : ConnectedComponents (H.stage 0).Carrier,
      SimplyConnectedSpace ((H.stage 0).component c).Carrier)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    {c A : ℝ} (hc : 0 < c) (hHpos : 0 < H.horizon)
    (hinitial : Extinction.Width.historyWidth H h0 terminal
      (Extinction.Width.historyStageTime H 0) ≤ A)
    (hcont : ∀ t : Icc (0 : ℝ) H.horizon, t.1 ∉ H.eventTimes →
      ContinuousAt (Extinction.Width.historyWidth H h0 terminal) t)
    (hrcont : ∀ i : Fin H.eventCount, H.time i.succ < H.horizon →
      ContinuousWithinAt (Extinction.Width.historyWidth H h0 terminal)
        (Ici (Extinction.Width.historyStageTime H i.succ))
        (Extinction.Width.historyStageTime H i.succ))
    (hjump : ∀ i : Fin H.eventCount,
      ENNReal.ofReal (Extinction.Width.historyWidth H h0 terminal
          (Extinction.Width.historyStageTime H i.succ)) ≤
        liminf (fun t : Icc (0 : ℝ) H.horizon =>
          ENNReal.ofReal (Extinction.Width.historyWidth H h0 terminal t))
          (𝓝[<] (Extinction.Width.historyStageTime H i.succ)))
    (hdini : ∀ t ∈ Ico (0 : ℝ) H.horizon, t ∉ H.eventTimes →
      UpperRightDiniLE (observedHistoryWidthValue H h0 terminal) t
        (-2 * Real.pi + 3 * observedHistoryWidthValue H h0 terminal t / (4 * (t + c)))) :
    Nonempty (ObservedComparisonRecord H c A) :=
  ⟨{ value := observedHistoryWidthValue H h0 terminal
     hypotheses :=
       { c_pos := hc
         horizon_pos := hHpos
         finite_events := EventData.ObservedHistory.eventTimes_finite H
         events_subset := EventData.ObservedHistory.eventTimes_subset_Ioc H
         nonneg := fun t ht => by
           rw [observedHistoryWidthValue_apply H h0 terminal ht]
           exact Extinction.Width.historyWidth_nonneg H h0 terminal ⟨t, ht⟩
         continuous := fun t ht htE =>
           Extinction.Families.continuousWithinAt_horizonExtend_Icc H.horizon_nonneg ht
             (hcont ⟨t, ht⟩ htE)
         right_continuous := fun t ht => by
           by_cases htE : t ∈ H.eventTimes
           · obtain ⟨i, hi⟩ := htE
             have he0 : 0 ≤ H.time i.succ :=
               (EventData.ObservedHistory.eventTimes_subset_Ioc H ⟨i, rfl⟩).1.le
             have hlt : H.time i.succ < H.horizon := hi.trans_lt ht.2
             have hp : Extinction.Width.historyStageTime H i.succ =
                 (⟨H.time i.succ, ⟨he0, hlt.le⟩⟩ : Icc (0 : ℝ) H.horizon) :=
               Subtype.ext rfl
             rw [← hi]
             exact Extinction.Families.continuousWithinAt_horizonExtend_Ici H.horizon_nonneg
               ⟨he0, hlt⟩ (hp ▸ hrcont i hlt)
           · refine (Extinction.Families.continuousAt_horizonExtend H.horizon_nonneg
               (⟨ht.1, ht.2.le⟩ : t ∈ Icc (0 : ℝ) H.horizon)
               (hcont (⟨t, ⟨ht.1, ht.2.le⟩⟩ : Icc (0 : ℝ) H.horizon) htE)).continuousWithinAt
         incoming_jump := fun e he => by
           obtain ⟨i, hi⟩ := he
           have heIoc : H.time i.succ ∈ Ioc (0 : ℝ) H.horizon :=
             EventData.ObservedHistory.eventTimes_subset_Ioc H ⟨i, rfl⟩
           have hp : Extinction.Width.historyStageTime H i.succ =
               (⟨H.time i.succ, ⟨heIoc.1.le, heIoc.2⟩⟩ : Icc (0 : ℝ) H.horizon) :=
             Subtype.ext rfl
           rw [← hi]
           exact Extinction.Families.horizonExtend_eventJump_ereal H.horizon_nonneg
             (fun t => Extinction.Width.historyWidth_nonneg H h0 terminal t) heIoc
             (hp ▸ hjump i)
         dini := hdini }
     initial_le := by
       rw [observedHistoryWidthValue_initial H h0 terminal]
       exact hinitial }⟩

def HistoryScalarLowerBound (H : EventData.ObservedHistory.{u}) (c : ℝ) : Prop :=
  ∀ t : Icc (0 : ℝ) H.horizon, t.1 ∉ H.eventTimes →
    ∀ x : (H.stage (Extinction.Width.historyStageAt H t)).Carrier,
      -3 / (2 * (t.1 + c)) ≤
        metricScalarAt (Extinction.Width.historyStageMetric H
          (Extinction.Width.historyStageAt H t) t.1) x

theorem historyScalarLowerBound_half {H : EventData.ObservedHistory.{u}} {c : ℝ} (hc : 0 < c)
    (h : HistoryScalarLowerBound H c) {t : Icc (0 : ℝ) H.horizon}
    (ht : t.1 ∉ H.eventTimes) (x : (H.stage (Extinction.Width.historyStageAt H t)).Carrier) :
    -3 / (4 * (t.1 + c)) ≤
      metricScalarAt (Extinction.Width.historyStageMetric H
        (Extinction.Width.historyStageAt H t) t.1) x / 2 := by
  have hb := h t ht x
  have htc : 0 < 2 * (t.1 + c) := by linarith [t.2.1, hc]
  have h2 : -3 / (4 * (t.1 + c)) = (-3 / (2 * (t.1 + c))) / 2 := by
    field_simp
    ring
  rw [h2]
  exact div_le_div_of_nonneg_right hb (by norm_num)

namespace ObservedComparisonRecord
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {H : EventData.ObservedHistory.{u}} {c A : ℝ}


end ObservedComparisonRecord

end DifferentialGeometry.RicciFlow.Surgery.Extinction.Families
