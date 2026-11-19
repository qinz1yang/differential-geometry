module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.TowerExtinctionHorizon
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem ObservedHistory.not_isEmpty_stage_of_ne_last (H : ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) (hj : j ≠ Fin.last H.eventCount) :
    ¬ IsEmpty (H.stage j).Carrier := by
  intro h
  exact hj (letI := h; ObservedHistory.empty_stage_is_last H j)

theorem ObservedHistory.nonempty_stage_of_ne_last (H : ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) (hj : j ≠ Fin.last H.eventCount) :
    Nonempty (H.stage j).Carrier :=
  not_isEmpty_iff.mp (ObservedHistory.not_isEmpty_stage_of_ne_last H j hj)

theorem MetricCutCapEvent.nonempty_discarded_of_isEmpty_output
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : MetricCutCapEvent P Q a s)
    (hQ : IsEmpty Q.Carrier) : Nonempty E.discarded.Carrier :=
  E.transition.nonempty_output_piece.resolve_left fun h => hQ.false h.some

theorem RetainedCoreEvent.nonempty_discarded_of_isEmpty_output
    {P Q : OrientedThreeStage.{u}} {a s : ℝ} (E : RetainedCoreEvent P Q a s)
    (hQ : IsEmpty Q.Carrier) : Nonempty E.discarded.Carrier :=
  E.transition.nonempty_output_piece.resolve_left fun h => hQ.false h.some

theorem ObservedHistory.exists_extinctionEvent_of_isExtinctAtHorizon (H : ObservedHistory.{u})
    [Nonempty (H.stage 0).Carrier] (hempty : H.IsExtinctAtHorizon) :
    ∃ i : Fin H.eventCount, i.succ = Fin.last H.eventCount ∧
      Nonempty (H.stage i.castSucc).Carrier ∧ IsEmpty (H.stage i.succ).Carrier ∧
      Nonempty (H.event i).discarded.Carrier := by
  have hlast : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := hempty
  have hn : 0 < H.eventCount := @Topology.ObservedHistory.eventCount_pos_of_empty H _ hlast
  let i : Fin H.eventCount := ⟨H.eventCount - 1, by omega⟩
  have hsucc : i.succ = Fin.last H.eventCount := by
    apply Fin.ext
    change H.eventCount - 1 + 1 = H.eventCount
    omega
  refine ⟨i, hsucc, H.incoming_nonempty i, ?_, ?_⟩
  · rw [hsucc]
    exact hempty
  · exact (H.event i).nonempty_discarded_of_isEmpty_output (by rw [hsucc]; exact hempty)

namespace RetainedCoreEvent

def extinctionHistory {P Q : OrientedThreeStage.{u}} {s : ℝ} (hs : 0 < s)
    (E : RetainedCoreEvent P Q 0 s) : RetainedCoreHistory.{u} where
  horizon := s
  horizon_nonneg := hs.le
  eventCount := 1
  time := Fin.cons 0 (fun _ : Fin 1 => s)
  time_strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  time_zero := rfl
  time_le_horizon := le_rfl
  stage := Fin.cons P (fun _ : Fin 1 => Q)
  initialMetric := Fin.cons (E.incoming.flow.base.metric 0) (fun _ : Fin 1 => E.outputMetric)
  coreEvent := Fin.cons E (fun i : Fin 0 => Fin.elim0 i)
  event_initial := by
    intro i
    fin_cases i
    rfl
  event_output := by
    intro i
    fin_cases i
    rfl
  finalSlab := fun h => absurd h (lt_irrefl s)
  horizon_slab_initial_metric := fun h => absurd h (lt_irrefl s)

theorem extinctionHistory_stage_last {P Q : OrientedThreeStage.{u}} {s : ℝ} (hs : 0 < s)
    (E : RetainedCoreEvent P Q 0 s) :
    (extinctionHistory hs E).stage (Fin.last (extinctionHistory hs E).eventCount) = Q := rfl

end RetainedCoreEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology
