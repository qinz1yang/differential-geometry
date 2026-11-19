module

public import DifferentialGeometry.Analysis.ODE.ScalarThreshold
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.TowerExtinctionBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTower
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Analysis.ODE

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

theorem exists_restrict_isExtinctAtHorizon_of_isExtinctAtHorizon (H : ObservedHistory.{u})
    (h : H.IsExtinctAtHorizon) :
    ∃ t : Icc (0 : ℝ) H.horizon, (H.restrict t).IsExtinctAtHorizon := by
  refine ⟨⟨H.horizon, H.horizon_nonneg, le_rfl⟩, ?_⟩
  rw [IsExtinctAtHorizon] at h ⊢
  have hstage : (H.restrict ⟨H.horizon, H.horizon_nonneg, le_rfl⟩).stage
      (Fin.last (H.restrict ⟨H.horizon, H.horizon_nonneg, le_rfl⟩).eventCount) =
      H.stage (Fin.last H.eventCount) := by
    rw [← H.activeStage_at_horizon]
    rfl
  rwa [hstage]

theorem not_restrict_zero_isExtinctAtHorizon {P : OrientedThreeStage.{u}} {g : P.Metric}
    (H : ObservedHistory.{u}) (A : InitialIdentification P g H) [Nonempty P.Carrier] :
    ¬ (H.restrict ⟨0, le_rfl, H.horizon_nonneg⟩).IsExtinctAtHorizon := by
  intro h
  have hzero : H.activeStage ⟨0, le_rfl, H.horizon_nonneg⟩ = 0 := by
    have h0 := H.activeStage_at_time (0 : Fin (H.eventCount + 1))
    simpa [H.time_zero] using h0
  have hcount : (H.restrict ⟨0, le_rfl, H.horizon_nonneg⟩).eventCount = 0 := by
    rw [ObservedHistory.restrict_eventCount]
    exact congrArg Fin.val hzero
  have hlast : Fin.last (H.restrict ⟨0, le_rfl, H.horizon_nonneg⟩).eventCount =
      (0 : Fin ((H.restrict ⟨0, le_rfl, H.horizon_nonneg⟩).eventCount + 1)) :=
    Fin.ext (by simpa using hcount)
  rw [IsExtinctAtHorizon, hlast] at h
  have hne : Nonempty ((H.restrict ⟨0, le_rfl, H.horizon_nonneg⟩).stage 0).Carrier := by
    rw [ObservedHistory.restrict_stage_zero]
    exact A.initial_nonempty
  exact hne.elim h.false

end ObservedHistory

namespace ObservationTower

theorem exists_uniformRecordsAbove_of_towerExtinct {P : OrientedThreeStage.{u}} {g : P.Metric}
    (T : ObservationTower P g) (h : towerExtinct T) :
    ∃ c A : ℝ, T.UniformRecordsAbove c A := by
  obtain ⟨B, hB⟩ := T.extinctAbove_iff_towerExtinct.mpr h
  obtain ⟨c, A, -, -, hBA⟩ := exists_extinctionThreshold_ge B
  exact ⟨c, A, T.uniformRecordsAbove_of_extinctAbove_extinctionThreshold
    (T.extinctAbove_mono hBA hB)⟩

end ObservationTower

namespace RetainedCoreObservationTower

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem not_history_zero_isExtinctAtHorizon (T : RetainedCoreObservationTower P g)
    [Nonempty P.Carrier] : ¬ (T.history 0).toHistory.IsExtinctAtHorizon := by
  intro h
  have hcount : (T.history 0).toHistory.eventCount = 0 :=
    ObservedHistory.eventCount_eq_zero_of_horizon_zero (T.history 0).toHistory
      (by simpa using T.horizon_eq 0)
  have hlast : Fin.last (T.history 0).toHistory.eventCount =
      (0 : Fin ((T.history 0).toHistory.eventCount + 1)) :=
    Fin.ext (by simpa using hcount)
  rw [ObservedHistory.IsExtinctAtHorizon, hlast] at h
  exact h.false (T.initial 0).initial_nonempty.some

end RetainedCoreObservationTower

theorem not_atZero_toHistory_isExtinctAtHorizon (P : OrientedThreeStage.{u}) [Nonempty P.Carrier]
    (g : P.Metric) : ¬ (RetainedCoreHistory.atZero P g).toHistory.IsExtinctAtHorizon := by
  intro h
  have hstage : (RetainedCoreHistory.atZero P g).toHistory.stage
      (Fin.last (RetainedCoreHistory.atZero P g).toHistory.eventCount) = P := rfl
  rw [ObservedHistory.IsExtinctAtHorizon, hstage] at h
  exact h.false (inferInstance : Nonempty P.Carrier).some

end DifferentialGeometry.RicciFlow.Surgery.Topology
