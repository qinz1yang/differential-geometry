module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.BlockStepDefs

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem restart_ident {j : ℕ} (X : BlockState pBase C P g j) :
    X.history.time (Fin.last X.history.eventCount) =
        X.native.time (Fin.last X.native.eventCount) + X.shift ∧
      X.history.stage (Fin.last X.history.eventCount) =
        X.native.stage (Fin.last X.native.eventCount) ∧
      HEq (X.history.initialMetric (Fin.last X.history.eventCount))
        (X.native.initialMetric (Fin.last X.native.eventCount)) := by
  have hc := X.affine.count_eq
  have ht := X.affine.time_eq (Fin.last X.native.eventCount)
  have hs := X.affine.stage_eq (Fin.last X.native.eventCount)
  have hm := X.affine.initialMetric_heq (Fin.last X.native.eventCount)
  have e1 : (⟨X.offset + (Fin.last X.native.eventCount).val, by simp [hc]⟩ :
      Fin (X.history.eventCount + 1)) = Fin.last X.history.eventCount :=
    Fin.ext (by simp [hc])
  have e2 : (Fin.last X.native.eventCount).castLE (le_refl _) =
      Fin.last X.native.eventCount := Fin.ext rfl
  rw [e1, e2] at ht hs hm
  exact ⟨ht, hs, hm⟩

theorem shift_eq_restart {j : ℕ} {X : BlockState pBase C P g j}
    {Y : BlockState pBase C P g (j + 1)} {ℓ : BlockLookahead X}
    {req : BlockRequest} {d : ℝ} (hPE : PhysicalExtension X Y ℓ req d) :
    Y.shift = X.native.time (Fin.last X.native.eventCount) + X.shift :=
  hPE.shift_eq.trans (restart_ident X).1

theorem restart_le_horizon {j : ℕ} (X : BlockState pBase C P g j) :
    X.history.time (Fin.last X.history.eventCount) ≤ preparedSpatialHorizon j := by
  have h := X.history.toHistory.time_le_horizon_at (Fin.last X.history.eventCount)
  have hE : X.history.toHistory.horizon = preparedSpatialHorizon j := X.horizon_eq
  rw [hE] at h
  exact h

end DifferentialGeometry.RicciFlow.LongTime
