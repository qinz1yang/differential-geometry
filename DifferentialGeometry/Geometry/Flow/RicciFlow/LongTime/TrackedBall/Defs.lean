module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorDomain

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

def clampT (K : EventData.ObservedHistory.{u}) (r : ℝ) : Icc (0 : ℝ) K.horizon :=
  ⟨max 0 (min r K.horizon), le_max_left _ _, max_le K.horizon_nonneg (min_le_right _ _)⟩

def actS (K : EventData.ObservedHistory.{u}) (r : ℝ) : Fin (K.eventCount + 1) :=
  K.activeStage (clampT K r)

def TrackedAt (K : EventData.ObservedHistory.{u}) {j0 j : Fin (K.eventCount + 1)} (hle : j0 ≤ j)
    {X : Type v} (J : X → (K.stage j0).Carrier) (p : X) (z : (K.stage j).Carrier) : Prop :=
  ∃ x : K.backwardSurvivorDomain j0 j hle, x.val = z ∧
    K.backwardSurvivorMap j0 j hle j0 le_rfl hle x = J p

end DifferentialGeometry.RicciFlow.LongTime
