import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.TrackedTopology_S70
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.WindowSurvivor_S49

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u v

theorem tracked_restrict_S70 (K : ObservedHistory.{u}) {j0 j j' : Fin (K.eventCount + 1)}
    (hle : j0 ≤ j) (hle' : j0 ≤ j') (hj : j' ≤ j) {X : Type v} (J : X → (K.stage j0).Carrier)
    (p : X) (x : K.backwardSurvivorDomain j0 j hle)
    (hx : K.backwardSurvivorMap j0 j hle j0 le_rfl hle x = J p) :
    TrackedAt_S70 K hle' J p (K.backwardSurvivorMap j0 j hle j' hle' hj x) :=
  ⟨survivorRestrict_S49 K hle hle' le_rfl hj x, rfl, by
    rw [backwardSurvivorMap_survivorRestrict_S49 K hle hle' le_rfl hj j0 le_rfl hle' x]
    exact hx⟩

theorem tracked_exists_of_le_S70 (K : ObservedHistory.{u}) {j0 j j' : Fin (K.eventCount + 1)}
    (hle : j0 ≤ j) (hle' : j0 ≤ j') (hj : j' ≤ j) {X : Type v} (J : X → (K.stage j0).Carrier)
    (p : X) {z : (K.stage j).Carrier} (h : TrackedAt_S70 K hle J p z) :
    ∃ z', TrackedAt_S70 K hle' J p z' := by
  obtain ⟨x, -, hx⟩ := h
  exact ⟨_, tracked_restrict_S70 K hle hle' hj J p x hx⟩

end DifferentialGeometry.RicciFlow.LongTime
