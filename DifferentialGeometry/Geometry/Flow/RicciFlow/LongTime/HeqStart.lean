import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryKernelHistory
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
open Manifold DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff ENNReal
universe u

namespace DifferentialGeometry.RicciFlow.LongTime

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}

theorem heq_start (n : ℕ) (τ : Icc (0 : ℝ) (F.tower.history n).horizon) {X : Type u}
    (f : X → (postStage F.observation (τ : ℝ)).Carrier)
    (last : Fin ((F.tower.history n).eventCount + 1))
    (ordered : (F.tower.history n).toHistory.activeStage τ ≤ last)
    (φ : X → (F.tower.history n).toHistory.backwardSurvivorDomain
      ((F.tower.history n).toHistory.activeStage τ) last ordered) (p : X)
    (hφ : (F.tower.history n).toHistory.backwardSurvivorMap
        ((F.tower.history n).toHistory.activeStage τ) last ordered
        ((F.tower.history n).toHistory.activeStage τ) le_rfl ordered (φ p) =
      cast (congrArg OrientedThreeStage.Carrier
        (postStage_eq_stage_active F.observation n τ)) (f p))
    (hf : (F.tower.history n).toHistory.activeStage τ ≤
      (F.tower.history n).toHistory.activeStage τ)
    (hl : (F.tower.history n).toHistory.activeStage τ ≤ last) :
    HEq ((F.tower.history n).toHistory.backwardSurvivorMap
      ((F.tower.history n).toHistory.activeStage τ) last ordered
      ((F.tower.history n).toHistory.activeStage τ) hf hl (φ p)) (f p) :=
  (heq_of_eq hφ).trans (cast_heq _ _)

end DifferentialGeometry.RicciFlow.LongTime
