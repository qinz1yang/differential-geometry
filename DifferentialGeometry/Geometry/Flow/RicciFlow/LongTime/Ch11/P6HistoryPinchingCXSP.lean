import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6TraceAnalyticFirstExitCXSP
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6StatementP6A

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_history_pinching_of_records_CXSP (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ a₀ : ℝ, 0 < a₀ ∧
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ) {params : CutoffParameters}
        (_records : ∀ e : Fin (F.tower.history n).eventCount,
          GeometricCutoffRecord (F.tower.history n).toHistory e params)
        (w : Icc (0 : ℝ) (F.tower.history n).toHistory.horizon)
        (z : ((F.tower.history n).toHistory.stageAt w).Carrier),
        InFixedHamiltonIveyRegion
          ((F.tower.history n).toHistory.stageMetric
            ((F.tower.history n).toHistory.activeStage w) w) (a₀ + w) z := by
  obtain ⟨a₀, ha₀, hzero⟩ := exists_pos_fixedHamiltonIveyRegion_for_identified_histories P g
  refine ⟨a₀, ha₀, ?_⟩
  intro F n params records w z
  let H := (F.tower.history n).toHistory
  have hinit := hzero H (F.tower.initial n)
  have hHI := (H.fixedHamiltonIveyRegion_and_scalar_lower records ha₀ hinit.1 hinit.2).1
  exact (hHI (H.activeStage w) w (H.activeStage_mem w) z).1

end DifferentialGeometry.RicciFlow.LongTime
