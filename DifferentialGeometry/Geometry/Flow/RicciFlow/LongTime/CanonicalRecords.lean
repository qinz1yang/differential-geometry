module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StaticCapCoreExclusion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PreparedChainRadialRecords

public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem window_ne_of_regularCrossing_of_radial_records {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (params : CutoffParameters)
    (records : ∀ n, ∀ e : Fin (F.tower.history n).eventCount,
      GeometricCutoffRecord (F.tower.history n).toHistory e params)
    (hrad : ∀ n e b, ((records n e).static b).witness.HasRadialCoordinates) :
    ∀ (n : ℕ) (e : Fin (F.tower.history n).eventCount)
      (pm : ((F.tower.history n).toHistory.stage e.castSucc).Carrier)
      (pp : ((F.tower.history n).toHistory.stage e.succ).Carrier),
      ((F.tower.history n).toHistory.event e).RegularCrossing pm pp →
      ∀ (b : ((F.tower.history n).toHistory.event e).RetainedBoundaryIndex)
        (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
        ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd → ((records n e).static b).window z ≠ pp :=
  fun n e _ _ hcross b z hz =>
    window_ne_of_regularCrossing_of_radial _ ((records n e).static b) (hrad n e b) z hz
      hcross

theorem exists_records_with_core_exclusion
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {pBase : CutoffParameters} {Γ : ClosedBirthConstants}
    (S : History.PreparedSpatialChain pBase Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (hTower : F.tower = S.tower) (q : CutoffParameters)
    (hdiag : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
      q.neckRadius t = (chainDiagonal S).neckRadius t) :
    ∃ (params : CutoffParameters)
      (records : ∀ n, ∀ e : Fin (F.tower.history n).eventCount,
        GeometricCutoffRecord (F.tower.history n).toHistory e params),
      (∀ n e b, ((records n e).static b).hasCanonicalWindow) ∧
      (∀ n e b, ((records n e).static b).hasLinkedCanonicalWindow) ∧
      (∀ n e b, ((records n e).static b).witness.HasRadialCoordinates) ∧
      ∀ (n : ℕ) (e : Fin (F.tower.history n).eventCount)
        (pm : ((F.tower.history n).toHistory.stage e.castSucc).Carrier)
        (pp : ((F.tower.history n).toHistory.stage e.succ).Carrier),
        ((F.tower.history n).toHistory.event e).RegularCrossing pm pp →
        ∀ (b : ((F.tower.history n).toHistory.event e).RetainedBoundaryIndex)
          (z : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow params.modelRadius),
          ‖z.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd → ((records n e).static b).window z ≠ pp := by
  obtain ⟨params, records, -, -, -, -, hcan, hlink, hrad, -, -, -⟩ :=
    exists_records_of_prepared_chain_with_radialCoordinates S F hTower q hdiag
  exact ⟨params, records, hcan, hlink, hrad, window_ne_of_regularCrossing_of_radial_records F params records hrad⟩

end DifferentialGeometry.RicciFlow.LongTime

end
