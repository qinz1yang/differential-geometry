import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GapTopFwd
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_late_linked_records_supply_of_same_construction_retention_supply {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    {T : BlockTower pB Γ P g Cdist cMax Dstar εReserve}
    (hS : SameConstructionRetentionSupplyPlus T) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower ∧
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) ∧
      (q.fixed = pB.fixed ∧ q.modelRadius = pB.modelRadius ∧
        q.modelOrder = pB.modelOrder ∧ q.modelAccuracy = pB.modelAccuracy ∧
        q.recenterConstant = pB.recenterConstant) ∧
      LateLinkedRecordsSupply F q := by
  obtain ⟨F₀, q₀, -, -, ⟨h1, h2, h3⟩, -, -, -, ⟨-, -, -, h4⟩, -⟩ := hS
  exact ⟨F₀, q₀, h1, h2, h3, h4⟩

end DifferentialGeometry.RicciFlow.LongTime
