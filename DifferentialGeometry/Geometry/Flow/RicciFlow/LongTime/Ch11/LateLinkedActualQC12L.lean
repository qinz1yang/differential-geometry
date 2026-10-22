import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6CeilOfOuterSupplyP6HC2

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hS14_at_q0_of_scrsPlus_C12L {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    {T : BlockTower_C11W pB Γ P g Cdist cMax Dstar εReserve}
    (hS : SameConstructionRetentionSupplyPlus_C11GT6 T) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower ∧
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t) ∧
      (q.fixed = pB.fixed ∧ q.modelRadius = pB.modelRadius ∧
        q.modelOrder = pB.modelOrder ∧ q.modelAccuracy = pB.modelAccuracy ∧
        q.recenterConstant = pB.recenterConstant) ∧
      LateLinkedRecordsSupply_C11E F q := by
  obtain ⟨F₀, q₀, -, -, ⟨h1, h2, h3⟩, -, -, -, ⟨-, -, -, h4⟩, -⟩ := hS
  exact ⟨F₀, q₀, h1, h2, h3, h4⟩

end DifferentialGeometry.RicciFlow.LongTime
