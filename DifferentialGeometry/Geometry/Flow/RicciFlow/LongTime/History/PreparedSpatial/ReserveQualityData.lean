module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialStatePort

@[expose] public section


set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
universe u

def _root_.DifferentialGeometry.RicciFlow.LongTime.History.ClosedBirthPreparedClass.HasReserveQuality
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {B : ℝ}
    (prepared : ClosedBirthPreparedClass pBase C P g B)
    (Dstar εReserve : ℝ) : Prop :=
  Dstar ≤ prepared.parameters.modelRadius ∧
  prepared.parameters.modelAccuracy ≤ εReserve ∧
  2 ≤ prepared.parameters.modelOrder ∧
  32 * prepared.Qall * prepared.radiusBound ^ 2 ≤ 1

private theorem reserve_quality_of_same_prepared_class
    {pBase : CutoffParameters} {C : Surgery.ClosedBirthConstants}
    {Dstar εReserve : ℝ}
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {g' : Q.Metric} {B B' : ℝ}
    {K : ClosedBirthPreparedClass pBase C P g B}
    {K' : ClosedBirthPreparedClass pBase C Q g' B'}
    (hP : P = Q) (hg : HEq g g') (hB : B = B') (hK : HEq K K')
    (h : K.HasReserveQuality Dstar εReserve) : K'.HasReserveQuality Dstar εReserve := by
  cases hP
  cases (eq_of_heq hg)
  cases hB
  cases (eq_of_heq hK)
  exact h

end DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial
