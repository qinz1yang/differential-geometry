import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStatePort
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialStatePort
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery
universe u

def ClosedBirthPreparedClass.HasReserveQuality
    {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {B : ℝ}
    (prepared : ClosedBirthPreparedClass pBase C P g B)
    (Dstar εReserve : ℝ) : Prop :=
  Dstar ≤ prepared.parameters.modelRadius ∧
  prepared.parameters.modelAccuracy ≤ εReserve ∧
  2 ≤ prepared.parameters.modelOrder ∧
  32 * prepared.Qall * prepared.radiusBound ^ 2 ≤ 1

private theorem reserve_quality_of_same_prepared_class
    {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {Dstar εReserve : ℝ}
    {P Q : OrientedThreeStage.{u}} {g : P.Metric} {g' : Q.Metric} {B B' : ℝ}
    {K : ClosedBirthPreparedClass pBase C P g B}
    {K' : ClosedBirthPreparedClass pBase C Q g' B'}
    (hP : P = Q) (hg : HEq g g') (hB : B = B') (hK : HEq K K')
    (h : K.HasReserveQuality Dstar εReserve) : K'.HasReserveQuality Dstar εReserve := by
  cases hP
  cases (eq_of_heq hg)
  cases hB
  cases (eq_of_heq hK)
  exact h

end DifferentialGeometry.RicciFlow.Surgery
