module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.PreparedChainRecords
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelConstants

public section


set_option autoImplicit false

noncomputable section

universe u

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6FineEta_pos epsW)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower capWindowRadius FineOf BudgetCertificate SameConstructionRetentionSupplyPlus chainDiagonal)


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime.History (PreparedSpatialChain)

theorem hinit_slot (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (εP6 : ClosedBirthConstants → ClosedBirthConstants → ℝ) :
      ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, LongTime.FineOf.{u} Γf Γ →
      Γ.epsilon ≤ LongTime.εStrong.{u} → Γ.epsilon ≤ LongTime.epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve),
      (∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      LongTime.SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → LongTime.capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ n, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ x,
        Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
          -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x :=
  fun _ _ _ _ _ _ _ _ F _ _ _ _ _ _ => by
    obtain ⟨a, ha, h⟩ := LongTime.exists_initial_hamilton_ivey_region_and_scalar_lower_bound_tower F
    exact fun n => ⟨a, ha, fun x => h n x⟩

theorem hrecT_slot (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (εP6 : ClosedBirthConstants → ClosedBirthConstants → ℝ) :
      ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, LongTime.FineOf.{u} Γf Γ →
      Γ.epsilon ≤ LongTime.εStrong.{u} → Γ.epsilon ≤ LongTime.epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve),
      (∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      LongTime.SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → LongTime.capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ n, ∃ pF : Surgery.Topology.CutoffParameters,
        Nonempty (∀ i, Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i pF) :=
  fun _ _ _ _ _ T _ _ F q hF hq _ _ _ => by
    obtain ⟨params, records, -⟩ :=
      DifferentialGeometry.RicciFlow.LongTime.exists_records_of_prepared_chain T.toChain F hF q hq
    exact fun n => ⟨params, ⟨records n⟩⟩



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
