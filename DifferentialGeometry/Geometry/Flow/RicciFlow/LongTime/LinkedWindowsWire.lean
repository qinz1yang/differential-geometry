module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LinkedWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.SurgeryDecayPort
public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.LinkedCanonicalWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.WindowComparisonGeometry

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hlink_of_narrowTuple {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : ∀ n (i : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory i q)
    (hTower : F.tower = S.tower)
    (hstatic : q.fixed = pBase.fixed ∧ q.modelRadius = pBase.modelRadius ∧
      q.modelOrder = pBase.modelOrder ∧ q.modelAccuracy = pBase.modelAccuracy ∧
      q.recenterConstant = pBase.recenterConstant)
    (hbridge : ∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount)
      (j : Fin (S.observation n).history.eventCount), i.val = j.val →
        HEq (records n i).nominalRadius ((S.observation n).records j).nominalRadius ∧
        HEq (records n i).delta ((S.observation n).records j).delta ∧
        HEq (records n i).order ((S.observation n).records j).order ∧
        HEq (records n i).neck ((S.observation n).records j).neck ∧
        HEq (records n i).static ((S.observation n).records j).static) :
    ∀ n (i : Fin (F.tower.history n).eventCount)
      (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex),
      ((records n i).static b).hasLinkedCanonicalWindow := by
  rcases F with ⟨K, hcontrol⟩
  change K = S.tower at hTower
  subst hTower
  intro n i
  have hs := (S.observation n).static_eq
  exact EventData.MetricCutCapEvent.PresentedStaticCap.hasLinkedCanonicalWindow_of_family_heq
    rfl rfl rfl rfl HEq.rfl (hstatic.1.trans hs.1.symm) (hstatic.2.1.trans hs.2.1.symm)
    (hstatic.2.2.1.trans hs.2.2.1.symm) (hstatic.2.2.2.1.trans hs.2.2.2.1.symm)
    ((S.observation n).records i).static (records n i).static (hbridge n i i rfl).2.2.2.2
    ((S.observation n).linked i)

theorem linkedWindowsSupply_of_chain {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : ∀ n (i : Fin (F.tower.history n).eventCount),
      GeometricCutoffRecord (F.tower.history n).toHistory i q)
    (hTower : F.tower = S.tower)
    (hstatic : q.fixed = pBase.fixed ∧ q.modelRadius = pBase.modelRadius ∧
      q.modelOrder = pBase.modelOrder ∧ q.modelAccuracy = pBase.modelAccuracy ∧
      q.recenterConstant = pBase.recenterConstant)
    (hbridge : ∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount)
      (j : Fin (S.observation n).history.eventCount), i.val = j.val →
        HEq (records n i).nominalRadius ((S.observation n).records j).nominalRadius ∧
        HEq (records n i).delta ((S.observation n).records j).delta ∧
        HEq (records n i).order ((S.observation n).records j).order ∧
        HEq (records n i).neck ((S.observation n).records j).neck ∧
        HEq (records n i).static ((S.observation n).records j).static) :
    LinkedWindowsSupply records :=
  linkedWindowsSupply_of_hlink records
    (hlink_of_narrowTuple S F q records hTower hstatic hbridge)

theorem lateLinkedHlink_of_chain {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g) {εcut Dcut : ℕ → ℝ} {mcut : ℕ → ℕ}
    (W : ∀ n, DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial.PreparedSpatialStepRetention (S.state n) (S.state (n + 1))
      (S.accuracy n) (1 / ((n : ℝ) + 2)) (εcut n) (Dcut n) (mcut n)) :
    ∃ k₁ : ℕ, ∀ k, k₁ ≤ k → ∀ (i : Fin (S.state (k + 1)).native.eventCount) b,
      linkedCanonicalWindow (((W k).fineRecords i).static b) :=
  lateLinkedHlink_of_fineLinked S W fun k i b => (W k).fineLinked i b

theorem narrowTuple_with_linkedWindows {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
      (records : ∀ n (i : Fin (F.tower.history n).eventCount),
        GeometricCutoffRecord (F.tower.history n).toHistory i q),
      F.tower = S.tower ∧ (∀ n i b, ((records n i).static b).hasCanonicalWindow) ∧
      LinkedWindowsSupply records := by
  obtain ⟨F, q, κ, records, hTower, hstatic, hκ, hκanti, hδanti, hρanti, hpref, hbridge, hcan,
    hwin, hnc, -, hδlim, hrecent⟩ := S.exists_surgery_with_spatial_control_and_decay
  exact ⟨F, q, records, hTower, hwin,
    linkedWindowsSupply_of_chain S F q records hTower hstatic hbridge⟩

end DifferentialGeometry.RicciFlow.LongTime
