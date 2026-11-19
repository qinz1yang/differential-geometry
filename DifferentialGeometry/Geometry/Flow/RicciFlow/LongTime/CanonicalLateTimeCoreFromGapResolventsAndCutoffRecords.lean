module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalCurvatureRadiusGapFromRecentCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OuterTwoLevelTimeEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StandardCapWindowWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StandardCenterSelectionCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverCrossingResidualWithRecentCutoffSupply
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThetaTail
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.JointPrefixCoarseConstantsClosedTargetNoncollapsed
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateRecordScaleSeparation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalWindowSupply
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GuardedFreshFootprint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RestrictedRecordKappaLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventKappaLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalKappaFromDriver
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffRecordCapWindowAvoidance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ParameterCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SelectorCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallDeltaRecords
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaTimeConstantSelection

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section
open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
open Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6FineEta_pos epsW)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower capWindowRadius FineOf BudgetCertificate SameConstructionRetentionSupplyPlus chainDiagonal firstClosedTermCeiling secondClosedTermCeiling retainedFirstParameter retainedSecondParameter retainedTimeCeiling p6Bad retainedTransitionMargin)

namespace ObservedHistory
open DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.RicciFlow.LongTime (p6Coarse one_le_p6Coarse p6CoarseC_le_p6Coarse)

structure CanonicalCutoffConfiguration (P : OrientedThreeStage.{u}) (g : P.Metric) where
  F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g
  q : CutoffParameters
  records : CutoffRecords F q
  ε : ℝ
  C1 : ℝ
  C2 : ℝ
  Ctime : ℝ≥0
  T₀ : ℕ → ℝ
  Qt : ℕ → ℝ

def CanonicalCutoffConfiguration.ofEngine {P : OrientedThreeStage.{u}} {g : P.Metric} (Γ : ClosedBirthConstants)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (records : CutoffRecords F q)
    (T₀ : ℕ → ℝ) : CanonicalCutoffConfiguration P g where
  F := F
  q := q
  records := records
  ε := Γ.epsilon
  C1 := firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ
  C2 := secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ
  Ctime := retainedTimeCeiling.{u} Γ
  T₀ := T₀
  Qt := fun _ => (0 : ℝ)

theorem CanonicalCutoffConfiguration.ofEngine_spec {P : OrientedThreeStage.{u}} {g : P.Metric}
    (Γ : ClosedBirthConstants) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : CutoffRecords F q) (T₀ : ℕ → ℝ) :
    (CanonicalCutoffConfiguration.ofEngine Γ F q records T₀).F = F ∧
      (CanonicalCutoffConfiguration.ofEngine Γ F q records T₀).q = q ∧
      (CanonicalCutoffConfiguration.ofEngine Γ F q records T₀).ε = Γ.epsilon ∧
      (CanonicalCutoffConfiguration.ofEngine Γ F q records T₀).C1 = firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ ∧
      (CanonicalCutoffConfiguration.ofEngine Γ F q records T₀).C2 = secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ ∧
      (CanonicalCutoffConfiguration.ofEngine Γ F q records T₀).Ctime = retainedTimeCeiling.{u} Γ ∧
      (CanonicalCutoffConfiguration.ofEngine Γ F q records T₀).T₀ = T₀ ∧
      (CanonicalCutoffConfiguration.ofEngine Γ F q records T₀).Qt = fun _ => (0 : ℝ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
