module

public import DifferentialGeometry.Topology.ThreeManifold.EventData.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.HistoryEventControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgerySupplies
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ClosedTermCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RetainedCoreCeilings

public section

open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime

noncomputable section

open scoped NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

structure CanonicalCutoffConfiguration (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) where
  F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g
  q : Surgery.Topology.CutoffParameters
  records : CutoffRecords F q
  ε : ℝ
  C1 : ℝ
  C2 : ℝ
  Ctime : ℝ≥0
  T₀ : ℕ → ℝ
  Qt : ℕ → ℝ

@[expose] def CanonicalCutoffConfiguration.ofEngine {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (Γ : ClosedBirthConstants)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters) (records : CutoffRecords F q)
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

theorem CanonicalCutoffConfiguration.ofEngine_spec {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (Γ : ClosedBirthConstants) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters)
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



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
