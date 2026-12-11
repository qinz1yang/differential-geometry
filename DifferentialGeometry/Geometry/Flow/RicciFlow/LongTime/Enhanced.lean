module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfSupplies
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileFull
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Parameters

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def enhancedSurgeryExistence (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
    AntitoneOn δ (Ici 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
    hasEnhancedAdmissibility F δ

def enhancedSurgeryExistenceStatement.{v} : Prop :=
  ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{v}) (g : P.Metric), enhancedSurgeryExistence P g

theorem exists_surgery_with_decaying_accuracy_of_enhanced {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g : P.Metric} (h : enhancedSurgeryExistence P g) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ :=
  let ⟨δ, F, ha, hd, hE⟩ := h
  ⟨δ, F, ha, hd, hasAnalyticAdmissibility_of_enhanced hE⟩

theorem a12_of_a12Enhanced (h : enhancedSurgeryExistenceStatement.{u})
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ :=
  exists_surgery_with_decaying_accuracy_of_enhanced (h P g)

theorem commonNeckAccuracy_of_enhanced {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (h : enhancedSurgeryExistence P g) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧ hasCommonNeckAccuracy F δ := by
  obtain ⟨δ, F, -, hdec, ⟨E⟩⟩ := h
  exact ⟨δ, F, hdec, E.toAnalyticSurgeryProfile.commonNeckAccuracy⟩

section Binders

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem EnhancedSurgeryProfile.hrc (E : EnhancedSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) :
    ∃ Trc : ℝ, ∀ n (i : Fin (F.tower.history n).eventCount),
      Trc ≤ (F.tower.history n).toHistory.time i.succ →
      E.toAnalyticSurgeryProfile.parameters.recenterConstant *
        E.toAnalyticSurgeryProfile.parameters.delta
          ((F.tower.history n).toHistory.time i.succ) ≤ 1 / 2 :=
  hrc_of_decay E.toAnalyticSurgeryProfile hdec

theorem a13ProfileBinders_of_enhanced (h : hasEnhancedAdmissibility F δ) :
    hasAnalyticAdmissibility F δ ∧
      ∃ Hp : AnalyticSurgeryProfile F δ, linkedWindows Hp ∧
        ∃ Ctime : ℝ≥0, profileTimeDerivativeSupply Hp Ctime ∧ profileCollarWindowSupply Hp ∧ profileConeEpsilonSupply Hp ∧ profileLargerBallCanonicalLateSupply Hp := by
  obtain ⟨E⟩ := h
  exact ⟨⟨E.toAnalyticSurgeryProfile⟩, E.toAnalyticSurgeryProfile, E.linked_windows, E.Ctime,
    E.time_derivative, E.collar_window, E.epsilon_cone, E.larger_ball_canonical⟩

theorem exists_late_canonical_supplies_of_enhanced (h : hasEnhancedAdmissibility F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) :
    ∃ Hp : AnalyticSurgeryProfile F δ,
      profileLateLinkedRecordsSupply Hp ∧ profileStrongCanonicalSupply Hp ∧ CompatibleUpgradedCapRecords Hp ∧
      hasModelConstraints Hp εProf.{u} ∧ hasFrontierCollar Hp ∧
      (∀ n (i : Fin (F.tower.history n).eventCount)
        (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
        ((Hp.records n i).static b).neck.scale / 2 ≤
          metricScalarAt ((Hp.records n i).static b).witness.metric
            (((Hp.records n i).static b).witness.cap z)) ∧
      ∃ Trc : ℝ, ∀ n (i : Fin (F.tower.history n).eventCount),
        Trc ≤ (F.tower.history n).toHistory.time i.succ →
        Hp.parameters.recenterConstant *
          Hp.parameters.delta ((F.tower.history n).toHistory.time i.succ) ≤ 1 / 2 := by
  obtain ⟨E⟩ := h
  exact ⟨E.toAnalyticSurgeryProfile, E.late_linked_records, E.strong_canonical,
    E.compatible_cap_records, E.model_constraints, E.frontier_collar, E.hscale, E.hrc hdec⟩

end Binders

def enhancedFullEventualDerivativeBoundsStatement.{v} : Prop :=
  ∀ {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{v}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ),
    lateDerivativeOrder ≤ K → ∀ (δ : ℝ → ℝ), hasEnhancedAdmissibilityFull F δ →
    (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) →
    ∀ (slices : ℕ → RegularSlice F.observation),
      (∀ j : ℕ, (j : ℝ) < (slices j).time) →
      (∀ j : ℕ, Nonempty (slices j).stage.Carrier) →
      ∀ L : LateCutFamily F K slices, L.hasEventualDerivativeBounds

end DifferentialGeometry.RicciFlow.LongTime
