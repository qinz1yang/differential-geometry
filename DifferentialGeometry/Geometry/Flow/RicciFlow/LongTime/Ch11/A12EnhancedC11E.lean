import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12OfSuppliesC11S
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedProfileFullC11F
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Parameters

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def A12EnhancedConclusion_C11E (P : OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
    AntitoneOn δ (Ici 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
    hasEnhancedAdmissibility_C11E F δ

def A12EnhancedStatement_C11E.{v} : Prop :=
  ∀ (P : OrientedThreeStage.{v}) (g : P.Metric), A12EnhancedConclusion_C11E P g

theorem exists_surgery_with_decaying_accuracy_of_enhanced_C11E {P : OrientedThreeStage.{u}}
    {g : P.Metric} (h : A12EnhancedConclusion_C11E P g) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ :=
  let ⟨δ, F, ha, hd, hE⟩ := h
  ⟨δ, F, ha, hd, hasAnalyticAdmissibility_of_enhanced_C11E hE⟩

theorem a12_of_a12Enhanced_C11E (h : A12EnhancedStatement_C11E.{u})
    (P : OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ :=
  exists_surgery_with_decaying_accuracy_of_enhanced_C11E (h P g)

theorem commonNeckAccuracy_of_enhanced_C11E {P : OrientedThreeStage.{u}} {g : P.Metric}
    (h : A12EnhancedConclusion_C11E P g) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧ hasCommonNeckAccuracy F δ := by
  obtain ⟨δ, F, -, hdec, ⟨E⟩⟩ := h
  exact ⟨δ, F, hdec, E.toAnalyticSurgeryProfile.commonNeckAccuracy⟩

section Binders

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

theorem EnhancedSurgeryProfile_C11E.hrc (E : EnhancedSurgeryProfile_C11E F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) :
    ∃ Trc : ℝ, ∀ n (i : Fin (F.tower.history n).eventCount),
      Trc ≤ (F.tower.history n).toHistory.time i.succ →
      E.toAnalyticSurgeryProfile.parameters.recenterConstant *
        E.toAnalyticSurgeryProfile.parameters.delta
          ((F.tower.history n).toHistory.time i.succ) ≤ 1 / 2 :=
  hrc_of_decay_C11S E.toAnalyticSurgeryProfile hdec

theorem a13ProfileBinders_of_enhanced_C11E (h : hasEnhancedAdmissibility_C11E F δ) :
    hasAnalyticAdmissibility F δ ∧
      ∃ Hp : AnalyticSurgeryProfile F δ, P1_C11E Hp ∧
        ∃ Ctime : ℝ≥0, P2_C11E Hp Ctime ∧ P3_C11E Hp ∧ P4_C11E Hp ∧ P6_C11E Hp := by
  obtain ⟨E⟩ := h
  exact ⟨⟨E.toAnalyticSurgeryProfile⟩, E.toAnalyticSurgeryProfile, E.linked_windows, E.Ctime,
    E.time_derivative, E.collar_window, E.epsilon_cone, E.larger_ball_canonical⟩

theorem ch12SupplyBinders_of_enhanced_C11E (h : hasEnhancedAdmissibility_C11E F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) :
    ∃ Hp : AnalyticSurgeryProfile F δ,
      P5Linked_C11E Hp ∧ StrongCanonicalSupply_C11E Hp ∧ CompatibleUpgradedCapRecords_C11E Hp ∧
      hprof_C11E Hp εProf_C11E.{u} ∧ RFCa_C11E Hp ∧
      (∀ n (i : Fin (F.tower.history n).eventCount)
        (b : ((F.tower.history n).toHistory.event i).RetainedBoundaryIndex) (z : ThreeBall),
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

def A13EnhancedStatement_C11E.{v} : Prop :=
  ∀ {P : OrientedThreeStage.{v}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (K : ℕ),
    lateDerivativeOrder ≤ K → ∀ (δ : ℝ → ℝ), hasEnhancedAdmissibilityFull_C11F F δ →
    (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) →
    ∀ (slices : ℕ → RegularSlice F.observation),
      (∀ j : ℕ, (j : ℝ) < (slices j).time) →
      (∀ j : ℕ, Nonempty (slices j).stage.Carrier) →
      ∀ L : LateCutFamily F K slices, L.hasEventualDerivativeBounds

end DifferentialGeometry.RicciFlow.LongTime
