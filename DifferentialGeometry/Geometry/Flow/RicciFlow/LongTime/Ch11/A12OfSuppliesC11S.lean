import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.SurgerySuppliesC11S
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateCutGeometry

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

def curvatureShift_C11S {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {q : CutoffParameters}
    (records : CutoffRecords_C11S F q) : ℝ :=
  (curvatureLower_of_records_C11S F records).choose

def profileOfSupplies_C11S {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : CutoffRecords_C11S F q) (eps C1 C2 : ℝ) (κ : ℝ → ℝ) (α : ℝ → ℝ → ℝ)
    (hrad : RadiusAntitoneSupply_C11S q) (hwin : CanonicalWindowsSupply_C11S records)
    (hconst : CanonicalConstantsSupply_C11S eps C1 C2)
    (hcan : CanonicalSupply_C11S F q.neckRadius eps C1 C2)
    (hnc : NoncollapseSupply_C11S F κ eps)
    (hacc : LargerBallAccuracySupply_C11S q.delta α)
    (hLB : LargerBallScalarLargeSupply_C11S F q.delta α)
    (hrcs : RecentCutoffSupply_C11S records) :
    AnalyticSurgeryProfile F q.delta where
  parameters := q
  accuracy_eq := rfl
  records := records
  canonical_windows := hwin
  radius_antitone := hrad
  epsilon := eps
  epsilon_pos := hconst.1
  epsilon_small := hconst.2.1
  C1 := C1
  C2 := C2
  C1_ge_one := hconst.2.2.1
  C2_ge_one := hconst.2.2.2
  canonical := hcan
  kappa := κ
  kappa_pos := hnc.1
  kappa_antitone := hnc.2.1
  noncollapsed := hnc.2.2
  scalarShift := curvatureShift_C11S F records / 2
  scalarShift_pos := half_pos (curvatureLower_of_records_C11S F records).choose_spec.1
  scalar_lower := fun t ht x =>
    ((curvatureLower_of_records_C11S F records).choose_spec.2 t ht x).2
  pinchingShift := curvatureShift_C11S F records
  pinchingShift_pos := (curvatureLower_of_records_C11S F records).choose_spec.1
  pinching := fun t ht x =>
    ((curvatureLower_of_records_C11S F records).choose_spec.2 t ht x).1
  largerBallAccuracy := α
  largerBallAccuracy_pos := hacc.1
  largerBallAccuracy_antitone_time := hacc.2.1
  largerBallAccuracy_antitone_radius := hacc.2.2.1
  diagonal_smallness := hacc.2.2.2
  larger_ball_scalar_control := largerBallScalar_of_large_C11S hLB
  recent_cutoff_smallness := hrcs

theorem exists_surgery_with_decaying_accuracy_of_data_C11S {P : OrientedThreeStage.{u}}
    {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : CutoffRecords_C11S F q) (eps C1 C2 : ℝ) (κ : ℝ → ℝ) (α : ℝ → ℝ → ℝ)
    (hδ : AccuracyDecaySupply_C11S q.delta)
    (hrad : RadiusAntitoneSupply_C11S q) (hwin : CanonicalWindowsSupply_C11S records)
    (hconst : CanonicalConstantsSupply_C11S eps C1 C2)
    (hcan : CanonicalSupply_C11S F q.neckRadius eps C1 C2)
    (hnc : NoncollapseSupply_C11S F κ eps)
    (hacc : LargerBallAccuracySupply_C11S q.delta α)
    (hLB : LargerBallScalarLargeSupply_C11S F q.delta α)
    (hrcs : RecentCutoffSupply_C11S records) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ :=
  ⟨q.delta, F, hδ.1, hδ.2,
    ⟨profileOfSupplies_C11S F q records eps C1 C2 κ α hrad hwin hconst hcan hnc hacc hLB hrcs⟩⟩

theorem exists_surgery_with_decaying_accuracy_of_supplies_C11S
    (P : OrientedThreeStage.{u}) (g : P.Metric) (h : SurgerySupplies_C11S P g) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ := by
  obtain ⟨F, q, records, eps, C1, C2, κ, α, hδ, hrad, hwin, hconst, hcan, hnc, hacc, hLB,
    hrcs⟩ := h
  exact exists_surgery_with_decaying_accuracy_of_data_C11S F q records eps C1 C2 κ α hδ hrad
    hwin hconst hcan hnc hacc hLB hrcs

theorem commonNeckAccuracy_of_supplies_C11S (P : OrientedThreeStage.{u}) (g : P.Metric)
    (h : SurgerySupplies_C11S P g) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧ hasCommonNeckAccuracy F δ := by
  obtain ⟨δ, F, -, hdec, ⟨Hp⟩⟩ := exists_surgery_with_decaying_accuracy_of_supplies_C11S P g h
  exact ⟨δ, F, hdec, Hp.commonNeckAccuracy⟩

theorem hrc_of_decay_C11S {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) :
    ∃ Trc : ℝ, ∀ n (i : Fin (F.tower.history n).eventCount),
      Trc ≤ (F.tower.history n).toHistory.time i.succ →
      Hp.parameters.recenterConstant *
        Hp.parameters.delta ((F.tower.history n).toHistory.time i.succ) ≤ 1 / 2 := by
  have hrc := Hp.parameters.recenterConstant_ge_four
  obtain ⟨B, hB⟩ := hdec (1 / (2 * Hp.parameters.recenterConstant))
    (div_pos one_pos (by linarith))
  refine ⟨B + 1, fun n i hi => ?_⟩
  rw [Hp.accuracy_eq]
  have hδ := hB _ (by linarith)
  calc Hp.parameters.recenterConstant * δ ((F.tower.history n).toHistory.time i.succ)
      ≤ Hp.parameters.recenterConstant * (1 / (2 * Hp.parameters.recenterConstant)) :=
        mul_le_mul_of_nonneg_left hδ.le (by linarith)
    _ = 1 / 2 := by field_simp

end DifferentialGeometry.RicciFlow.LongTime
