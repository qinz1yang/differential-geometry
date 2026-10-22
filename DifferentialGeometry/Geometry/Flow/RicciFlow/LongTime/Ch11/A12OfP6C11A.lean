import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12OfSuppliesC11S
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.SuppliesOfAstraC11A

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter
open scoped Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_surgery_with_decaying_accuracy_of_P6_data_flex_C11A
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
    (records : CutoffRecords_C11S F q) (ε C1 C2 : ℝ)
    (hconst : CanonicalConstantsSupply_C11S ε C1 C2)
    (hκ : ∀ t : ℝ, 0 < κ t) (hκanti : Antitone κ)
    (hδanti : AntitoneOn q.delta (Ici 0)) (hρanti : AntitoneOn q.neckRadius (Ici 0))
    (hcan : HistoryCanonicalSupply_C11S F q.neckRadius ε C1 C2)
    (hwin : ∀ n i b, ((records n i).static b).hasCanonicalWindow)
    (hnc : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
      (F.tower.history n).NoncollapsedBefore (κ t) ε t)
    (hδlim : Tendsto q.delta atTop (𝓝 0))
    (hrecent : RecentCutoffSupply_C11S records)
    (α : ℝ → ℝ → ℝ) (hacc : LargerBallAccuracySupply_C11S q.delta α)
    (hP6 : LargerBallScalarLargeSupply_C11S F q.delta α) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ :=
  exists_surgery_with_decaying_accuracy_of_data_C11S F q records ε C1 C2 κ α
    (supply1_of_astra_C11A q hδanti hδlim) (supply2_of_astra_C11A q hρanti)
    (supply3_of_astra_C11A records hwin) hconst (supply5_of_astra_C11A F q ε C1 C2 hcan)
    (supply6_of_astra_C11A F κ ε hκ hκanti hnc) hacc hP6
    (supply9_of_astra_C11A records hrecent)

theorem exists_surgery_with_decaying_accuracy_of_P6_data_C11A
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
    (records : CutoffRecords_C11S F q) (ε C1 C2 : ℝ)
    (hconst : CanonicalConstantsSupply_C11S ε C1 C2)
    (hκ : ∀ t : ℝ, 0 < κ t) (hκanti : Antitone κ)
    (hδanti : AntitoneOn q.delta (Ici 0)) (hρanti : AntitoneOn q.neckRadius (Ici 0))
    (hcan : HistoryCanonicalSupply_C11S F q.neckRadius ε C1 C2)
    (hwin : ∀ n i b, ((records n i).static b).hasCanonicalWindow)
    (hnc : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
      (F.tower.history n).NoncollapsedBefore (κ t) ε t)
    (hδlim : Tendsto q.delta atTop (𝓝 0))
    (hrecent : RecentCutoffSupply_C11S records)
    (hP6 : LargerBallScalarLargeSupply_C11S F q.delta (diagonalAccuracy_C11S q.delta)) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ :=
  exists_surgery_with_decaying_accuracy_of_P6_data_flex_C11A F q κ records ε C1 C2 hconst
    hκ hκanti hδanti hρanti hcan hwin hnc hδlim hrecent _ (supply7_of_astra_C11A q hδanti) hP6

theorem exists_surgery_with_decaying_accuracy_of_P6_C11A
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (hflow : ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
      (records : CutoffRecords_C11S F q) (ε C1 C2 : ℝ),
      CanonicalConstantsSupply_C11S ε C1 C2 ∧ (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
      AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
      HistoryCanonicalSupply_C11S F q.neckRadius ε C1 C2 ∧
      (∀ n i b, ((records n i).static b).hasCanonicalWindow) ∧
      (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
        (F.tower.history n).NoncollapsedBefore (κ t) ε t) ∧
      Tendsto q.delta atTop (𝓝 0) ∧ RecentCutoffSupply_C11S records ∧
      LargerBallScalarLargeSupply_C11S F q.delta (diagonalAccuracy_C11S q.delta)) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ := by
  obtain ⟨F, q, κ, records, ε, C1, C2, hconst, hκ, hκanti, hδanti, hρanti, hcan, hwin, hnc,
    hδlim, hrecent, hP6⟩ := hflow
  exact exists_surgery_with_decaying_accuracy_of_P6_data_C11A F q κ records ε C1 C2 hconst
    hκ hκanti hδanti hρanti hcan hwin hnc hδlim hrecent hP6

theorem surgerySupplies_of_P6_C11A (P : OrientedThreeStage.{u}) (g : P.Metric)
    (hflow : ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
      (records : CutoffRecords_C11S F q) (ε C1 C2 : ℝ),
      CanonicalConstantsSupply_C11S ε C1 C2 ∧ (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
      AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
      HistoryCanonicalSupply_C11S F q.neckRadius ε C1 C2 ∧
      (∀ n i b, ((records n i).static b).hasCanonicalWindow) ∧
      (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
        (F.tower.history n).NoncollapsedBefore (κ t) ε t) ∧
      Tendsto q.delta atTop (𝓝 0) ∧ RecentCutoffSupply_C11S records ∧
      LargerBallScalarLargeSupply_C11S F q.delta (diagonalAccuracy_C11S q.delta)) :
    SurgerySupplies_C11S P g := by
  obtain ⟨F, q, κ, records, ε, C1, C2, hconst, hκ, hκanti, hδanti, hρanti, hcan, hwin, hnc,
    hδlim, hrecent, hP6⟩ := hflow
  exact surgerySupplies_of_astra_C11A F q κ records ε C1 C2 hconst hκ hκanti hδanti hρanti
    hcan hwin hnc hδlim hrecent hP6

end DifferentialGeometry.RicciFlow.LongTime
