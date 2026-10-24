import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgerySupplies
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter
open scoped Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem supply1_of_astra (q : CutoffParameters)
    (hδanti : AntitoneOn q.delta (Ici 0)) (hδlim : Tendsto q.delta atTop (𝓝 0)) :
    AccuracyDecaySupply q.delta :=
  accuracyDecaySupply_of_tendsto hδanti hδlim

theorem supply2_of_astra (q : CutoffParameters)
    (hρanti : AntitoneOn q.neckRadius (Ici 0)) : RadiusAntitoneSupply q :=
  hρanti

theorem supply3_of_astra {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : CutoffRecords F q)
    (hwin : ∀ n i b, ((records n i).static b).hasCanonicalWindow) :
    CanonicalWindowsSupply records :=
  hwin

theorem supply4_of_astra {ε C1s C2s Cbirth : ℝ} (Cgrad : ℝ)
    (hε : 0 < ε) (hεsmall : ε < 1 / 100) (hC1s : 1 ≤ C1s) (hC2s : 1 ≤ C2s) :
    CanonicalConstantsSupply ε (max C1s Cbirth) (max C2s (max Cbirth Cgrad)) :=
  ⟨hε, hεsmall, hC1s.trans (le_max_left _ _), hC2s.trans (le_max_left _ _)⟩

theorem supply5_of_astra {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (ε C1 C2 : ℝ)
    (hcan : HistoryCanonicalSupply F q.neckRadius ε C1 C2) :
    CanonicalSupply F q.neckRadius ε C1 C2 :=
  canonicalSupply_of_history F q.neckRadius ε C1 C2 hcan

theorem supply6_of_astra {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (κ : ℝ → ℝ) (ε : ℝ)
    (hκ : ∀ t : ℝ, 0 < κ t) (hκanti : Antitone κ)
    (hnc : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
      (F.tower.history n).NoncollapsedBefore (κ t) ε t) :
    NoncollapseSupply F κ ε := by
  refine ⟨fun t _ => hκ t, fun s _ t _ hst => hκanti hst, fun n => ?_⟩
  exact hnc n (n : ℝ) ⟨Nat.cast_nonneg n, le_rfl⟩

theorem supply7_of_astra (q : CutoffParameters) (hδanti : AntitoneOn q.delta (Ici 0)) :
    LargerBallAccuracySupply q.delta (diagonalAccuracy q.delta) :=
  largerBallAccuracySupply_diagonal q hδanti

theorem supply9_of_astra {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : CutoffRecords F q)
    (hrecent : ∀ η : ℝ, 0 < η → ∃ T : ℝ, 0 < T ∧
      ∀ t : ℝ, T ≤ t → ∀ n : ℕ,
      ∀ i : Fin (F.tower.history n).eventCount,
        (F.tower.history n).time i.succ ∈ Icc (t / 2) t →
        ∀ h, (records n i).nominalRadius h ≤ η * q.neckRadius t) :
    RecentCutoffSupply records :=
  hrecent

theorem supplies_of_astra {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
    (records : CutoffRecords F q) (ε C1 C2 : ℝ)
    (hconst : CanonicalConstantsSupply ε C1 C2)
    (hκ : ∀ t : ℝ, 0 < κ t) (hκanti : Antitone κ)
    (hδanti : AntitoneOn q.delta (Ici 0)) (hρanti : AntitoneOn q.neckRadius (Ici 0))
    (hcan : HistoryCanonicalSupply F q.neckRadius ε C1 C2)
    (hwin : ∀ n i b, ((records n i).static b).hasCanonicalWindow)
    (hnc : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
      (F.tower.history n).NoncollapsedBefore (κ t) ε t)
    (hδlim : Tendsto q.delta atTop (𝓝 0))
    (hrecent : RecentCutoffSupply records) :
    AccuracyDecaySupply q.delta ∧ RadiusAntitoneSupply q ∧
      CanonicalWindowsSupply records ∧ CanonicalConstantsSupply ε C1 C2 ∧
      CanonicalSupply F q.neckRadius ε C1 C2 ∧ NoncollapseSupply F κ ε ∧
      LargerBallAccuracySupply q.delta (diagonalAccuracy q.delta) ∧
      RecentCutoffSupply records :=
  ⟨supply1_of_astra q hδanti hδlim, supply2_of_astra q hρanti,
    supply3_of_astra records hwin, hconst,
    supply5_of_astra F q ε C1 C2 hcan, supply6_of_astra F κ ε hκ hκanti hnc,
    supply7_of_astra q hδanti, supply9_of_astra records hrecent⟩

theorem surgerySupplies_of_astra {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
    (records : CutoffRecords F q) (ε C1 C2 : ℝ)
    (hconst : CanonicalConstantsSupply ε C1 C2)
    (hκ : ∀ t : ℝ, 0 < κ t) (hκanti : Antitone κ)
    (hδanti : AntitoneOn q.delta (Ici 0)) (hρanti : AntitoneOn q.neckRadius (Ici 0))
    (hcan : HistoryCanonicalSupply F q.neckRadius ε C1 C2)
    (hwin : ∀ n i b, ((records n i).static b).hasCanonicalWindow)
    (hnc : ∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
      (F.tower.history n).NoncollapsedBefore (κ t) ε t)
    (hδlim : Tendsto q.delta atTop (𝓝 0))
    (hrecent : RecentCutoffSupply records)
    (hLB : LargerBallScalarLargeSupply F q.delta (diagonalAccuracy q.delta)) :
    SurgerySupplies P g := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h9⟩ := supplies_of_astra F q κ records ε C1 C2
    hconst hκ hκanti hδanti hρanti hcan hwin hnc hδlim hrecent
  exact ⟨F, q, records, ε, C1, C2, κ, diagonalAccuracy q.delta,
    h1, h2, h3, h4, h5, h6, h7, hLB, h9⟩

end DifferentialGeometry.RicciFlow.LongTime
