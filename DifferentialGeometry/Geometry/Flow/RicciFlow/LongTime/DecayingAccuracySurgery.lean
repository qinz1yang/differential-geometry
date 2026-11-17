module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfSupplies
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RecentCutoffSupply

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_surgery_with_decaying_accuracy_of_cutoffRecords {P : OrientedThreeStage.{u}}
    {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : CutoffRecords F q) (eps C1 C2 : ℝ) (κ : ℝ → ℝ) (α : ℝ → ℝ → ℝ)
    (hδ : AccuracyDecaySupply q.delta)
    (hrad : RadiusAntitoneSupply q) (hwin : CanonicalWindowsSupply records)
    (hconst : CanonicalConstantsSupply eps C1 C2)
    (hcan : CanonicalSupply F q.neckRadius eps C1 C2)
    (hnc : NoncollapseSupply F κ eps)
    (hacc : LargerBallAccuracySupply q.delta α)
    (hLB : LargerBallScalarLargeSupply F q.delta α)
    (Hs : ℕ → ObservedHistory.{u}) (ps : ℕ → CutoffParameters)
    (recs : ∀ m (i : Fin (Hs m).eventCount), GeometricCutoffRecord (Hs m) i (ps m))
    (r : ℕ → ℝ) (hr_pos : ∀ k, 0 < r k) (hr_succ : ∀ m, r (m + 1) ≤ r m)
    (hhor : ∀ m, (Hs m).horizon = Surgery.preparedSpatialHorizon m)
    (hpref : ∀ m, (Hs m).IsPrefixOf (Hs (m + 1)))
    (hpres : ∀ m (i : Fin (Hs m).eventCount),
      HEq (recs (m + 1) (i.castLE (DifferentialGeometry.RicciFlow.Surgery.Topology.eventCount_le_of_isPrefixOf (hpref m)))).nominalRadius
        (recs m i).nominalRadius)
    (hrecent : ∀ k (i : Fin (Hs (k + 1)).eventCount),
      (Hs k).horizon < (Hs (k + 1)).time i.succ →
      ∀ h, (recs (k + 1) i).nominalRadius h ≤ (1 / ((k : ℝ) + 2)) * r (k + 1))
    (hbefore : ∀ m t, t ≤ Surgery.PreparedSpatialChain.activation m →
      (ps (m + 1)).neckRadius t = (ps m).neckRadius t)
    (hafter : ∀ m t, Surgery.PreparedSpatialChain.activation m < t → (ps (m + 1)).neckRadius t = r (m + 1))
    (hq : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ), q.neckRadius t = (ps (n + 1)).neckRadius t)
    (hbridge : ∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount),
      ∃ j : Fin (Hs (n + 1)).eventCount,
        ((F.tower.history n).toHistory.event i).SamePresentation ((Hs (n + 1)).event j) ∧
        HEq (records n i).nominalRadius (recs (n + 1) j).nominalRadius) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ :=
  exists_surgery_with_decaying_accuracy_of_data F q records eps C1 C2 κ α hδ hrad hwin
    hconst hcan hnc hacc hLB
    (recentCutoffSupply_of_chain records Hs ps recs r hr_pos hr_succ hhor hpref hpres
      hrecent hbefore hafter hq hbridge)

theorem exists_surgery_with_decaying_accuracy_of_accuracy {P : OrientedThreeStage.{u}}
    {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : CutoffRecords F q) (eps C1 C2 : ℝ) (κ : ℝ → ℝ) (α : ℝ → ℝ → ℝ)
    (hδ : AccuracyDecaySupply q.delta)
    (hrad : RadiusAntitoneSupply q) (hwin : CanonicalWindowsSupply records)
    (hconst : CanonicalConstantsSupply eps C1 C2)
    (hcan : CanonicalSupply F q.neckRadius eps C1 C2)
    (hnc : NoncollapseSupply F κ eps)
    (hacc : LargerBallAccuracySupply q.delta α)
    (hLB : LargerBallScalarLargeSupply F q.delta α)
    (haccuracy : ∀ u : ℝ, 0 ≤ u →
      q.delta u ^ 2 * q.neckRadius u < q.neckRadius (2 * u) / (u + 1)) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ :=
  exists_surgery_with_decaying_accuracy_of_data F q records eps C1 C2 κ α hδ hrad hwin
    hconst hcan hnc hacc hLB (recentCutoffSupply_of_accuracy records hrad haccuracy)

end DifferentialGeometry.RicciFlow.LongTime
