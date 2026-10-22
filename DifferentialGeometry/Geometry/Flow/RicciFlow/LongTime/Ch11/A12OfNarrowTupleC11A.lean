import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12OfP6C11A
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.SupplyFourOfClosedBirthC11A
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialSurgeryDecayPortC11P

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter
open scoped Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

abbrev chainDiagonal_C11A {pBase : CutoffParameters} {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g) : CutoffParameters :=
  CutoffParameters.diagonal fun n => (S.observation n).parameters

theorem w1_of_preparedSpatialChain_C11A {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g) :
    ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
      (records : CutoffRecords_C11S F q) (ε C1 C2 : ℝ),
      F.tower = S.tower ∧ (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A S).delta t) ∧
      CanonicalConstantsSupply_C11S ε C1 C2 ∧ (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
      AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
      HistoryCanonicalSupply_C11S F q.neckRadius ε C1 C2 ∧
      (∀ n i b, ((records n i).static b).hasCanonicalWindow) ∧
      (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
        (F.tower.history n).NoncollapsedBefore (κ t) ε t) ∧
      Tendsto q.delta atTop (𝓝 0) ∧ RecentCutoffSupply_C11S records := by
  obtain ⟨F, q, κ, records, hTower, -, hκ, hκanti, hδanti, hρanti, hpref, -, hcan, hwin, hnc,
    -, hδlim, hrecent⟩ := S.exists_surgery_with_spatial_control_and_decay
  refine ⟨F, q, κ, records, C.epsilon, max C.C1s C.Cbirth,
    max C.C2s (max C.Cbirth (C.Cgrad : ℝ)), hTower, fun t ht => ?_,
    canonicalConstantsSupply_of_closedBirthConstants_C11A C, hκ, hκanti, hδanti, hρanti,
    hcan, hwin, hnc, hδlim, hrecent⟩
  change q.delta t = ((S.observation (Nat.ceil t)).parameters).delta t
  exact (hpref (Nat.ceil t) t ⟨ht, Nat.le_ceil t⟩).1

theorem largerBallScalarLarge_congr_C11A {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ δ' : ℝ → ℝ} (hδ : ∀ t : ℝ, 0 ≤ t → δ t = δ' t)
    (h : LargerBallScalarLargeSupply_C11S F δ' (diagonalAccuracy_C11S δ')) :
    LargerBallScalarLargeSupply_C11S F δ (diagonalAccuracy_C11S δ) := by
  intro A hA
  obtain ⟨rbar, K, hrbar, hK, hmain⟩ := h A hA
  refine ⟨rbar, K, hrbar, hK, fun n t p r hr hacc => hmain n t p r hr fun s hs => ?_⟩
  have hs0 : 0 ≤ s := le_trans (div_nonneg t.2.1 zero_le_two) hs.1
  have hacc' := hacc s hs
  change δ s < 2 * δ (max 0 (A / 4)) at hacc'
  change δ' s < 2 * δ' (max 0 (A / 4))
  rw [← hδ s hs0, ← hδ _ (le_max_left _ _)]
  exact hacc'

theorem exists_surgery_with_decaying_accuracy_of_chain_C11A {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g)
    (hP6 : ∀ F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g, F.tower = S.tower →
      LargerBallScalarLargeSupply_C11S F (chainDiagonal_C11A S).delta
        (diagonalAccuracy_C11S (chainDiagonal_C11A S).delta)) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ := by
  obtain ⟨F, q, κ, records, ε, C1, C2, hTower, hq, hconst, hκ, hκanti, hδanti, hρanti, hcan,
    hwin, hnc, hδlim, hrecent⟩ := w1_of_preparedSpatialChain_C11A S
  exact exists_surgery_with_decaying_accuracy_of_P6_C11A P g
    ⟨F, q, κ, records, ε, C1, C2, hconst, hκ, hκanti, hδanti, hρanti, hcan, hwin, hnc, hδlim,
      hrecent, largerBallScalarLarge_congr_C11A hq (hP6 F hTower)⟩

theorem exists_surgery_with_decaying_accuracy_of_someChain_C11A
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (h : ∃ (pBase : CutoffParameters) (C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants)
      (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g),
      ∀ F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g, F.tower = S.tower →
        LargerBallScalarLargeSupply_C11S F (chainDiagonal_C11A S).delta
          (diagonalAccuracy_C11S (chainDiagonal_C11A S).delta)) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ := by
  obtain ⟨pBase, C, S, hP6⟩ := h
  exact exists_surgery_with_decaying_accuracy_of_chain_C11A S hP6

end DifferentialGeometry.RicciFlow.LongTime
