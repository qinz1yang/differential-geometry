import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12OfNarrowTupleC11A
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialExistencePortC11P

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_surgery_with_decaying_accuracy_of_existence_core_C11A
    (hE : ∃ C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants,
      ∀ (P : OrientedThreeStage.{u}) (g : P.Metric),
      ∃ (pBase : CutoffParameters) (base : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialState pBase C P g 0 1),
        base.history = RetainedCoreHistory.atZero P g ∧ base.radius ≤ 1 ∧
        ∀ (budget : ∀ (n : ℕ)
        (L : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialState pBase C P g
          (DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon n) ((3 : ℝ) ^ n)),
        DifferentialGeometry.RicciFlow.Surgery.ClosedBirthPreparedClass pBase C
          (L.native.stage (Fin.last L.native.eventCount))
          (L.native.initialMetric (Fin.last L.native.eventCount))
          ((3 : ℝ) ^ (n + 1) - L.history.time (Fin.last L.history.eventCount)) → ℝ → ℝ),
        (∀ n L future r, 0 < budget n L future r) →
      ∃ S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g,
        S.state 0 = base ∧
        ∀ n, ∃ (future : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthPreparedClass pBase C
            ((S.state n).native.stage (Fin.last (S.state n).native.eventCount))
            ((S.state n).native.initialMetric (Fin.last (S.state n).native.eventCount))
            ((3 : ℝ) ^ (n + 1) -
              (S.state n).history.time (Fin.last (S.state n).history.eventCount))) (r : ℝ),
          0 < r ∧ (S.state (n + 1)).radius = r ∧
          HEq (S.state (n + 1)).prepared future ∧ S.accuracy n ≤ budget n (S.state n) future r)
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (hP6 : ∀ (C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) (pBase : CutoffParameters)
      (base : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialState pBase C P g 0 1),
      ∃ (budget : ∀ (n : ℕ)
        (L : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialState pBase C P g
          (DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon n) ((3 : ℝ) ^ n)),
        DifferentialGeometry.RicciFlow.Surgery.ClosedBirthPreparedClass pBase C
          (L.native.stage (Fin.last L.native.eventCount))
          (L.native.initialMetric (Fin.last L.native.eventCount))
          ((3 : ℝ) ^ (n + 1) - L.history.time (Fin.last L.history.eventCount)) → ℝ → ℝ),
        (∀ n L future r, 0 < budget n L future r) ∧
        ∀ S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g, S.state 0 = base →
          (∀ n, ∃ (future : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthPreparedClass pBase C
              ((S.state n).native.stage (Fin.last (S.state n).native.eventCount))
              ((S.state n).native.initialMetric (Fin.last (S.state n).native.eventCount))
              ((3 : ℝ) ^ (n + 1) -
                (S.state n).history.time (Fin.last (S.state n).history.eventCount))) (r : ℝ),
            0 < r ∧ (S.state (n + 1)).radius = r ∧
            HEq (S.state (n + 1)).prepared future ∧ S.accuracy n ≤ budget n (S.state n) future r) →
          ∀ F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g, F.tower = S.tower →
            LargerBallScalarLargeSupply_C11S F (chainDiagonal_C11A S).delta
              (diagonalAccuracy_C11S (chainDiagonal_C11A S).delta)) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ := by
  obtain ⟨C, hC⟩ := hE
  obtain ⟨pBase, base, -, -, hchain⟩ := hC P g
  obtain ⟨budget, hpos, hS8⟩ := hP6 C pBase base
  obtain ⟨S, hS0, hS⟩ := hchain budget hpos
  exact exists_surgery_with_decaying_accuracy_of_chain_C11A S (hS8 S hS0 hS)

theorem exists_surgery_with_decaying_accuracy_of_existence_C11A
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (hP6 : ∀ (C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) (pBase : CutoffParameters)
      (base : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialState pBase C P g 0 1),
      ∃ (budget : ∀ (n : ℕ)
        (L : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialState pBase C P g
          (DifferentialGeometry.RicciFlow.Surgery.preparedSpatialHorizon n) ((3 : ℝ) ^ n)),
        DifferentialGeometry.RicciFlow.Surgery.ClosedBirthPreparedClass pBase C
          (L.native.stage (Fin.last L.native.eventCount))
          (L.native.initialMetric (Fin.last L.native.eventCount))
          ((3 : ℝ) ^ (n + 1) - L.history.time (Fin.last L.history.eventCount)) → ℝ → ℝ),
        (∀ n L future r, 0 < budget n L future r) ∧
        ∀ S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g, S.state 0 = base →
          (∀ n, ∃ (future : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthPreparedClass pBase C
              ((S.state n).native.stage (Fin.last (S.state n).native.eventCount))
              ((S.state n).native.initialMetric (Fin.last (S.state n).native.eventCount))
              ((3 : ℝ) ^ (n + 1) -
                (S.state n).history.time (Fin.last (S.state n).history.eventCount))) (r : ℝ),
            0 < r ∧ (S.state (n + 1)).radius = r ∧
            HEq (S.state (n + 1)).prepared future ∧ S.accuracy n ≤ budget n (S.state n) future r) →
          ∀ F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g, F.tower = S.tower →
            LargerBallScalarLargeSupply_C11S F (chainDiagonal_C11A S).delta
              (diagonalAccuracy_C11S (chainDiagonal_C11A S).delta)) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ :=
  exists_surgery_with_decaying_accuracy_of_existence_core_C11A
    DifferentialGeometry.RicciFlow.Surgery.exists_prepared_spatial_chains_from_initial.{u} P g hP6

theorem exists_surgery_with_decaying_accuracy_of_existence_allChains_C11A
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (hP6 : ∀ (C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) (pBase : CutoffParameters)
      (S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g),
      ∀ F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g, F.tower = S.tower →
        LargerBallScalarLargeSupply_C11S F (chainDiagonal_C11A S).delta
          (diagonalAccuracy_C11S (chainDiagonal_C11A S).delta)) :
    ∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ :=
  exists_surgery_with_decaying_accuracy_of_existence_C11A P g fun C pBase _ =>
    ⟨fun _ _ _ _ => 1, fun _ _ _ _ => one_pos, fun S _ _ => hP6 C pBase S⟩

end DifferentialGeometry.RicciFlow.LongTime
