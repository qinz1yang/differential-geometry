import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RetainedCoreCeilings
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

theorem hnotK_cww_at0 {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) :
    0 < DifferentialGeometry.RicciFlow.LongTime.canonicalWitnessTimeCeiling.{u} ε ∧ 1 ≤ DifferentialGeometry.RicciFlow.LongTime.canonicalWitnessSpatialCeiling.{u} ε ∧
    ∀ C : ℝ≥0,
    ∃ (Cb Rn ζ δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ),
      (∀ n, 0 < Cb n ∧ Cb n ≤ 1 / ((n : ℝ) + 1) ^ 2) ∧
      (∀ n, 0 < ζ n ∧ ζ n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n, 0 < δ₀ n ∧ δ₀ n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, (n : ℝ) + 1 ≤ Rn n) ∧ (∀ n : ℕ, n + 2 ≤ m₀ n) ∧
    ∀ {C1 C2 : ℝ} {Ctime : ℝ≥0}, DifferentialGeometry.RicciFlow.LongTime.canonicalWitnessSpatialCeiling.{u} ε ≤ C1 →
      DifferentialGeometry.RicciFlow.LongTime.canonicalWitnessSpatialCeiling.{u} ε ≤ C2 →
      DifferentialGeometry.RicciFlow.LongTime.canonicalWitnessTimeCeiling.{u} ε ≤ Ctime →
    ∀ {K : ℕ → RetainedCoreHistory.{u}} {Tn : ℕ → ℝ}
      (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
      (y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier),
      (∀ n, (K n).time (Fin.last (K n).eventCount) < (σ n : ℝ) ∧
        (σ n : ℝ) < (K n).horizon) → (∀ n, (σ n : ℝ) ≤ Tn n) →
    ∀ {Q T₀ : ℕ → ℝ} {p pF : ℕ → CutoffParameters}
      {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        GeometricCutoffRecord (K n).toHistory i (p n)},
      (∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n)) → ∀ {a₀ : ℕ → ℝ},
      (∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
        -3 / a₀ n ≤ metricScalarAt ((K n).initialMetric 0) x) →
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        (pF n).delta ((K n).time i.succ) ≤ δ₀ n) →
      (∀ n, (p n).modelAccuracy ≤ ζ n) → (∀ n, Rn n ≤ (p n).modelRadius) →
      (∀ n, m₀ n ≤ (p n).modelOrder) → (∀ n, 0 < Q n) →
      (∀ n (j : Fin (K n).eventCount),
        ((K n).toHistory.event j).incoming.DerivativeBoundBefore C (Q n)
          (min ((K n).time j.succ) (Tn n))) →
      (∀ n (hK : (K n).time (Fin.last (K n).eventCount) < (K n).horizon),
        (((K n).finalSlab hK).restrictIncoming le_rfl hK le_rfl).DerivativeBoundBefore
          C (Q n) (min (K n).horizon (Tn n))) →
      (∀ n i hi b, Q n ≤ Cb n * ((recordsK n i hi).static b).neck.scale) →
      (∀ n i hi b, 1 ≤ a₀ n * ((recordsK n i hi).static b).neck.scale) →
      (∀ n, ¬ (K n).toHistory.HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ n) (y n)) →
    ∀ (n : ℕ) (yG' : ((K n).stage (Fin.last (K n).eventCount)).Carrier), HEq (y n) yG' →
      ¬ (∃ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (hl : i.succ ≤ Fin.last (K n).eventCount)
        (A : BackwardPointTrace (K n).toHistory i.succ (Fin.last (K n).eventCount) hl yG')
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          (σ n : ℝ) - (K n).time i.succ ≤
            (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹) := by
  unfold DifferentialGeometry.RicciFlow.LongTime.canonicalWitnessTimeCeiling DifferentialGeometry.RicciFlow.LongTime.canonicalWitnessSpatialCeiling
  rw [dite_eq_left ⟨hε, hε'⟩, dite_eq_left ⟨hε, hε'⟩]
  exact Classical.choose_spec (Classical.choose_spec (hnotK_cww.{u} hε hε'))

theorem no_spatial_canonical_time_control_at_witness_ceiling {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) :
    0 < DifferentialGeometry.RicciFlow.LongTime.combinedTimeCeiling.{u} ε ∧ 1 ≤ DifferentialGeometry.RicciFlow.LongTime.combinedSpatialCeiling.{u} ε ∧
    ∀ C : ℝ≥0,
    ∃ (Cb Rn ζ δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ),
      (∀ n, 0 < Cb n ∧ Cb n ≤ 1 / ((n : ℝ) + 1) ^ 2) ∧
      (∀ n, 0 < ζ n ∧ ζ n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n, 0 < δ₀ n ∧ δ₀ n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, (n : ℝ) + 1 ≤ Rn n) ∧ (∀ n : ℕ, n + 2 ≤ m₀ n) ∧
    ∀ {C1 C2 : ℝ} {Ctime : ℝ≥0}, DifferentialGeometry.RicciFlow.LongTime.combinedSpatialCeiling.{u} ε ≤ C1 →
      DifferentialGeometry.RicciFlow.LongTime.combinedSpatialCeiling.{u} ε ≤ C2 →
      DifferentialGeometry.RicciFlow.LongTime.combinedTimeCeiling.{u} ε ≤ Ctime →
    ∀ {K : ℕ → RetainedCoreHistory.{u}} {Tn : ℕ → ℝ}
      (σ : ∀ n, Icc (0 : ℝ) (K n).toHistory.horizon)
      (y : ∀ n, ((K n).toHistory.stageAt (σ n)).Carrier),
      (∀ n, (K n).time (Fin.last (K n).eventCount) < (σ n : ℝ) ∧
        (σ n : ℝ) < (K n).horizon) → (∀ n, (σ n : ℝ) ≤ Tn n) →
    ∀ {Q T₀ : ℕ → ℝ} {p pF : ℕ → CutoffParameters}
      {recordsK : ∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        GeometricCutoffRecord (K n).toHistory i (p n)},
      (∀ n i, GeometricCutoffRecord (K n).toHistory i (pF n)) → ∀ {a₀ : ℕ → ℝ},
      (∀ n x, InFixedHamiltonIveyRegion ((K n).initialMetric 0) (a₀ n) x ∧
        -3 / a₀ n ≤ metricScalarAt ((K n).initialMetric 0) x) →
      (∀ n i hi b, ((recordsK n i hi).static b).hasCanonicalWindow) →
      (∀ n (i : Fin (K n).eventCount), T₀ n ≤ (K n).time i.succ →
        (pF n).delta ((K n).time i.succ) ≤ δ₀ n) →
      (∀ n, (p n).modelAccuracy ≤ ζ n) → (∀ n, Rn n ≤ (p n).modelRadius) →
      (∀ n, m₀ n ≤ (p n).modelOrder) → (∀ n, 0 < Q n) →
      (∀ n (j : Fin (K n).eventCount),
        ((K n).toHistory.event j).incoming.DerivativeBoundBefore C (Q n)
          (min ((K n).time j.succ) (Tn n))) →
      (∀ n (hK : (K n).time (Fin.last (K n).eventCount) < (K n).horizon),
        (((K n).finalSlab hK).restrictIncoming le_rfl hK le_rfl).DerivativeBoundBefore
          C (Q n) (min (K n).horizon (Tn n))) →
      (∀ n i hi b, Q n ≤ Cb n * ((recordsK n i hi).static b).neck.scale) →
      (∀ n i hi b, 1 ≤ a₀ n * ((recordsK n i hi).static b).neck.scale) →
      (∀ n, ¬ (K n).toHistory.HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ n) (y n)) →
    ∀ (n : ℕ) (yG' : ((K n).stage (Fin.last (K n).eventCount)).Carrier), HEq (y n) yG' →
      ¬ (∃ (i : Fin (K n).eventCount) (hi : T₀ n ≤ (K n).time i.succ)
        (hl : i.succ ≤ Fin.last (K n).eventCount)
        (A : BackwardPointTrace (K n).toHistory i.succ (Fin.last (K n).eventCount) hl yG')
        (b : ((K n).toHistory.event i).RetainedBoundaryIndex)
        (x : standardCapWindow (p n).modelRadius),
        A.point i.succ le_rfl hl = ((recordsK n i hi).static b).window x ∧
          ‖x.val‖ < ((n : ℝ) + 1) + 1 ∧
          (σ n : ℝ) - (K n).time i.succ ≤
            (1 - 1 / ((n : ℝ) + 2)) * (((recordsK n i hi).static b).neck.scale)⁻¹) := by
  obtain ⟨h1, h2, h3⟩ := hnotK_cww_at0.{u} hε hε'
  refine ⟨lt_of_lt_of_le h1 (DifferentialGeometry.RicciFlow.LongTime.canonicalWitnessTimeCeiling_le_combinedTimeCeiling.{u} ε), h2.trans
    (DifferentialGeometry.RicciFlow.LongTime.canonicalWitnessSpatialCeiling_le_combinedSpatialCeiling.{u} ε), fun C => ?_⟩
  obtain ⟨Cb, Rn, ζ, δ₀, m₀, a, b, c, d, e, h⟩ := h3 C
  exact ⟨Cb, Rn, ζ, δ₀, m₀, a, b, c, d, e, fun hC1 hC2 hCt =>
    h ((DifferentialGeometry.RicciFlow.LongTime.canonicalWitnessSpatialCeiling_le_combinedSpatialCeiling.{u} ε).trans hC1)
      ((DifferentialGeometry.RicciFlow.LongTime.canonicalWitnessSpatialCeiling_le_combinedSpatialCeiling.{u} ε).trans hC2)
      ((DifferentialGeometry.RicciFlow.LongTime.canonicalWitnessTimeCeiling_le_combinedTimeCeiling.{u} ε).trans hCt)⟩

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped NNReal

theorem hn_dominated (Γ : ClosedBirthConstants) :
    combinedSpatialCeiling.{u} Γ.epsilon ≤ firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ ∧
      combinedSpatialCeiling.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ ∧
      combinedTimeCeiling.{u} Γ.epsilon ≤ retainedTimeCeiling.{u} Γ :=
  ⟨combinedSpatialCeiling_le_firstCeiling Γ, combinedSpatialCeiling_le_retainedSecondCeiling Γ, combinedTimeCeiling_le_retainedTimeCeiling Γ⟩

theorem hn_dominated_fine (Γ : ClosedBirthConstants) :
    combinedSpatialCeiling.{u} (p6FineEta Γ.epsilon) ≤ p6Coarse.{u} (p6FineEta Γ.epsilon) ∧
      combinedTimeCeiling.{u} (p6FineEta Γ.epsilon) ≤
        (p6Coarse.{u} (p6FineEta Γ.epsilon)).toNNReal ∧
      p6Coarse.{u} (p6FineEta Γ.epsilon) ≤ p6Bad.{u} Γ ∧
      p6Coarse.{u} (p6FineEta Γ.epsilon) ≤ firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ :=
  ⟨combinedSpatialCeiling_le_coarseCeiling _, combinedTimeCeiling_le_toNNReal_coarseCeiling _,
    coarseCeiling_fineEta_le_badConstant Γ,
    (coarseCeiling_fineEta_le_badConstant Γ).trans (badConstant_le_firstCeiling Γ)⟩

theorem hnR_dominated (Γ : ClosedBirthConstants) :
    jointDriverResidualUniformCoefficientBound.{u} Γ.epsilon ≤ firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ ∧
      jointDriverResidualUniformCoefficientBound.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ ∧
      jointDriverResidualUniformTimeBound.{u} Γ.epsilon ≤ retainedTimeCeiling.{u} Γ :=
  ⟨(retainedWitnessSpatialCeiling_le_combinedSpatialCeiling.{u} _).trans (combinedSpatialCeiling_le_firstCeiling Γ),
    (retainedWitnessSpatialCeiling_le_combinedSpatialCeiling.{u} _).trans (combinedSpatialCeiling_le_retainedSecondCeiling Γ),
    (retainedWitnessTimeCeiling_le_combinedTimeCeiling.{u} _).trans (combinedTimeCeiling_le_retainedTimeCeiling Γ)⟩

theorem hnR_dominated_fine (Γ : ClosedBirthConstants) :
    jointDriverResidualUniformCoefficientBound.{u} (p6FineEta Γ.epsilon) ≤ p6Coarse.{u} (p6FineEta Γ.epsilon) ∧
      jointDriverResidualUniformTimeBound.{u} (p6FineEta Γ.epsilon) ≤
        (p6Coarse.{u} (p6FineEta Γ.epsilon)).toNNReal :=
  ⟨(retainedWitnessSpatialCeiling_le_combinedSpatialCeiling.{u} _).trans (combinedSpatialCeiling_le_coarseCeiling _),
    (retainedWitnessTimeCeiling_le_combinedTimeCeiling.{u} _).trans (combinedTimeCeiling_le_toNNReal_coarseCeiling _)⟩

theorem driverResidualEstimateWithRetainedEventWindowWithUniformRates_of_ceilingBounds (Γ : ClosedBirthConstants)
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {q : CutoffParameters} {records : CutoffRecords F q}
    {C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (h1 : firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ ≤ C1) (h2 : secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ ≤ C2)
    (h3 : retainedTimeCeiling.{u} Γ ≤ Ctime)
    (h : DriverResidualEstimateWithRetainedEventWindowWithSequenceRates F q records Γ.epsilon C1 C2 Ctime T₀ Qt) :
    DriverResidualEstimateWithRetainedEventWindowWithUniformRates F q records Γ.epsilon C1 C2 Ctime T₀ Qt :=
  uniformDriverResidualEstimateWithRetainedEventWindow_of_sequenceRateEstimate_and_joint_bounds.{u} (epsilon_mem Γ).1 (epsilon_mem Γ).2
    ((hnR_dominated.{u} Γ).1.trans h1) ((hnR_dominated.{u} Γ).2.1.trans h2)
    ((hnR_dominated.{u} Γ).2.2.trans h3) h

theorem driverResidualEstimateWithUniformRates_of_ceilingBounds (Γ : ClosedBirthConstants)
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {q : CutoffParameters} {records : CutoffRecords F q}
    {C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (h1 : firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ ≤ C1) (h2 : secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ ≤ C2)
    (h3 : retainedTimeCeiling.{u} Γ ≤ Ctime)
    (h : DriverResidualEstimateWithSequenceRates F q records Γ.epsilon C1 C2 Ctime T₀ Qt) :
    DriverResidualEstimateWithUniformRates F q records Γ.epsilon C1 C2 Ctime T₀ Qt :=
  uniformDriverResidualEstimate_of_sequenceRateEstimate_and_joint_bounds.{u} (epsilon_mem Γ).1 (epsilon_mem Γ).2
    ((hnR_dominated.{u} Γ).1.trans h1) ((hnR_dominated.{u} Γ).2.1.trans h2)
    ((hnR_dominated.{u} Γ).2.2.trans h3) h

end DifferentialGeometry.RicciFlow.LongTime
