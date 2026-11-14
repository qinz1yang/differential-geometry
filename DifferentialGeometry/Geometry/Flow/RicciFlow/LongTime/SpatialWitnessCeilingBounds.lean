module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpatialWitnessCeilings

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

theorem spatialWitnessCeiling_spec {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 11) :
    0 < DifferentialGeometry.RicciFlow.LongTime.spatialWitnessTimeCeiling.{u} ε ∧ 1 ≤ DifferentialGeometry.RicciFlow.LongTime.spatialWitnessCeiling.{u} ε ∧
    ∀ C : ℝ≥0,
    ∃ (Cb Rn ζ δ₀ : ℕ → ℝ) (m₀ : ℕ → ℕ),
      (∀ n, 0 < Cb n ∧ Cb n ≤ 1 / ((n : ℝ) + 1) ^ 2) ∧
      (∀ n, 0 < ζ n ∧ ζ n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n, 0 < δ₀ n ∧ δ₀ n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n : ℕ, (n : ℝ) + 1 ≤ Rn n) ∧ (∀ n : ℕ, n + 2 ≤ m₀ n) ∧
    ∀ {C1 C2 : ℝ} {Ctime : ℝ≥0}, DifferentialGeometry.RicciFlow.LongTime.spatialWitnessCeiling.{u} ε ≤ C1 →
      DifferentialGeometry.RicciFlow.LongTime.spatialWitnessCeiling.{u} ε ≤ C2 →
      DifferentialGeometry.RicciFlow.LongTime.spatialWitnessTimeCeiling.{u} ε ≤ Ctime →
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
  unfold DifferentialGeometry.RicciFlow.LongTime.spatialWitnessTimeCeiling DifferentialGeometry.RicciFlow.LongTime.spatialWitnessCeiling
  rw [dite_eq_left ⟨hε, hε'⟩, dite_eq_left ⟨hε, hε'⟩]
  exact Classical.choose_spec (Classical.choose_spec (hnotK_cww.{u} hε hε'))

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

theorem spatialWitnessCeilings_dominated (Γ : ClosedBirthConstants) :
    spatialWitnessCeiling.{u} Γ.epsilon ≤ firstClosedTermCeiling.{u} extendedFirstCeilingTerm.{u} Γ ∧
      spatialWitnessCeiling.{u} Γ.epsilon ≤ secondClosedTermCeiling.{u} extendedSecondCeilingTerm.{u} Γ ∧
      spatialWitnessTimeCeiling.{u} Γ.epsilon ≤ extendedTimeCeiling.{u} Γ :=
  ⟨spatialWitnessCeiling_le_extendedFirstCeiling Γ, spatialWitnessCeiling_le_extendedSecondCeiling Γ, spatialWitnessTimeCeiling_le_extendedTimeCeiling Γ⟩

theorem fineSpatialWitnessCeilings_dominated (Γ : ClosedBirthConstants) :
    spatialWitnessCeiling.{u} (p6FineEta Γ.epsilon) ≤ coarseSpatialWitnessCeiling.{u} (p6FineEta Γ.epsilon) ∧
      spatialWitnessTimeCeiling.{u} (p6FineEta Γ.epsilon) ≤
        (coarseSpatialWitnessCeiling.{u} (p6FineEta Γ.epsilon)).toNNReal ∧
      coarseSpatialWitnessCeiling.{u} (p6FineEta Γ.epsilon) ≤ badSpatialWitnessCeiling.{u} Γ ∧
      coarseSpatialWitnessCeiling.{u} (p6FineEta Γ.epsilon) ≤ firstClosedTermCeiling.{u} extendedFirstCeilingTerm.{u} Γ :=
  ⟨spatialWitnessCeiling_le_coarseSpatialWitnessCeiling _, spatialWitnessTimeCeiling_le_toNNReal_coarseSpatialWitnessCeiling _,
    coarseSpatialWitnessCeiling_fineEta_le_badSpatialWitnessCeiling Γ,
    (coarseSpatialWitnessCeiling_fineEta_le_badSpatialWitnessCeiling Γ).trans (badSpatialWitnessCeiling_le_extendedFirstCeiling Γ)⟩

end DifferentialGeometry.RicciFlow.LongTime
