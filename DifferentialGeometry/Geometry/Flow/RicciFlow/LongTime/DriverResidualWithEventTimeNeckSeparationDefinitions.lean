module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverResidualEventTimeNeckDefinitions
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RetainedCoreCeilings
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SurgeryParamCompat.Defs

@[expose] public section


noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

def driverResidualWithEventTimeNeckSeparation
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (ε C1 C2 : ℝ)
    (Ctime : ℝ≥0) (T₀ Qt : ℕ → ℝ) (a₀ : ℝ) : Prop :=
  (LongTime.SurgeryParamCompat q 2) ∧
  ∀ records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q,
    (∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale) →
    0 < a₀ → (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
    (∀ (n : ℕ) (s : ℝ), T₀ n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1)) →
    LongTime.extendedTimeDerivativeDriverResidualEstimateWithEventTimeNeckSeparation F q records ε C1 C2 Ctime T₀ Qt

def eightRadiusDriverResidualWithEventTimeNeckSeparation
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (ε C1 C2 : ℝ)
    (Ctime : ℝ≥0) (T₀ Qt : ℕ → ℝ) (a₀ : ℝ) : Prop :=
  (LongTime.SurgeryParamCompat q 2) ∧
  ∀ records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q,
    (∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale) →
    0 < a₀ → (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
    (∀ (n : ℕ) (s : ℝ), T₀ n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1)) →
    LongTime.extendedTimeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndEventTimeNeckSeparation F q records 8 ε C1 C2 Ctime (LongTime.p6FineEta ε)
      (LongTime.p6Coarse.{u} (LongTime.p6FineEta ε)) (LongTime.p6Coarse.{u} (LongTime.p6FineEta ε))
      (LongTime.p6Coarse.{u} (LongTime.p6FineEta ε)).toNNReal T₀ Qt



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
