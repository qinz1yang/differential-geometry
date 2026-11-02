import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RetainedCoreCeilingBounds
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TimeDerivativeCurvatureRetainedEventWindowDriverResidualRates
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem time_derivative_driver_residual_with_uniform_rates_of_sequence_rates (Γ : ClosedBirthConstants)
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {q : CutoffParameters} {records : CutoffRecords F q}
    {C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Ctd : ℝ≥0}
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : TimeDerivativeSupply F q.neckRadius Ctd)
    (h1 : firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ ≤ C1) (h2 : secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ ≤ C2)
    (h3 : retainedTimeCeiling.{u} Γ ≤ Ctime)
    (h : TimeDerivativeDriverResidualEstimateWithRetainedEventWindowWithSequenceRates F q records Γ.epsilon C1 C2 Ctime T₀ Qt) :
    TimeDerivativeDriverResidualEstimateWithRetainedEventWindowWithUniformRates F q records Γ.epsilon C1 C2 Ctime T₀ Qt :=
  timeDerivativeDriverResidualEstimateWithRetainedEventWindow_uniform_of_sequenceRates.{u} (epsilon_mem Γ).1 (epsilon_mem Γ).2 hanti hder
    ((sequenceRateDriverResidualUniformCoefficientBound_le_joint_bound.{u} _).trans ((hnR_dominated.{u} Γ).1.trans h1))
    ((sequenceRateDriverResidualUniformCoefficientBound_le_joint_bound.{u} _).trans ((hnR_dominated.{u} Γ).2.1.trans h2))
    ((sequenceRateDriverResidualUniformTimeBound_le_joint_bound.{u} _).trans ((hnR_dominated.{u} Γ).2.2.trans h3)) h

theorem time_derivative_driver_residual_with_curvature_lower_bound_and_uniform_rates_of_sequence_rates (Γ : ClosedBirthConstants)
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {q : CutoffParameters} {records : CutoffRecords F q}
    {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0} {C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Ctd : ℝ≥0}
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : TimeDerivativeSupply F q.neckRadius Ctd)
    (h1 : firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ ≤ C1b) (h2 : secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ ≤ C2b)
    (h3 : retainedTimeCeiling.{u} Γ ≤ Ctimeb)
    (h : TimeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndRetainedEventWindowWithSequenceRates F q records Cg ε C1 C2 Ctime Γ.epsilon C1b C2b Ctimeb T₀ Qt) :
    TimeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndRetainedEventWindowWithUniformRates F q records Cg ε C1 C2 Ctime Γ.epsilon C1b C2b Ctimeb T₀ Qt :=
  timeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndRetainedEventWindow_uniform_of_sequenceRates.{u} (epsilon_mem Γ).1 (epsilon_mem Γ).2 hanti hder
    ((sequenceRateDriverResidualUniformCoefficientBound_le_joint_bound.{u} _).trans ((hnR_dominated.{u} Γ).1.trans h1))
    ((sequenceRateDriverResidualUniformCoefficientBound_le_joint_bound.{u} _).trans ((hnR_dominated.{u} Γ).2.1.trans h2))
    ((sequenceRateDriverResidualUniformTimeBound_le_joint_bound.{u} _).trans ((hnR_dominated.{u} Γ).2.2.trans h3)) h

theorem time_derivative_driver_residual_with_curvature_lower_bound_and_uniform_rates_of_fine_constants (Γ : ClosedBirthConstants)
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {q : CutoffParameters} {records : CutoffRecords F q}
    {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0} {C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Ctd : ℝ≥0}
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : TimeDerivativeSupply F q.neckRadius Ctd)
    (h1 : p6Coarse.{u} (p6FineEta Γ.epsilon) ≤ C1b)
    (h2 : p6Coarse.{u} (p6FineEta Γ.epsilon) ≤ C2b)
    (h3 : (p6Coarse.{u} (p6FineEta Γ.epsilon)).toNNReal ≤ Ctimeb)
    (h : TimeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndRetainedEventWindowWithSequenceRates F q records Cg ε C1 C2 Ctime (p6FineEta Γ.epsilon)
      C1b C2b Ctimeb T₀ Qt) :
    TimeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndRetainedEventWindowWithUniformRates F q records Cg ε C1 C2 Ctime (p6FineEta Γ.epsilon)
      C1b C2b Ctimeb T₀ Qt :=
  timeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndRetainedEventWindow_uniform_of_sequenceRates.{u} (p6FineEta_pos (epsilon_mem Γ).1)
    (p6FineEta_lt_eleventh Γ) hanti hder
    ((sequenceRateDriverResidualUniformCoefficientBound_le_joint_bound.{u} _).trans ((hnR_dominated_fine.{u} Γ).1.trans h1))
    ((sequenceRateDriverResidualUniformCoefficientBound_le_joint_bound.{u} _).trans ((hnR_dominated_fine.{u} Γ).1.trans h2))
    ((sequenceRateDriverResidualUniformTimeBound_le_joint_bound.{u} _).trans ((hnR_dominated_fine.{u} Γ).2.trans h3)) h

end DifferentialGeometry.RicciFlow.LongTime
