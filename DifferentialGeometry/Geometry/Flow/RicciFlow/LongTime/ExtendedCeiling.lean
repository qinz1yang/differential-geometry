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

theorem drvDTRX_HNO_at_ceiling (Γ : ClosedBirthConstants)
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {q : CutoffParameters} {records : CutoffRecords F q}
    {C1 C2 : ℝ} {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Ctd : ℝ≥0}
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : TimeDerivativeSupply F q.neckRadius Ctd)
    (h1 : C1P6.{u} p6X1HN.{u} Γ ≤ C1) (h2 : C2P6.{u} p6X2HN.{u} Γ ≤ C2)
    (h3 : p6CtimeHN.{u} Γ ≤ Ctime)
    (h : TimeDerivativeDriverResidualEstimateWithRetainedEventWindowWithSequenceRates F q records Γ.epsilon C1 C2 Ctime T₀ Qt) :
    TimeDerivativeDriverResidualEstimateWithRetainedEventWindowWithUniformRates F q records Γ.epsilon C1 C2 Ctime T₀ Qt :=
  drvDTRX_HNO_at_seq.{u} (epsilon_mem Γ).1 (epsilon_mem Γ).2 hanti hder
    ((csSeq_le_csHNR.{u} _).trans ((hnR_dominated.{u} Γ).1.trans h1))
    ((csSeq_le_csHNR.{u} _).trans ((hnR_dominated.{u} Γ).2.1.trans h2))
    ((ctSeq_le_ctHNR.{u} _).trans ((hnR_dominated.{u} Γ).2.2.trans h3)) h

theorem drvDTCg_HNO_at_ceiling (Γ : ClosedBirthConstants)
    {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {q : CutoffParameters} {records : CutoffRecords F q}
    {Cg ε C1 C2 : ℝ} {Ctime : ℝ≥0} {C1b C2b : ℝ} {Ctimeb : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Ctd : ℝ≥0}
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : TimeDerivativeSupply F q.neckRadius Ctd)
    (h1 : C1P6.{u} p6X1HN.{u} Γ ≤ C1b) (h2 : C2P6.{u} p6X2HN.{u} Γ ≤ C2b)
    (h3 : p6CtimeHN.{u} Γ ≤ Ctimeb)
    (h : TimeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndRetainedEventWindowWithSequenceRates F q records Cg ε C1 C2 Ctime Γ.epsilon C1b C2b Ctimeb T₀ Qt) :
    TimeDerivativeDriverResidualEstimateWithCurvatureLowerBoundAndRetainedEventWindowWithUniformRates F q records Cg ε C1 C2 Ctime Γ.epsilon C1b C2b Ctimeb T₀ Qt :=
  drvDTCg_HNO_at_seq.{u} (epsilon_mem Γ).1 (epsilon_mem Γ).2 hanti hder
    ((csSeq_le_csHNR.{u} _).trans ((hnR_dominated.{u} Γ).1.trans h1))
    ((csSeq_le_csHNR.{u} _).trans ((hnR_dominated.{u} Γ).2.1.trans h2))
    ((ctSeq_le_ctHNR.{u} _).trans ((hnR_dominated.{u} Γ).2.2.trans h3)) h

theorem drvDTCg_HNO_at_ceiling_fine (Γ : ClosedBirthConstants)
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
  drvDTCg_HNO_at_seq.{u} (p6FineEta_pos (epsilon_mem Γ).1)
    (p6FineEta_lt_eleventh Γ) hanti hder
    ((csSeq_le_csHNR.{u} _).trans ((hnR_dominated_fine.{u} Γ).1.trans h1))
    ((csSeq_le_csHNR.{u} _).trans ((hnR_dominated_fine.{u} Γ).1.trans h2))
    ((ctSeq_le_ctHNR.{u} _).trans ((hnR_dominated_fine.{u} Γ).2.trans h3)) h

end DifferentialGeometry.RicciFlow.LongTime
