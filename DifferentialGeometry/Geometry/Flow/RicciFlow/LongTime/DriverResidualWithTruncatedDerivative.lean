module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DepthExtensionDriverResidualWithScalarCurvatureBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidualWithSpatialWitnessCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidual

open DifferentialGeometry.RicciFlow.LongTime

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta coarseSpatialWitnessCeiling)

def driverResidualWithEightfoldScalarLowerBoundAndTruncatedDerivative
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (ε C1 C2 : ℝ)
    (Ctime : ℝ≥0) (T₀ Qt : ℕ → ℝ) : Prop :=
  (SurgeryParamCompat q 2) ∧
  ∀ records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q,
    (∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale) →
    timeDerivativeDriverResidualEstimateWithCurvatureLowerBound F q records 8 ε C1 C2 Ctime (LongTime.p6FineEta ε)
      (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε)) (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε))
      (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε)).toNNReal T₀ Qt

theorem depth_extension_residual_with_eightfold_scalar_lower_bound_of_driver_residual_with_truncated_derivative {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (hε : 0 < ε) (hεX : ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u}) (hεN : ε ≤ Surgery.Topology.crossingNeckAccuracy.{u})
    (hεle : ε ≤ Surgery.Topology.coneAccuracy) (hC2 : 0 ≤ C2)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      PickedBallKappaSeed.KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory)
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hfine :
      ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale)
    (h : driverResidualWithEightfoldScalarLowerBoundAndTruncatedDerivative F q ε C1 C2 Ctime T₀ Qt) :
    localGapResidualAtEightRadiusWithSelectedCutoffs F q ε C1 C2 Ctime T₀ Qt :=
  ⟨h.1, exists_cutoffRecords_and_forall_subseq_depthExtendable_of_timeDerivativeDriverResidualEstimateWithCurvatureLowerBound (Cg := 8) (by norm_num) hε hεX hεN hεle hC2 hanti hder
      hfresh records hfine (h.2 records hfine),
    forall_subseq_depthExtendable_of_timeDerivativeDriverResidualEstimateWithCurvatureLowerBound (Cg := 8) (by norm_num) hε hεX hεN hεle hC2 hanti hder
      hfresh records hfine (h.2 records hfine)⟩

def driverResidualWithSpatialWitnessCeilingAndTruncatedDerivativeBound
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (ε C1 C2 : ℝ)
    (Ctime : ℝ≥0) (T₀ Qt : ℕ → ℝ) : Prop :=
  (SurgeryParamCompat q 2) ∧
  ∀ records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q,
    (∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale) →
    timeDerivativeDriverResidualEstimateWithCurvatureLowerBound F q records 8 ε C1 C2 Ctime (LongTime.p6FineEta ε)
      (LongTime.coarseSpatialWitnessCeiling.{u} (LongTime.p6FineEta ε)) (LongTime.coarseSpatialWitnessCeiling.{u} (LongTime.p6FineEta ε))
      (LongTime.coarseSpatialWitnessCeiling.{u} (LongTime.p6FineEta ε)).toNNReal T₀ Qt

theorem driver_and_depth_residual_with_spatial_witness_ceiling_of_driver_residual_with_truncated_derivative_bound {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (hε : 0 < ε) (hεX : ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u}) (hεN : ε ≤ Surgery.Topology.crossingNeckAccuracy.{u})
    (hεle : ε ≤ Surgery.Topology.coneAccuracy) (hC2 : 0 ≤ C2)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      PickedBallKappaSeed.KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
        (F.tower.history n).toHistory)
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hfine :
      ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale)
    (h : driverResidualWithSpatialWitnessCeilingAndTruncatedDerivativeBound F q ε C1 C2 Ctime T₀ Qt) :
    localGapDepthExtensionResidualAtEightRadiusWithSpatialWitnessCeiling F q ε C1 C2 Ctime T₀ Qt :=
  ⟨h.1, exists_cutoffRecords_and_forall_subseq_depthExtendable_of_timeDerivativeDriverResidualEstimateWithCurvatureLowerBound (Cg := 8) (by norm_num) hε hεX hεN hεle hC2 hanti hder
      hfresh records hfine (h.2 records hfine),
    forall_subseq_depthExtendable_of_timeDerivativeDriverResidualEstimateWithCurvatureLowerBound (Cg := 8) (by norm_num) hε hεX hεN hεle hC2 hanti hder
      hfresh records hfine (h.2 records hfine)⟩


end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
