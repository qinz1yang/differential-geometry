module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DepthExtendability
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidualWithSpatialWitnessCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidual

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

def driverResidualWithSlabDerivativeBound
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (ε C1 C2 : ℝ)
    (Ctime : ℝ≥0) (T₀ Qt : ℕ → ℝ) : Prop :=
  (LongTime.SurgeryParamCompat q 2) ∧
  ∀ records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q,
    (∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale) →
    LongTime.driverResidualWithCurvatureThreshold F q records 8 ε C1 C2 Ctime (LongTime.p6FineEta ε)
      (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε)) (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε))
      (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε)).toNNReal T₀ Qt

theorem driver_and_depth_residual_of_driver_residual_with_slab_derivative_bound {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (hε : 0 < ε) (hεX : ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u}) (hεN : ε ≤ Surgery.Topology.crossingNeckAccuracy.{u})
    (hεle : ε ≤ Surgery.Topology.coneAccuracy) (hC2 : 0 ≤ C2)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      LongTime.PickedBallKappaSeed.KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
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
    (h : driverResidualWithSlabDerivativeBound F q ε C1 C2 Ctime T₀ Qt) :
    localGapResidualAtEightRadiusWithSelectedCutoffs F q ε C1 C2 Ctime T₀ Qt := by
  have hCg8 : (4 : ℝ) ≤ 8 := by norm_num
  have hres := h.2 records hfine
  have hDrvJ := LongTime.hDrvJ_of_drvRes_Cg (Cg := 8) hCg8 hε hεX hεN hεle hC2 hanti hder
    hfresh records hfine hres
  have hDext := LongTime.hDext_of_drvRes_Cg (Cg := 8) hCg8 hε hεX hεN hεle hC2 hanti hder
    hfresh records hfine hres
  exact ⟨h.1, hDrvJ, hDext⟩

def driverResidualWithSpatialWitnessCeilingAndSlabDerivativeBound
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (q : Surgery.Topology.CutoffParameters) (ε C1 C2 : ℝ)
    (Ctime : ℝ≥0) (T₀ Qt : ℕ → ℝ) : Prop :=
  (LongTime.SurgeryParamCompat q 2) ∧
  ∀ records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q,
    (∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale) →
    LongTime.driverResidualWithCurvatureThreshold F q records 8 ε C1 C2 Ctime (LongTime.p6FineEta ε)
      (LongTime.coarseSpatialWitnessCeiling.{u} (LongTime.p6FineEta ε)) (LongTime.coarseSpatialWitnessCeiling.{u} (LongTime.p6FineEta ε))
      (LongTime.coarseSpatialWitnessCeiling.{u} (LongTime.p6FineEta ε)).toNNReal T₀ Qt

theorem driver_and_depth_residual_with_spatial_witness_ceiling_of_driver_residual_with_slab_derivative_bound {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime : ℝ≥0} {T₀ Qt : ℕ → ℝ}
    (hε : 0 < ε) (hεX : ε ≤ Surgery.Topology.crossingWindowNeckAccuracy.{u}) (hεN : ε ≤ Surgery.Topology.crossingNeckAccuracy.{u})
    (hεle : ε ≤ Surgery.Topology.coneAccuracy) (hC2 : 0 ≤ C2)
    (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hder : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeSupply F q.neckRadius Ctime)
    (hfresh : ∀ A : ℝ, 0 < A → ∃ κ : ℝ, 0 < κ ∧ ∃ Tf : ℝ, ∀ n,
      LongTime.PickedBallKappaSeed.KappaSeedWindowFwd (fun w => q.neckRadius (4 * w / 3)) A κ Tf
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
    (h : driverResidualWithSpatialWitnessCeilingAndSlabDerivativeBound F q ε C1 C2 Ctime T₀ Qt) :
    localGapDepthExtensionResidualAtEightRadiusWithSpatialWitnessCeiling F q ε C1 C2 Ctime T₀ Qt := by
  have hCg8 : (4 : ℝ) ≤ 8 := by norm_num
  have hres := h.2 records hfine
  have hDrvJ := LongTime.hDrvJ_of_drvRes_Cg (Cg := 8) hCg8 hε hεX hεN hεle hC2 hanti hder
    hfresh records hfine hres
  have hDext := LongTime.hDext_of_drvRes_Cg (Cg := 8) hCg8 hε hεX hεN hεle hC2 hanti hder
    hfresh records hfine hres
  exact ⟨h.1, hDrvJ, hDext⟩


end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
