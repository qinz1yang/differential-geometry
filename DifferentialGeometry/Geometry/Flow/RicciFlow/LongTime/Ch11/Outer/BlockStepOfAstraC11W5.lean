import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Outer.TimeDerivativeMaintenanceC11W3
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStep
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialProvidersPortC11P
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.ClosedBirthConstantsStrongC12X

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hshape_of_astra_C11W5 (Dstar εReserve : ℝ) (hDstar : 0 < Dstar)
    (hεReserve : 0 < εReserve) (Cdist : ℝ≥0) {pBase : CutoffParameters}
    {C : ClosedBirthConstants} (cMax : ℝ) (hcMax : 0 < cMax)
    (prepareClass : PreparedDistanceClassProvider.{u} pBase.fixed pBase.recenterConstant Cdist)
    (analytic :
      ∀ (P : OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
      ∃ (qcan qs Qbirth δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
        0 < qcan ∧ qcan ≤ qs ∧ qs ≤ C.Cs * qcan ∧
        max 1 (max qcan qs) ≤ Qbirth ∧
        0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
      ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (K : RetainedCoreHistory.{u}) (_I : InitialIdentification P g K.toHistory)
        (p : CutoffParameters) (records : ∀ i, GeometricCutoffRecord K.toHistory i p),
        K.horizon ≤ B → K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        K.NoncollapsedBefore κ C.epsilon K.horizon →
        NativeEstimates K C.epsilon C.C1 C.C2 C.C1s C.C2s qcan qs C.tauMin C.Ctime C.Cgrad ∧
        ∀ t : Icc (0 : ℝ) K.toHistory.horizon,
          (t : ℝ) < K.horizon → K.time (K.toHistory.activeStage t) = (t : ℝ) →
          K.toHistory.activeStage t ≠ 0 →
          ∀ y : (K.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage t))
              C.epsilon C.Cbirth (max C.Cbirth (C.Cgrad : ℝ)) y, W.capTubeHasNeckChart C.epsilon)
    {P : OrientedThreeStage.{u}} {g : P.Metric} (j : ℕ) :
    ∀ X : BlockState_C11W pBase C P g j, X.DistanceData Cdist →
      ∃ ℓ : BlockLookahead_C11W X,
        ℓ.nextClass.HasReserveQuality Dstar εReserve ∧ ℓ.nextClass.HasDistanceExtension Cdist ∧
        0 < ℓ.rNext ∧ ℓ.rNext ≤ X.radius ∧ ℓ.nextClass.Qall ≤ (ℓ.rNext ^ 2)⁻¹ ∧
        ℓ.rNext * Real.sqrt ℓ.nextClass.Qall ≤ 100 * cMax ∧
        ∀ (εcut Dcut : ℝ) (mcut : ℕ), 0 < εcut → 0 < Dcut →
        ∀ accuracyCap : ℝ, 0 < accuracyCap →
          ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d ≤ X.parameters.delta (preparedSpatialHorizon j) ∧
            d ≤ accuracyCap ∧
          ∃ Y : BlockState_C11W pBase C P g (j + 1),
            Y.radius = ℓ.rNext ∧ Y.shift = X.history.time (Fin.last X.history.eventCount) ∧
            Y.offset = X.history.eventCount ∧
            Y.nativeStage = X.native.stage (Fin.last X.native.eventCount) ∧
            HEq Y.nativeMetric (X.native.initialMetric (Fin.last X.native.eventCount)) ∧
            HEq Y.prepared ℓ.nextClass ∧ Y.DistanceData Cdist ∧
            PreparedSpatialSuccessor X Y ((5 / 6 : ℝ) * 3 ^ j) (1 / ((j : ℝ) + 2)) d ∧
            Nonempty (PreparedSpatialStepRetention X Y d (1 / ((j : ℝ) + 2)) εcut Dcut mcut) := by
  intro X hX
  obtain ⟨-, hEact, hact⟩ := blockActivation_mem_C11W j
  have hBB : (3 : ℝ) ^ j < (3 : ℝ) ^ (j + 1) := by
    have hp : (0 : ℝ) < 3 ^ j := pow_pos (by norm_num) j
    rw [pow_succ]
    linarith
  have hstep :=
    exists_prepared_spatial_step_with_quality_and_distance_scalars_and_small_test_margin_with_reserve_quality
      Dstar εReserve hDstar hεReserve Cdist pBase C cMax hcMax prepareClass analytic X hX
      (Bnext := (3 : ℝ) ^ (j + 1)) (activation := (5 / 6 : ℝ) * 3 ^ j)
      (eta := 1 / ((j : ℝ) + 2)) hBB hEact hact (by positivity)
  obtain ⟨nextClass, rNext, hres, hdist, hr, hrle, hQ, hfit, make⟩ := hstep
  refine ⟨⟨nextClass, rNext⟩, hres, hdist, hr, hrle, hQ, hfit, ?_⟩
  intro εcut Dcut mcut hε hD accuracyCap hcap
  exact (make εcut Dcut mcut hε hD).2 accuracyCap hcap

theorem blockStep_of_astra_C11W5 (Dstar εReserve : ℝ) (hDstar : 0 < Dstar)
    (hεReserve : 0 < εReserve) (Cdist : ℝ≥0) {pBase : CutoffParameters}
    {C : ClosedBirthConstants} (cMax : ℝ) (hcMax : 0 < cMax)
    (prepareClass : PreparedDistanceClassProvider.{u} pBase.fixed pBase.recenterConstant Cdist)
    (analytic :
      ∀ (P : OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
      ∃ (qcan qs Qbirth δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
        0 < qcan ∧ qcan ≤ qs ∧ qs ≤ C.Cs * qcan ∧
        max 1 (max qcan qs) ≤ Qbirth ∧
        0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
      ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (K : RetainedCoreHistory.{u}) (_I : InitialIdentification P g K.toHistory)
        (p : CutoffParameters) (records : ∀ i, GeometricCutoffRecord K.toHistory i p),
        K.horizon ≤ B → K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        K.NoncollapsedBefore κ C.epsilon K.horizon →
        NativeEstimates K C.epsilon C.C1 C.C2 C.C1s C.C2s qcan qs C.tauMin C.Ctime C.Cgrad ∧
        ∀ t : Icc (0 : ℝ) K.toHistory.horizon,
          (t : ℝ) < K.horizon → K.time (K.toHistory.activeStage t) = (t : ℝ) →
          K.toHistory.activeStage t ≠ 0 →
          ∀ y : (K.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage t))
              C.epsilon C.Cbirth (max C.Cbirth (C.Cgrad : ℝ)) y, W.capTubeHasNeckChart C.epsilon)
    {P : OrientedThreeStage.{u}} {g : P.Metric} (j : ℕ) :
    BlockStep_C11W pBase C P g Cdist cMax Dstar εReserve j :=
  blockStep_of_astraStepShape_C11W3 j
    (hshape_of_astra_C11W5 Dstar εReserve hDstar hεReserve Cdist cMax hcMax prepareClass analytic j)

theorem blockSteps_of_astra_C11W5 (Dstar εReserve : ℝ) (hDstar : 0 < Dstar)
    (hεReserve : 0 < εReserve) (Cdist : ℝ≥0) {pBase : CutoffParameters}
    {C : ClosedBirthConstants} (cMax : ℝ) (hcMax : 0 < cMax)
    (prepareClass : PreparedDistanceClassProvider.{u} pBase.fixed pBase.recenterConstant Cdist)
    (analytic :
      ∀ (P : OrientedThreeStage.{u}) (g : P.Metric) (B κ : ℝ), 0 < B → 0 < κ →
      ∃ (qcan qs Qbirth δmax ρmax εcap Dcap : ℝ) (mcap : ℕ),
        0 < qcan ∧ qcan ≤ qs ∧ qs ≤ C.Cs * qcan ∧
        max 1 (max qcan qs) ≤ Qbirth ∧
        0 < δmax ∧ 0 < ρmax ∧ 0 < εcap ∧ 0 < Dcap ∧
      ∀ (p₀ : CutoffParameters) (δbound ρbound : ℝ),
        p₀.modelAccuracy ≤ εcap → Dcap ≤ p₀.modelRadius → mcap ≤ p₀.modelOrder →
        δbound ≤ δmax → ρbound ≤ ρmax → p₀.recenterConstant * δbound ≤ 1 / 2 →
      ∀ (K : RetainedCoreHistory.{u}) (_I : InitialIdentification P g K.toHistory)
        (p : CutoffParameters) (records : ∀ i, GeometricCutoffRecord K.toHistory i p),
        K.horizon ≤ B → K.IsCanonicalCutoffRecordFamily p₀ δbound ρbound records →
        K.NoncollapsedBefore κ C.epsilon K.horizon →
        NativeEstimates K C.epsilon C.C1 C.C2 C.C1s C.C2s qcan qs C.tauMin C.Ctime C.Cgrad ∧
        ∀ t : Icc (0 : ℝ) K.toHistory.horizon,
          (t : ℝ) < K.horizon → K.time (K.toHistory.activeStage t) = (t : ℝ) →
          K.toHistory.activeStage t ≠ 0 →
          ∀ y : (K.toHistory.stageAt t).Carrier,
            Qbirth < metricScalarAt (K.initialMetric (K.toHistory.activeStage t)) y →
            ∃ W : SpatialCanonicalWitness (K.initialMetric (K.toHistory.activeStage t))
              C.epsilon C.Cbirth (max C.Cbirth (C.Cgrad : ℝ)) y, W.capTubeHasNeckChart C.epsilon)
    {P : OrientedThreeStage.{u}} {g : P.Metric} :
    ∀ j : ℕ, BlockStep_C11W pBase C P g Cdist cMax Dstar εReserve j :=
  fun j => blockStep_of_astra_C11W5 Dstar εReserve hDstar hεReserve Cdist cMax hcMax prepareClass
    analytic j

theorem exists_blockSteps_of_astra_C11W5 (Dstar εReserve : ℝ) (hDstar : 0 < Dstar)
    (hεReserve : 0 < εReserve) (cMax : ℝ) (hcMax : 0 < cMax) :
    ∃ Cdist : ℝ≥0, 1 ≤ Cdist ∧ ∃ C : ClosedBirthConstants,
    C.epsilon ≤ DifferentialGeometry.RicciFlow.Surgery.Topology.εStrong_C12X.{u} ∧
    ∀ (P : OrientedThreeStage.{u}) (g : P.Metric),
    ∃ (pBase : CutoffParameters) (prepared : ClosedBirthPreparedClass pBase C P g 1),
      prepared.parameters = pBase ∧ prepared.HasDistanceExtension Cdist ∧
      prepared.HasReserveQuality Dstar εReserve ∧
      ∀ j : ℕ, BlockStep_C11W pBase C P g Cdist cMax Dstar εReserve j := by
  obtain ⟨Cdist, hCdist, fixed, recenter, C, hεs, -, prepareClass, analytic, initial⟩ :=
    exists_closedBirthConstants_strong_C12X.{u} Dstar εReserve hDstar hεReserve
  refine ⟨Cdist, hCdist, C, hεs, fun P g => ?_⟩
  obtain ⟨pBase, prepared, -, hres, -, hfixed, hrc, hbase, hdist, -⟩ := initial P g
  have hprep : PreparedDistanceClassProvider.{u} pBase.fixed pBase.recenterConstant Cdist := by
    rw [hfixed, hrc]
    exact prepareClass
  exact ⟨pBase, prepared, hbase, hdist, hres,
    blockSteps_of_astra_C11W5 Dstar εReserve hDstar hεReserve Cdist cMax hcMax hprep analytic⟩

end DifferentialGeometry.RicciFlow.LongTime
