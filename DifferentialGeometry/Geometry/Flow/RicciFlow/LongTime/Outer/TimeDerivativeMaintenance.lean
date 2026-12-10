module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfNarrowTuple
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.BlockStepDefs
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport

public section

section BlockStepConstructionSource

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open Set Filter
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem blockStep_of_astraStepShape {pBase : CutoffParameters} {C : ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (j : ℕ)
    (hshape : ∀ X : BlockState pBase C P g j, X.DistanceData Cdist →
      ∃ ℓ : BlockLookahead X,
        ℓ.nextClass.HasReserveQuality Dstar εReserve ∧ ℓ.nextClass.HasDistanceExtension Cdist ∧
        0 < ℓ.rNext ∧ ℓ.rNext ≤ X.radius ∧ ℓ.nextClass.Qall ≤ (ℓ.rNext ^ 2)⁻¹ ∧
        ℓ.rNext * Real.sqrt ℓ.nextClass.Qall ≤ 100 * cMax ∧
        ∀ (εcut Dcut : ℝ) (mcut : ℕ), 0 < εcut → 0 < Dcut →
        ∀ accuracyCap : ℝ, 0 < accuracyCap →
          ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d ≤ X.parameters.delta (preparedSpatialHorizon j) ∧
            d ≤ accuracyCap ∧
          ∃ Y : BlockState pBase C P g (j + 1),
            Y.radius = ℓ.rNext ∧ Y.shift = X.history.time (Fin.last X.history.eventCount) ∧
            Y.offset = X.history.eventCount ∧
            Y.nativeStage = X.native.stage (Fin.last X.native.eventCount) ∧
            HEq Y.nativeMetric (X.native.initialMetric (Fin.last X.native.eventCount)) ∧
            HEq Y.prepared ℓ.nextClass ∧ Y.DistanceData Cdist ∧
            History.PreparedSpatialSuccessor X Y ((5 / 6 : ℝ) * 3 ^ j) (1 / ((j : ℝ) + 2)) d ∧
            Nonempty (History.PreparedSpatial.PreparedSpatialStepRetention X Y d (1 / ((j : ℝ) + 2)) εcut Dcut mcut))
    (hderiv : ∀ (X : BlockState pBase C P g j) (Y : BlockState pBase C P g (j + 1))
      (ℓ : BlockLookahead X) (req : BlockRequest) (d : ℝ),
      Inv Cdist cMax Dstar εReserve X → PhysicalExtension X Y ℓ req d →
      TimeDerivativeControl Y) :
    BlockStep pBase C P g Cdist cMax Dstar εReserve j := by
  intro X hX
  obtain ⟨ℓ, hres, hdist, hr, hrle, hQ, hfit, make⟩ := hshape X hX.distance
  refine ⟨ℓ, lookaheadReady_of_class ℓ hr hrle hQ hfit hres hdist, ?_⟩
  intro req hreq
  obtain ⟨d, hd, hd1, -, hdcap, Y, hrad, hshift, hoff, hstage, hmetric, hprep, hYdist, hsucc,
    hret⟩ := make req.epsCut req.Dcut req.mcut hreq.epsCut_pos hreq.Dcut_pos req.accuracyCap
      hreq.cap_pos
  have hPE : PhysicalExtension X Y ℓ req d :=
    ⟨hsucc, hd, hd1, hdcap, hshift, hoff, hstage, hmetric, hrad, hprep, hret⟩
  obtain ⟨hQall, hRes⟩ := preparedClass_heq_transport hstage hmetric
    (congrArg (fun s => (3 : ℝ) ^ (j + 1) - s) hshift) hprep Dstar εReserve
  refine ⟨Y, d, hPE, ⟨?_, hRes.mpr hres, hYdist, hderiv X Y ℓ req d hX hPE⟩⟩
  rw [hrad, hQall]
  exact hfit

theorem a12_of_blockSteps (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (pBase : CutoffParameters) (C : ClosedBirthConstants)
    (Cdist : ℝ≥0) (cMax Dstar εReserve : ℝ)
    (X₀ : BlockState pBase C P g 0) (hX₀ : Inv Cdist cMax Dstar εReserve X₀)
    (hhist : X₀.history = RetainedCoreHistory.atZero P g) (hrad : X₀.radius ≤ 1)
    (hstep : ∀ j, BlockStep pBase C P g Cdist cMax Dstar εReserve j)
    (hS8 : ∀ T : BlockTower pBase C P g Cdist cMax Dstar εReserve, T.block 0 = X₀ →
      ∀ F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g, F.tower = T.toChain.tower →
        LargerBallScalarLargeSupply F (chainDiagonal T.toChain).delta
          (diagonalAccuracy (chainDiagonal T.toChain).delta)) :
    (∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Set.Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ) := by
  obtain ⟨T, hT, -⟩ := exists_chain_of_blockSteps hstep X₀ hX₀ hhist hrad
  exact exists_surgery_with_decaying_accuracy_of_someChain P g
    ⟨pBase, C, T.toChain, hS8 T hT⟩

theorem a12_of_preparedBase (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (pBase : CutoffParameters) (C : ClosedBirthConstants)
    (Cdist : ℝ≥0) (cMax Dstar εReserve : ℝ) (hcMax : 0 < cMax)
    (prepared : History.ClosedBirthPreparedClass pBase C P g 1) (hbase : prepared.parameters = pBase)
    (hprepared : prepared.HasDistanceExtension Cdist)
    (hres : prepared.HasReserveQuality Dstar εReserve)
    (hstep : ∀ j, BlockStep pBase C P g Cdist cMax Dstar εReserve j)
    (hS8 : ∀ T : BlockTower pBase C P g Cdist cMax Dstar εReserve,
      ∀ F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g, F.tower = T.toChain.tower →
        LargerBallScalarLargeSupply F (chainDiagonal T.toChain).delta
          (diagonalAccuracy (chainDiagonal T.toChain).delta)) :
    (∃ (δ : ℝ → ℝ) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g),
      AntitoneOn δ (Set.Ici 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε) ∧
      hasAnalyticAdmissibility F δ) := by
  obtain ⟨X₀, hX₀, hhist, hrad⟩ :=
    exists_inv_base Cdist cMax Dstar εReserve hcMax prepared hbase hprepared hres
  exact a12_of_blockSteps P g pBase C Cdist cMax Dstar εReserve X₀ hX₀ hhist hrad hstep
    fun T _ => hS8 T

end DifferentialGeometry.RicciFlow.LongTime
end
end BlockStepConstructionSource

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatial (event_samePresentation_of_prefix)
open DifferentialGeometry.RicciFlow.Surgery (overlapCastPoint overlapCastPoint_heq)
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (metricScalarAt_eq_of_heq)

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem derivative_bound_on_prefix {j : ℕ}
    {X : BlockState pBase C P g j} {Y : BlockState pBase C P g (j + 1)}
    {activation eta d : ℝ} (hX : TimeDerivativeControl X)
    (hsucc : History.PreparedSpatialSuccessor X Y activation eta d)
    (k : Fin (Y.history.eventCount + 1)) (hk : k.val < X.offset)
    (y : (Y.history.stage k).Carrier) (s : ℝ)
    (hs : s ∈ Ioo (Y.history.time k) (Y.history.toHistory.stageEndTime k))
    (hscalar : (X.radius ^ 2)⁻¹ <
      metricScalarAt (Y.history.toHistory.stageMetric k s) y) :
    |derivWithin (fun v => metricScalarAt (Y.history.toHistory.stageMetric k v) y)
      (Iic s) s| ≤
      C.Ctime * metricScalarAt (Y.history.toHistory.stageMetric k s) y ^ 2 := by
  have hcount := X.affine.count_eq
  have hkOld : k.val < X.history.eventCount := by omega
  let iOld : Fin X.history.eventCount := ⟨k.val, hkOld⟩
  let iFull : Fin Y.history.eventCount := iOld.castLE hsucc.count_le
  have hkFull : k = iFull.castSucc := Fin.ext rfl
  have hPresent := event_samePresentation_of_prefix hsucc.initial_prefix.1 hsucc.count_le iOld
  have hStage : Y.history.stage k = X.history.stage iOld.castSucc :=
    (congrArg Y.history.stage hkFull).trans hPresent.incomingStage_eq
  have hTime : Y.history.toHistory.time k = X.history.toHistory.time iOld.castSucc := by
    rw [hkFull]
    exact hPresent.leftTime_eq
  have hEnd : Y.history.toHistory.stageEndTime k =
      X.history.toHistory.stageEndTime iOld.castSucc := by
    rw [hkFull, Y.history.toHistory.stageEndTime_castSucc,
      X.history.toHistory.stageEndTime_castSucc]
    exact hPresent.eventTime_eq
  have hsX : s ∈ Ioo (X.history.time iOld.castSucc)
      (X.history.toHistory.stageEndTime iOld.castSucc) := by
    rw [← hEnd]
    refine ⟨?_, hs.2⟩
    change X.history.toHistory.time iOld.castSucc < s
    rw [← hTime]
    exact hs.1
  let z := overlapCastPoint hStage y
  have hPoint : HEq y z := (overlapCastPoint_heq hStage y).symm
  have hMetric (u : ℝ)
      (hu : u ∈ Ioo (Y.history.time k) (Y.history.toHistory.stageEndTime k)) :
      HEq (Y.history.toHistory.stageMetric k u)
        (X.history.toHistory.stageMetric iOld.castSucc u) := by
    have hPrefix := hPresent.incomingMetric_heq u
      (by simpa only [hkFull, Y.history.toHistory.stageEndTime_castSucc] using
        (show u ∈ Ico (Y.history.time k) (Y.history.toHistory.stageEndTime k) from
          ⟨hu.1.le, hu.2⟩))
    have hY : HEq (Y.history.toHistory.stageMetric k u)
        ((Y.history.toHistory.event iFull).incoming.flow.metric u) := by
      rw [hkFull, EventData.ObservedHistory.stageMetric_castSucc_apply]
    have hXe : HEq (X.history.toHistory.stageMetric iOld.castSucc u)
        ((X.history.toHistory.event iOld).incoming.flow.metric u) := by
      rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact hY.trans (hPrefix.trans hXe.symm)
  have hGerm : (fun v => metricScalarAt (Y.history.toHistory.stageMetric k v) y) =ᶠ[𝓝 s]
      (fun v => metricScalarAt (X.history.toHistory.stageMetric iOld.castSucc v) z) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact metricScalarAt_eq_of_heq hStage (hMetric u hu) hPoint
  have hscalarX : (X.radius ^ 2)⁻¹ <
      metricScalarAt (X.history.toHistory.stageMetric iOld.castSucc s) z := by
    rw [← hGerm.eq_of_nhds]
    exact hscalar
  have hBound := hX iOld.castSucc z s hsX hscalarX
  rw [hGerm.derivWithin_eq_of_nhds, hGerm.eq_of_nhds]
  exact hBound

theorem timeDerivativeControl_of_retention {j : ℕ}
    {X : BlockState pBase C P g j} {Y : BlockState pBase C P g (j + 1)}
    {activation eta d εcut Dcut : ℝ} {mcut : ℕ}
    (hX : TimeDerivativeControl X)
    (hsucc : History.PreparedSpatialSuccessor X Y activation eta d)
    (hshift : Y.shift = X.history.time (Fin.last X.history.eventCount))
    (hoffset : Y.offset = X.history.eventCount)
    (W : History.PreparedSpatial.PreparedSpatialStepRetention X Y d eta εcut Dcut mcut) :
    TimeDerivativeControl Y := by
  intro k y s hs hscalar
  have hr : (X.radius ^ 2)⁻¹ ≤ (Y.radius ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos Y.radius_pos 2) (pow_le_pow_left₀ Y.radius_pos.le hsucc.radius_le 2)
  by_cases hk : X.offset ≤ k.val
  · exact W.derivative_bound_on_old_native_tail hsucc hshift hoffset k hk y s hs
      (hr.trans_lt hscalar)
  · exact derivative_bound_on_prefix hX hsucc k (Nat.lt_of_not_le hk) y s hs
      (hr.trans_lt hscalar)

theorem timeDerivativeControl_of_physicalExtension {j : ℕ}
    {X : BlockState pBase C P g j} {Y : BlockState pBase C P g (j + 1)}
    {ℓ : BlockLookahead X} {req : BlockRequest} {d : ℝ}
    (hX : TimeDerivativeControl X) (hPE : PhysicalExtension X Y ℓ req d) :
    TimeDerivativeControl Y := by
  obtain ⟨W⟩ := hPE.retention
  exact timeDerivativeControl_of_retention hX hPE.successor hPE.shift_eq hPE.offset_eq W

theorem timeDerivativeControl_of_inv_physicalExtension {Cdist : ℝ≥0}
    {cMax Dstar εReserve : ℝ} {j : ℕ}
    {X : BlockState pBase C P g j} {Y : BlockState pBase C P g (j + 1)}
    {ℓ : BlockLookahead X} {req : BlockRequest} {d : ℝ}
    (hX : Inv Cdist cMax Dstar εReserve X) (hPE : PhysicalExtension X Y ℓ req d) :
    TimeDerivativeControl Y :=
  timeDerivativeControl_of_physicalExtension hX.timeDerivative hPE

theorem blockStep_of_preparedSpatialStepShape {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ} (j : ℕ)
    (hshape : ∀ X : BlockState pBase C P g j, X.DistanceData Cdist →
      ∃ ℓ : BlockLookahead X,
        ℓ.nextClass.HasReserveQuality Dstar εReserve ∧ ℓ.nextClass.HasDistanceExtension Cdist ∧
        0 < ℓ.rNext ∧ ℓ.rNext ≤ X.radius ∧ ℓ.nextClass.Qall ≤ (ℓ.rNext ^ 2)⁻¹ ∧
        ℓ.rNext * Real.sqrt ℓ.nextClass.Qall ≤ 100 * cMax ∧
        ∀ (εcut Dcut : ℝ) (mcut : ℕ), 0 < εcut → 0 < Dcut →
        ∀ accuracyCap : ℝ, 0 < accuracyCap →
          ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d ≤ X.parameters.delta (preparedSpatialHorizon j) ∧
            d ≤ accuracyCap ∧
          ∃ Y : BlockState pBase C P g (j + 1),
            Y.radius = ℓ.rNext ∧ Y.shift = X.history.time (Fin.last X.history.eventCount) ∧
            Y.offset = X.history.eventCount ∧
            Y.nativeStage = X.native.stage (Fin.last X.native.eventCount) ∧
            HEq Y.nativeMetric (X.native.initialMetric (Fin.last X.native.eventCount)) ∧
            HEq Y.prepared ℓ.nextClass ∧ Y.DistanceData Cdist ∧
            History.PreparedSpatialSuccessor X Y ((5 / 6 : ℝ) * 3 ^ j) (1 / ((j : ℝ) + 2)) d ∧
            Nonempty (History.PreparedSpatial.PreparedSpatialStepRetention X Y d (1 / ((j : ℝ) + 2)) εcut Dcut mcut)) :
    BlockStep pBase C P g Cdist cMax Dstar εReserve j :=
  blockStep_of_astraStepShape j hshape
    fun _ _ _ _ _ hX hPE => timeDerivativeControl_of_inv_physicalExtension hX hPE

end DifferentialGeometry.RicciFlow.LongTime
