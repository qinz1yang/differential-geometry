import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Outer.BlockStepDefsC11W
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Outer.BlockStepConsumerC11W
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStepDerivative

set_option autoImplicit false

noncomputable section

open private event_samePresentation_of_prefix from
  DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStepDerivative
open private overlapCastPoint overlapCastPoint_heq overlap_scalar_eq from
  DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.SpatialWitnessTransport

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem derivative_bound_on_prefix_C11W3 {j : ℕ}
    {X : BlockState_C11W pBase C P g j} {Y : BlockState_C11W pBase C P g (j + 1)}
    {activation eta d : ℝ} (hX : TimeDerivativeControl_C11W X)
    (hsucc : PreparedSpatialSuccessor X Y activation eta d)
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
        ((Y.history.toHistory.event iFull).incoming.flow.base.metric u) := by
      rw [hkFull, ObservedHistory.stageMetric_castSucc_apply]
    have hXe : HEq (X.history.toHistory.stageMetric iOld.castSucc u)
        ((X.history.toHistory.event iOld).incoming.flow.base.metric u) := by
      rw [ObservedHistory.stageMetric_castSucc_apply]
    exact hY.trans (hPrefix.trans hXe.symm)
  have hGerm : (fun v => metricScalarAt (Y.history.toHistory.stageMetric k v) y) =ᶠ[𝓝 s]
      (fun v => metricScalarAt (X.history.toHistory.stageMetric iOld.castSucc v) z) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact overlap_scalar_eq hStage (hMetric u hu) hPoint
  have hscalarX : (X.radius ^ 2)⁻¹ <
      metricScalarAt (X.history.toHistory.stageMetric iOld.castSucc s) z := by
    rw [← hGerm.eq_of_nhds]
    exact hscalar
  have hBound := hX iOld.castSucc z s hsX hscalarX
  rw [hGerm.derivWithin_eq_of_nhds, hGerm.eq_of_nhds]
  exact hBound

theorem timeDerivativeControl_of_retention_C11W3 {j : ℕ}
    {X : BlockState_C11W pBase C P g j} {Y : BlockState_C11W pBase C P g (j + 1)}
    {activation eta d εcut Dcut : ℝ} {mcut : ℕ}
    (hX : TimeDerivativeControl_C11W X)
    (hsucc : PreparedSpatialSuccessor X Y activation eta d)
    (hshift : Y.shift = X.history.time (Fin.last X.history.eventCount))
    (hoffset : Y.offset = X.history.eventCount)
    (W : PreparedSpatialStepRetention X Y d eta εcut Dcut mcut) :
    TimeDerivativeControl_C11W Y := by
  intro k y s hs hscalar
  have hr : (X.radius ^ 2)⁻¹ ≤ (Y.radius ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos Y.radius_pos 2) (pow_le_pow_left₀ Y.radius_pos.le hsucc.radius_le 2)
  by_cases hk : X.offset ≤ k.val
  · exact W.derivative_bound_on_old_native_tail hsucc hshift hoffset k hk y s hs
      (hr.trans_lt hscalar)
  · exact derivative_bound_on_prefix_C11W3 hX hsucc k (Nat.lt_of_not_le hk) y s hs
      (hr.trans_lt hscalar)

theorem timeDerivativeControl_of_physicalExtension_C11W3 {j : ℕ}
    {X : BlockState_C11W pBase C P g j} {Y : BlockState_C11W pBase C P g (j + 1)}
    {ℓ : BlockLookahead_C11W X} {req : BlockRequest_C11W} {d : ℝ}
    (hX : TimeDerivativeControl_C11W X) (hPE : PhysicalExtension_C11W X Y ℓ req d) :
    TimeDerivativeControl_C11W Y := by
  obtain ⟨W⟩ := hPE.retention
  exact timeDerivativeControl_of_retention_C11W3 hX hPE.successor hPE.shift_eq hPE.offset_eq W

theorem timeDerivativeControl_of_inv_physicalExtension_C11W3 {Cdist : ℝ≥0}
    {cMax Dstar εReserve : ℝ} {j : ℕ}
    {X : BlockState_C11W pBase C P g j} {Y : BlockState_C11W pBase C P g (j + 1)}
    {ℓ : BlockLookahead_C11W X} {req : BlockRequest_C11W} {d : ℝ}
    (hX : Inv_C11W Cdist cMax Dstar εReserve X) (hPE : PhysicalExtension_C11W X Y ℓ req d) :
    TimeDerivativeControl_C11W Y :=
  timeDerivativeControl_of_physicalExtension_C11W3 hX.timeDerivative hPE

theorem blockStep_of_astraStepShape_C11W3 {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ} (j : ℕ)
    (hshape : ∀ X : BlockState_C11W pBase C P g j, X.DistanceData Cdist →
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
            Nonempty (PreparedSpatialStepRetention X Y d (1 / ((j : ℝ) + 2)) εcut Dcut mcut)) :
    BlockStep_C11W pBase C P g Cdist cMax Dstar εReserve j :=
  blockStep_of_astraStepShape_C11W j hshape
    fun _ _ _ _ _ hX hPE => timeDerivativeControl_of_inv_physicalExtension_C11W3 hX hPE

end DifferentialGeometry.RicciFlow.LongTime
