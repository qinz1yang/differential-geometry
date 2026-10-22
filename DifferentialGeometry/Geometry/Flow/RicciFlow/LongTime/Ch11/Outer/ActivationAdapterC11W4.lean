import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Outer.TimeDerivativeMaintenanceC11W3
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.EnhancedSuppliesFromAstraC11P2
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialDiagonalDerivativePortC11P

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : OrientedThreeStage.{u}} {g : P.Metric}

theorem derivative_bound_old_threshold_of_retention_C11W4 {j : ℕ}
    {X : BlockState_C11W pBase C P g j} {Y : BlockState_C11W pBase C P g (j + 1)}
    {activation eta d εcut Dcut : ℝ} {mcut : ℕ}
    (hX : TimeDerivativeControl_C11W X)
    (hsucc : PreparedSpatialSuccessor X Y activation eta d)
    (hshift : Y.shift = X.history.time (Fin.last X.history.eventCount))
    (hoffset : Y.offset = X.history.eventCount)
    (W : PreparedSpatialStepRetention X Y d eta εcut Dcut mcut)
    (k : Fin (Y.history.eventCount + 1)) (y : (Y.history.stage k).Carrier) (s : ℝ)
    (hs : s ∈ Ioo (Y.history.time k) (Y.history.toHistory.stageEndTime k))
    (hscalar : (X.radius ^ 2)⁻¹ <
      metricScalarAt (Y.history.toHistory.stageMetric k s) y) :
    |derivWithin (fun v => metricScalarAt (Y.history.toHistory.stageMetric k v) y)
      (Iic s) s| ≤
      C.Ctime * metricScalarAt (Y.history.toHistory.stageMetric k s) y ^ 2 := by
  by_cases hk : X.offset ≤ k.val
  · exact W.derivative_bound_on_old_native_tail hsucc hshift hoffset k hk y s hs hscalar
  · exact derivative_bound_on_prefix_C11W3 hX hsucc k (Nat.lt_of_not_le hk) y s hs hscalar

theorem timeDerivativeControl_of_old_threshold_C11W4 {j : ℕ}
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
  exact derivative_bound_old_threshold_of_retention_C11W4 hX hsucc hshift hoffset W k y s hs
    (hr.trans_lt hscalar)

theorem diagonal_neckRadius_of_prefix_C11W4 (S : PreparedSpatialChain pBase C P g)
    (q : CutoffParameters)
    (hpref : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ),
      q.neckRadius t = (S.observation n).parameters.neckRadius t) :
    ∀ v : ℝ, 0 ≤ v → q.neckRadius v =
      (CutoffParameters.diagonal (fun m => (S.observation m).parameters)).neckRadius v :=
  fun v hv => hpref (Nat.ceil v) v ⟨hv, Nat.le_ceil v⟩

theorem timeDerivativeSupply_of_blockTower_C11W4 {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (T : BlockTower_C11W pBase C P g Cdist cMax Dstar εReserve)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (hTower : F.tower = T.toChain.tower)
    (q : CutoffParameters) (hanti : AntitoneOn q.neckRadius (Ici 0))
    (hpref : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (n : ℝ),
      q.neckRadius t = (T.toChain.observation n).parameters.neckRadius t) :
    TimeDerivativeSupply_C11E F q.neckRadius C.Ctime :=
  timeDerivativeSupply_of_diagonal_C11P2 F q.neckRadius C.Ctime
    (PreparedSpatialChain.scalar_time_derivative_at_diagonal_threshold T.toChain
      (fun m => (T.request m).epsCut) (fun m => (T.request m).Dcut)
      (fun m => (T.request m).mcut) (fun m => Classical.choice (T.extension m).retention)
      (fun m => (T.extension m).shift_eq) (fun m => (T.extension m).offset_eq)
      F hTower q hanti (diagonal_neckRadius_of_prefix_C11W4 T.toChain q hpref))

end DifferentialGeometry.RicciFlow.LongTime
