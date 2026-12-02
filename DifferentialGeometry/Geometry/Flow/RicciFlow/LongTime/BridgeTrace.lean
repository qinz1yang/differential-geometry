module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BridgeIooF
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MacroWholeBallFromBufferedTrace
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SliceSeeds

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem top_scalar {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (s : RegularSlice F.observation) (q' : (s.history.stageAt (sliceTop s)).Carrier)
    (q : s.stage.Carrier) (hq : HEq q' q) :
    metricScalarAt s.metric q = metricScalarAt ((sliceTowerHistory s).stageMetric
      ((sliceTowerHistory s).activeStage (sliceTowerTime s)) (sliceTowerTime s))
      (restrictPoint (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s) q') := by
  have hact : s.history.activeStage (sliceTop s) = Fin.last s.history.eventCount :=
    s.history.activeStage_at_horizon
  have hstage : s.stage = (sliceTowerHistory s).stageAt
      (restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s)) :=
    (congrArg s.history.stage hact.symm).trans
      ((sliceTowerHistory s).restrict_stageAt (sliceTowerTime s) (sliceTop s))
  have h1 : HEq s.metric (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) := by
    rw [hact]; exact HEq.rfl
  have hmetric := h1.trans
    ((sliceTowerHistory s).restrict_sliceMetric (sliceTowerTime s) (sliceTop s))
  exact DifferentialGeometry.RicciFlow.LongTime.metricScalarAt_heq hstage hmetric (x := q) (y := _)
    (hq.symm.trans (restrictPoint_heq _ _ _ q').symm)

theorem toRestriction_point_heq (H : ObservedHistory.{u}) (cut : Icc (0 : ℝ) H.horizon)
    {a t : Icc (0 : ℝ) (H.restrict cut).horizon} {hat : a ≤ t}
    {x : ((H.restrict cut).stageAt t).Carrier}
    (A : BackwardPointTrace H (H.activeStage (restrictTime H cut a))
      (H.activeStage (restrictTime H cut t))
      (H.activeStage_mono (show restrictTime H cut a ≤ restrictTime H cut t from hat))
      (restrictPoint H cut t x))
    (v : Icc (0 : ℝ) (H.restrict cut).horizon) (hav : a ≤ v) (hvt : v ≤ t) :
    HEq ((traceAtToRestriction H cut (hat := hat) A).point ((H.restrict cut).activeStage v)
        ((H.restrict cut).activeStage_mono hav) ((H.restrict cut).activeStage_mono hvt))
      (A.point (H.activeStage (restrictTime H cut v))
        (H.activeStage_mono (show restrictTime H cut a ≤ restrictTime H cut v from hav))
        (H.activeStage_mono (show restrictTime H cut v ≤ restrictTime H cut t from hvt))) := by
  have hA : traceAtOfRestriction H cut (hat := hat)
      (traceAtToRestriction H cut (hat := hat) A) = A := Subsingleton.elim _ _
  have h := traceAtOfRestriction_point_heq H cut (hat := hat)
    (traceAtToRestriction H cut (hat := hat) A) v hav hvt
  rw [hA] at h
  exact h.symm

theorem toRestriction_scalar (H : ObservedHistory.{u}) (cut : Icc (0 : ℝ) H.horizon)
    {a t : Icc (0 : ℝ) (H.restrict cut).horizon} {hat : a ≤ t}
    {x : ((H.restrict cut).stageAt t).Carrier}
    (A : BackwardPointTrace H (H.activeStage (restrictTime H cut a))
      (H.activeStage (restrictTime H cut t))
      (H.activeStage_mono (show restrictTime H cut a ≤ restrictTime H cut t from hat))
      (restrictPoint H cut t x))
    (v : Icc (0 : ℝ) (H.restrict cut).horizon) (hav : a ≤ v) (hvt : v ≤ t) :
    metricScalarAt ((H.restrict cut).stageMetric ((H.restrict cut).activeStage v) v)
      ((traceAtToRestriction H cut (hat := hat) A).point ((H.restrict cut).activeStage v)
        ((H.restrict cut).activeStage_mono hav) ((H.restrict cut).activeStage_mono hvt)) =
    metricScalarAt (H.stageMetric (H.activeStage (restrictTime H cut v))
        (restrictTime H cut v))
      (A.point (H.activeStage (restrictTime H cut v))
        (H.activeStage_mono (show restrictTime H cut a ≤ restrictTime H cut v from hav))
        (H.activeStage_mono (show restrictTime H cut v ≤ restrictTime H cut t from hvt))) :=
  DifferentialGeometry.RicciFlow.LongTime.metricScalarAt_heq (H.restrict_stageAt cut v) (H.restrict_sliceMetric cut v)
    (toRestriction_point_heq H cut A v hav hvt)

end DifferentialGeometry.RicciFlow.LongTime
