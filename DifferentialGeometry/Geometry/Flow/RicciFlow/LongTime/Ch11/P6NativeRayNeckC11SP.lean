import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch12.SliceSeeds_CX2

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {P : OrientedThreeStage.{u}} {g : P.Metric}

def SliceTowerTraceAt_C11SP (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (s : RegularSlice F.observation) (k : ℕ)
    (t : Icc (0 : ℝ) (F.tower.history k).toHistory.horizon) : Prop :=
  s.stage = (F.tower.history k).toHistory.stageAt t ∧
    HEq s.metric ((F.tower.history k).toHistory.stageMetric
      ((F.tower.history k).toHistory.activeStage t) t) ∧
    ∀ (x : s.stage.Carrier) (y : ((F.tower.history k).toHistory.stageAt t).Carrier),
      HEq x y → ∀ ρ τ K : ℝ,
        (∀ xt : (s.history.stageAt ⟨s.time, s.positive.le, le_rfl⟩).Carrier, HEq xt x →
          s.history.isTracedRegion ⟨s.time, s.positive.le, le_rfl⟩ xt ρ τ K) →
        (F.tower.history k).toHistory.isTracedRegion t y ρ τ K

theorem slice_activeStage_top_C11SP {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (s : RegularSlice F.observation) :
    s.history.activeStage ⟨s.time, s.positive.le, le_rfl⟩ = Fin.last s.history.eventCount :=
  s.history.activeStage_at_horizon

theorem slice_stageAt_top_C11SP {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (s : RegularSlice F.observation) :
    s.history.stageAt ⟨s.time, s.positive.le, le_rfl⟩ = s.stage :=
  congrArg s.history.stage (slice_activeStage_top_C11SP s)

theorem slice_metric_top_heq_C11SP {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (s : RegularSlice F.observation) :
    HEq (s.history.stageMetric (s.history.activeStage ⟨s.time, s.positive.le, le_rfl⟩) s.time)
      s.metric := by
  have h := slice_activeStage_top_C11SP s
  change HEq (s.history.stageMetric (s.history.activeStage ⟨s.time, s.positive.le, le_rfl⟩)
    s.time) (s.history.stageMetric (Fin.last s.history.eventCount) s.time)
  rw [h]

theorem sliceTowerTraceAt_ceil_C11SP (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (s : RegularSlice F.observation) (k : ℕ) (hk : k = Nat.ceil s.time)
    (t : Icc (0 : ℝ) (F.tower.history k).toHistory.horizon) (ht : (t : ℝ) = s.time) :
    SliceTowerTraceAt_C11SP F s k t := by
  subst hk
  let H : ObservedHistory.{u} := LongTime.sliceTowerHistory_CX2 s
  let cut := LongTime.sliceTowerTime_CX2 s
  let top : Icc (0 : ℝ) (H.restrict cut).horizon := ⟨s.time, s.positive.le, le_rfl⟩
  have htt : t = LongTime.restrictTime_CX2 H cut top := Subtype.ext ht
  subst htt
  have hZ1 : s.stage = (H.restrict cut).stageAt top := (slice_stageAt_top_C11SP s).symm
  have hZ2 : (H.restrict cut).stageAt top = H.stageAt (LongTime.restrictTime_CX2 H cut top) :=
    H.restrict_stageAt cut top
  refine ⟨hZ1.trans hZ2, ?_, ?_⟩
  · exact (slice_metric_top_heq_C11SP s).symm.trans (H.restrict_sliceMetric cut top)
  · intro x y hxy ρ τ K htr
    let xt : ((H.restrict cut).stageAt top).Carrier :=
      cast (congrArg OrientedThreeStage.Carrier hZ1) x
    have hxt : HEq xt x := cast_heq _ _
    have hs := htr xt hxt
    have hr := (LongTime.isTracedRegion_restrict_iff_CX2 H cut top xt ρ τ K).mp hs
    have hy : LongTime.restrictPoint_CX2 H cut top xt = y :=
      eq_of_heq ((LongTime.restrictPoint_heq_CX2 H cut top xt).trans (hxt.trans hxy))
    rw [hy] at hr
    exact hr

theorem tower_isTracedRegion_of_slice_ceil_C11SP (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
    (s : RegularSlice F.observation)
    (t : Icc (0 : ℝ) (F.tower.history (Nat.ceil s.time)).toHistory.horizon)
    (ht : (t : ℝ) = s.time) (x : s.stage.Carrier)
    (y : ((F.tower.history (Nat.ceil s.time)).toHistory.stageAt t).Carrier) (hxy : HEq x y)
    {ρ τ K : ℝ}
    (htr : ∀ xt : (s.history.stageAt ⟨s.time, s.positive.le, le_rfl⟩).Carrier, HEq xt x →
      s.history.isTracedRegion ⟨s.time, s.positive.le, le_rfl⟩ xt ρ τ K) :
    (F.tower.history (Nat.ceil s.time)).toHistory.isTracedRegion t y ρ τ K :=
  (sliceTowerTraceAt_ceil_C11SP F s _ rfl t ht).2.2 x y hxy ρ τ K htr

end DifferentialGeometry.RicciFlow.LongTime

end
