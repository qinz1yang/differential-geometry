module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedsEnlarge
public import DifferentialGeometry.Topology.ThreeManifold.EventData.BallTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceRestrictionBack
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapScalarExclusion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileDefs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryPathAlgebra
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OfSupplies

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem smallParabolicCurvature_of_restriction (H : EventData.ObservedHistory.{u})
    (cut : Icc (0 : ℝ) H.horizon) (t : Icc (0 : ℝ) (H.restrict cut).horizon)
    (p : ((H.restrict cut).stageAt t).Carrier) {r : ℝ}
    (hseed : hasSmallParabolicCurvature (H.restrict cut) t p r) :
    hasSmallParabolicCurvature H (restrictTime H cut t) (restrictPoint H cut t p) r := by
  obtain ⟨hr, a, hat, ha, htrace⟩ := hseed
  refine ⟨hr, restrictTime H cut a, hat, ha, ?_⟩
  intro x hx
  obtain ⟨x', rfl⟩ := restrictPoint_surjective H cut t x
  have hx' := (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.metricBall_heq (H.restrict_stageAt cut t) (H.restrict_sliceMetric cut t)
    (restrictPoint_heq H cut t p).symm (restrictPoint_heq H cut t x').symm r).mpr hx
  obtain ⟨A, hA⟩ := htrace x' hx'
  let B := traceAtOfRestriction H cut (hat := hat) A
  have hscale : 0 < Real.sqrt 3 * r := mul_pos (by positivity) hr
  refine ⟨B, (B.isRmControlled_iff_isRmBoundedBy hscale).mpr ?_⟩
  exact traceAtOfRestriction_bounded H cut A
    ((A.isRmControlled_iff_isRmBoundedBy hscale).mp hA)

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

def sliceTowerIndex (s : RegularSlice F.observation) : ℕ := Nat.ceil s.time

def sliceTowerHistory (s : RegularSlice F.observation) : EventData.ObservedHistory.{u} :=
  (F.tower.history (sliceTowerIndex s)).toHistory

def sliceTowerTime (s : RegularSlice F.observation) :
    Icc (0 : ℝ) (sliceTowerHistory s).horizon :=
  ⟨s.time, s.positive.le, by
    change s.time ≤ (F.tower.history (sliceTowerIndex s)).horizon
    rw [F.tower.horizon_eq]
    exact Nat.le_ceil _⟩

theorem slice_history_restrict (s : RegularSlice F.observation) :
    s.history = (sliceTowerHistory s).restrict (sliceTowerTime s) := rfl

theorem isTracedRegion_restrict_iff (s : RegularSlice F.observation)
    (t : Icc (0 : ℝ) s.history.horizon) (p : (s.history.stageAt t).Carrier) (ρ τ K : ℝ) :
    s.history.isTracedRegion t p ρ τ K ↔
      (sliceTowerHistory s).isTracedRegion
        (restrictTime (sliceTowerHistory s) (sliceTowerTime s) t)
        (restrictPoint (sliceTowerHistory s) (sliceTowerTime s) t p) ρ τ K :=
  isTracedRegion_restrict_iff_of_observedHistory (sliceTowerHistory s) (sliceTowerTime s) t p ρ τ K

theorem enlarged_rm_bound_of_slice_seed (Hp : AnalyticSurgeryProfile F δ)
    {a c₁ : ℝ} (ha : 0 < a) (hc₁ : 0 < c₁) :
    ∃ T₀ ρ₀ K₀ : ℝ, 0 < T₀ ∧ 0 < ρ₀ ∧ 0 < K₀ ∧
      ∀ s : RegularSlice F.observation,
      ∀ (v : Icc (0 : ℝ) s.history.horizon) (y : (s.history.stageAt v).Carrier) (r : ℝ),
        0 < r → T₀ ≤ (v : ℝ) → r ≤ ρ₀ * Real.sqrt v →
        hasSmallParabolicCurvature s.history v y (a * r) →
        ENNReal.ofReal (c₁ * (a * r) ^ 3) ≤
          DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric (s.history.activeStage v) v) y (a * r) →
        ∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage v) v) y (20 * r),
          Real.sqrt (normSq0S (s.history.stageMetric (s.history.activeStage v) v) q 4
            (metricRm04At (s.history.stageMetric (s.history.activeStage v) v) q)) ≤ K₀ / r ^ 2 := by
  obtain ⟨T₀, ρ₀, K₀, hT, hρ, hK, hbound⟩ := enlarged_rm_bound_of_seed Hp ha hc₁
  refine ⟨T₀, ρ₀, K₀, hT, hρ, hK, ?_⟩
  intro s v y r hr hTv hrv hseed hvol q hq
  let H := sliceTowerHistory s
  let cut := sliceTowerTime s
  have hs := smallParabolicCurvature_of_restriction H cut v y hseed
  have hvolume := DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ballVolume_heq (H.restrict_stageAt cut v) (H.restrict_sliceMetric cut v)
    (restrictPoint_heq H cut v y).symm (a * r)
  have hv : ENNReal.ofReal (c₁ * (a * r) ^ 3) ≤
      DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage (restrictTime H cut v)) v)
        (restrictPoint H cut v y) (a * r) := hvol.trans_eq hvolume
  have hq' := (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.metricBall_heq (H.restrict_stageAt cut v) (H.restrict_sliceMetric cut v)
    (restrictPoint_heq H cut v y).symm (restrictPoint_heq H cut v q).symm (20 * r)).mp hq
  have hb := hbound (sliceTowerIndex s) (restrictTime H cut v)
    (restrictPoint H cut v y) r hr hTv hrv hs hv (restrictPoint H cut v q) hq'
  have heq := rmNormSq_heq (H.restrict_stageAt cut v) (H.restrict_sliceMetric cut v)
    (restrictPoint_heq H cut v q).symm
  exact (congrArg Real.sqrt heq).trans_le hb

theorem hStrip {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    (hdec : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ t : ℝ, B < t → δ t < ε)
    (hprof : Hp.parameters.modelAccuracy ≤ (DifferentialGeometry.RicciFlow.LongTime.hscale_of_prof.{u}).choose ∧
      2 ≤ Hp.parameters.modelOrder ∧ DifferentialGeometry.Geometry.Neck.transitionEnd + 1 ≤ Hp.parameters.modelRadius) :
    ∀ B : ℝ, 0 < B → ∃ C₀ b₂ T₂ : ℝ, 1 ≤ C₀ ∧ 0 < b₂ ∧ 0 < T₂ ∧
      ∀ s : RegularSlice F.observation, let N := sliceTowerHistory s;
      ∀ (u : Icc (0 : ℝ) N.horizon), T₂ ≤ (u : ℝ) → (u : ℝ) ≤ s.time →
      ∀ (r : ℝ), 0 < r → r ≤ b₂ * Real.sqrt u →
      ∀ (a ae : Icc (0 : ℝ) N.horizon), a ≤ u → (u : ℝ) - 2 * r ^ 2 ≤ ae → ae ≤ a →
        (∀ m (i : Fin (F.tower.history m).eventCount),
          (F.tower.history m).time i.succ ∈ Icc (ae : ℝ) a →
          ∀ h, C₀ * (Hp.records m i).nominalRadius h ≤ r) →
        ∀ (i : Fin N.eventCount) (_hf : N.activeStage ae ≤ i.castSucc)
          (_hl : i.succ ≤ N.activeStage a) (U : Set (N.stage i.succ).Carrier),
          IsPreconnected U →
          (∀ y ∈ U, metricScalarAt (N.event i).outputMetric y ≤ 9 * B / r ^ 2) →
          ∀ (x : (N.event i).incoming.terminalRegularOpen) (y : (N.stage i.succ).Carrier),
            y ∈ U → (N.event i).RegularCrossing x.val y →
            U ⊆ interior (range (N.event i).oldOutput) := by
  intro B hB
  obtain ⟨Trc, hrc⟩ := DifferentialGeometry.RicciFlow.LongTime.hrc_of_decay Hp hdec
  have hscale := (DifferentialGeometry.RicciFlow.LongTime.hscale_of_prof.{u}).choose_spec.2 Hp hprof
  have hT1 : (1 : ℝ) ≤ max Trc 1 := le_max_right _ _
  refine ⟨18 * B + 2, 1 / 2, 2 * max Trc 1, by linarith, by norm_num, by positivity, ?_⟩
  intro s N u hTu _hus r hr hrb a ae _hau hue hea hnom i hf hl U _hpre hUR _x _y _hy _hcr
  have hC₀ : (0 : ℝ) < 18 * B + 2 := by linarith
  have hae : (ae : ℝ) ≤ N.time i.succ :=
    (time_lt_of_activeStage_lt N ae i.succ (hf.trans_lt i.castSucc_lt_succ)).le
  have het : N.time i.succ ≤ (a : ℝ) :=
    (N.time_strictMono.monotone hl).trans (N.activeStage_time_le a)
  have hwin : N.time i.succ ∈ Icc (ae : ℝ) a := ⟨hae, het⟩
  have hu0 : (0 : ℝ) ≤ u := u.2.1
  have hr2 : r ^ 2 ≤ u / 4 := by
    have h1 : r ^ 2 ≤ (1 / 2 * Real.sqrt u) ^ 2 := pow_le_pow_left₀ hr.le hrb 2
    rw [mul_pow, Real.sq_sqrt hu0] at h1
    linarith
  have hTrc : Trc ≤ N.time i.succ := by
    have h1 : Trc ≤ max Trc 1 := le_max_left _ _
    have h2a : max Trc 1 ≤ (u : ℝ) / 2 := by linarith [hTu]
    have h2b : (u : ℝ) / 2 ≤ (u : ℝ) - 2 * r ^ 2 := by linarith [hr2]
    have h2 : max Trc 1 ≤ (ae : ℝ) := h2a.trans (h2b.trans hue)
    exact h1.trans (h2.trans hae)
  have hrc' := hrc (sliceTowerIndex s) i hTrc
  have hlt : 9 * B / r ^ 2 < (18 * B + 2) ^ 2 / (4 * r ^ 2) := by
    have hrr : 0 < r ^ 2 := by positivity
    rw [div_lt_div_iff₀ hrr (by positivity)]
    have key : 36 * B < (18 * B + 2) ^ 2 := by nlinarith [hB, sq_nonneg (18 * B)]
    calc 9 * B * (4 * r ^ 2) = 36 * B * r ^ 2 := by ring
      _ < (18 * B + 2) ^ 2 * r ^ 2 := mul_lt_mul_of_pos_right key hrr
  have hopen : IsOpen {q : (N.stage i.succ).Carrier |
      metricScalarAt (N.event i).outputMetric q < (18 * B + 2) ^ 2 / (4 * r ^ 2)} :=
    isOpen_lt (metricScalar_smooth _).continuous continuous_const
  have hsub : {q : (N.stage i.succ).Carrier |
      metricScalarAt (N.event i).outputMetric q < (18 * B + 2) ^ 2 / (4 * r ^ 2)} ⊆
      range (N.event i).oldOutput := by
    intro q hq
    obtain ⟨p', hcross⟩ := exists_regularCrossing_of_scalar_lt
      (Hp.records (sliceTowerIndex s) i) hC₀ hr (hscale (sliceTowerIndex s) i) hrc'
      (hnom (sliceTowerIndex s) i hwin) q hq
    obtain ⟨x, -, -, hx⟩ := hcross
    exact ⟨x, hx⟩
  intro z hz
  exact interior_maximal hsub hopen (lt_of_le_of_lt (hUR z hz) hlt)

end DifferentialGeometry.RicciFlow.LongTime
