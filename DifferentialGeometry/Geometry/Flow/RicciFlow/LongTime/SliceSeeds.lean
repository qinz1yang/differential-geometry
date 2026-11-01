import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedsEnlarge
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TraceRestrictionBack
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
  DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem smallParabolicCurvature_of_restriction (H : ObservedHistory.{u})
    (cut : Icc (0 : ℝ) H.horizon) (t : Icc (0 : ℝ) (H.restrict cut).horizon)
    (p : ((H.restrict cut).stageAt t).Carrier) {r : ℝ}
    (hseed : hasSmallParabolicCurvature (H.restrict cut) t p r) :
    hasSmallParabolicCurvature H (restrictTime H cut t) (restrictPoint H cut t p) r := by
  obtain ⟨hr, a, hat, ha, htrace⟩ := hseed
  refine ⟨hr, restrictTime H cut a, hat, ha, ?_⟩
  intro x hx
  obtain ⟨x', rfl⟩ := restrictPoint_surjective H cut t x
  have hx' := (metricBall_heq (H.restrict_stageAt cut t) (H.restrict_sliceMetric cut t)
    (restrictPoint_heq H cut t p).symm (restrictPoint_heq H cut t x').symm r).mpr hx
  obtain ⟨A, hA⟩ := htrace x' hx'
  let B := traceAtOfRestriction H cut (hat := hat) A
  have hscale : 0 < Real.sqrt 3 * r := mul_pos (by positivity) hr
  refine ⟨B, (B.isRmControlled_iff_isRmBoundedBy hscale).mpr ?_⟩
  exact traceAtOfRestriction_bounded H cut A
    ((A.isRmControlled_iff_isRmBoundedBy hscale).mp hA)

variable {P : OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
  {δ : ℝ → ℝ}

def sliceTowerIndex (s : RegularSlice F.observation) : ℕ := Nat.ceil s.time

def sliceTowerHistory (s : RegularSlice F.observation) : ObservedHistory.{u} :=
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
          ballVolume (s.history.stageMetric (s.history.activeStage v) v) y (a * r) →
        ∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage v) v) y (20 * r),
          Real.sqrt (normSq0S (s.history.stageMetric (s.history.activeStage v) v) q 4
            (metricRm04At (s.history.stageMetric (s.history.activeStage v) v) q)) ≤ K₀ / r ^ 2 := by
  obtain ⟨T₀, ρ₀, K₀, hT, hρ, hK, hbound⟩ := enlarged_rm_bound_of_seed Hp ha hc₁
  refine ⟨T₀, ρ₀, K₀, hT, hρ, hK, ?_⟩
  intro s v y r hr hTv hrv hseed hvol q hq
  let H := sliceTowerHistory s
  let cut := sliceTowerTime s
  have hs := smallParabolicCurvature_of_restriction H cut v y hseed
  have hvolume := ballVolume_heq (H.restrict_stageAt cut v) (H.restrict_sliceMetric cut v)
    (restrictPoint_heq H cut v y).symm (a * r)
  have hv : ENNReal.ofReal (c₁ * (a * r) ^ 3) ≤
      ballVolume (H.stageMetric (H.activeStage (restrictTime H cut v)) v)
        (restrictPoint H cut v y) (a * r) := hvol.trans_eq hvolume
  have hq' := (metricBall_heq (H.restrict_stageAt cut v) (H.restrict_sliceMetric cut v)
    (restrictPoint_heq H cut v y).symm (restrictPoint_heq H cut v q).symm (20 * r)).mp hq
  have hb := hbound (sliceTowerIndex s) (restrictTime H cut v)
    (restrictPoint H cut v y) r hr hTv hrv hs hv (restrictPoint H cut v q) hq'
  have heq := rmNormSq_heq (H.restrict_stageAt cut v) (H.restrict_sliceMetric cut v)
    (restrictPoint_heq H cut v q).symm
  exact (congrArg Real.sqrt heq).trans_le hb

end DifferentialGeometry.RicciFlow.LongTime
