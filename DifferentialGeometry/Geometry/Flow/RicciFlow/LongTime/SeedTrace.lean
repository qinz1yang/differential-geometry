module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedRestrictionBounds
public import DifferentialGeometry.Topology.ThreeManifold.EventData.BallTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TracedBallPath
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroLowPoint

public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem slice_seed_tracedRegion_ball
    {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    (s : RegularSlice F.observation)
    {a : Icc (0 : ℝ) s.history.horizon} {τ r K : ℝ}
    (hτ : 0 < τ) (hr : 0 < r) (hK : 0 < K) (hexp : Real.exp (9 * K * τ) < 2)
    (ha : a.val = s.time - τ * r ^ 2) (hat : a ≤ sliceTop s)
    {p y : (s.history.stageAt (sliceTop s)).Carrier}
    (hy : y ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage (sliceTop s)) s.time) p r)
    (Y : BackwardPointTrace s.history (s.history.activeStage a)
      (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono hat) y)
    (hbound : ∀ (v : Icc (0 : ℝ) s.history.horizon) (hav : a ≤ v) (hvt : v ≤ sliceTop s),
      ∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage v) v)
        (Y.point (s.history.activeStage v) (s.history.activeStage_mono hav) (s.history.activeStage_mono hvt)) (20 * r),
      Real.sqrt (normSq0S (s.history.stageMetric (s.history.activeStage v) v) q 4
        (metricRm04At (s.history.stageMetric (s.history.activeStage v) v) q)) ≤ K / r ^ 2)
    (hbar : ∀ (i : Fin (sliceTowerHistory s).eventCount)
      (hf : (sliceTowerHistory s).activeStage
        (restrictTime (sliceTowerHistory s) (sliceTowerTime s) a) ≤ i.castSucc)
      (hl : i.succ ≤ (sliceTowerHistory s).activeStage
        (restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s))),
      (sliceTowerHistory s).time i.succ ∈ Ioc (s.time - τ * r ^ 2) s.time →
      ∀ U : Set ((sliceTowerHistory s).stage i.succ).Carrier,
      U ⊆ riemannianBallOf ((sliceTowerHistory s).event i).outputMetric
        ((traceAtOfRestriction (sliceTowerHistory s) (sliceTowerTime s) (hat := hat) Y).point
          i.succ (hf.trans i.castSucc_lt_succ.le) hl) (20 * r) → IsPreconnected U →
      (∀ y ∈ U, metricScalarAt ((sliceTowerHistory s).event i).outputMetric y ≤ (9 * K) / r ^ 2) →
      ∀ (x : ((sliceTowerHistory s).event i).incoming.terminalRegularOpen)
        (y : ((sliceTowerHistory s).stage i.succ).Carrier),
        y ∈ U → ((sliceTowerHistory s).event i).RegularCrossing x.val y →
        U ⊆ interior (range ((sliceTowerHistory s).event i).oldOutput)) :
    s.history.isTracedRegion (sliceTop s) p (2 * r) (τ * r ^ 2) (K / r ^ 2) := by
  let H := sliceTowerHistory s
  let cut := sliceTowerTime s
  let a' := restrictTime H cut a
  let t' := restrictTime H cut (sliceTop s)
  let Y' := traceAtOfRestriction H cut (hat := hat) Y
  have hbound' := seed_trace_ball_bound_of_restriction H cut (hat := hat) Y hbound
  have hy' := (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.metricBall_heq (H.restrict_stageAt cut (sliceTop s))
    (H.restrict_sliceMetric cut (sliceTop s))
    (restrictPoint_heq H cut (sliceTop s) p).symm
    (restrictPoint_heq H cut (sliceTop s) y).symm r).mp hy
  have hregular : H.time (H.activeStage t') < t'.val := s.preceding
  have hevent (i : Fin H.eventCount) (hf : H.activeStage a' ≤ i.castSucc)
      (hl : i.succ ≤ H.activeStage t') :
      H.time i.succ ∈ Ioc (s.time - τ * r ^ 2) s.time := by
    have h := (H.crossed_event_iff_mem_Ioc a' t' i).mp ⟨hf, hl⟩
    refine ⟨?_, h.2⟩
    have h1 := h.1
    change a.val < _ at h1
    rw [ha] at h1
    exact h1
  have htr := record_seed_tracedRegion_ball H hτ hr hK hexp (a := a') (t := t') ha hat
    hregular hy' Y' hbound' (fun i hf hl U hUb => hbar i hf hl (hevent i hf hl) U hUb)
  exact (isTracedRegion_restrict_iff s (sliceTop s) p (2 * r) (τ * r ^ 2) (K / r ^ 2)).mpr htr

theorem traced_of_seeds_of_ball_barrier {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {δ : ℝ → ℝ} (Hp : AnalyticSurgeryProfile F δ)
    {a c₁ : ℝ} (ha : 0 < a) (hc₁ : 0 < c₁) :
    ∃ T₀ ρ₀ K₀ : ℝ, 0 < T₀ ∧ 0 < ρ₀ ∧ 0 < K₀ ∧
      ∀ (s : RegularSlice F.observation) (l : Icc (0 : ℝ) s.history.horizon)
        (hlt : l ≤ sliceTop s) (y : (s.history.stageAt (sliceTop s)).Carrier)
        (r τ : ℝ), 0 < r → 0 < τ →
        Real.exp (9 * K₀ * τ) < 2 → l.val = s.time - τ * r ^ 2 →
      (∀ v : Icc (0 : ℝ) s.history.horizon, l ≤ v →
        T₀ ≤ (v : ℝ) ∧ r ≤ ρ₀ * Real.sqrt v) →
      (∀ (v : Icc (0 : ℝ) s.history.horizon) (_ : l ≤ v),
        ∃ yv : (s.history.stageAt v).Carrier,
          hasSmallParabolicCurvature s.history v yv (a * r) ∧
          ENNReal.ofReal (c₁ * (a * r) ^ 3) ≤
            DifferentialGeometry.Geometry.Measure.ballVolume (s.history.stageMetric (s.history.activeStage v) v) yv (a * r) ∧
          ∃ A : BackwardPointTrace s.history (s.history.activeStage v)
              (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono
                (show v ≤ sliceTop s from v.property.2)) y,
            A.point (s.history.activeStage v) le_rfl
              (s.history.activeStage_mono (show v ≤ sliceTop s from v.property.2)) = yv) →
      (∀ A : BackwardPointTrace s.history (s.history.activeStage l)
          (s.history.activeStage (sliceTop s)) (s.history.activeStage_mono hlt) y,
        (∀ (v : Icc (0 : ℝ) s.history.horizon) (hav : l ≤ v) (hvt : v ≤ sliceTop s),
          ∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage v) v)
            (A.point (s.history.activeStage v) (s.history.activeStage_mono hav)
              (s.history.activeStage_mono hvt)) (20 * r),
          Real.sqrt (normSq0S (s.history.stageMetric (s.history.activeStage v) v) q 4
            (metricRm04At (s.history.stageMetric (s.history.activeStage v) v) q)) ≤ K₀ / r ^ 2) →
        ∀ (i : Fin (sliceTowerHistory s).eventCount)
          (hf : (sliceTowerHistory s).activeStage
            (restrictTime (sliceTowerHistory s) (sliceTowerTime s) l) ≤ i.castSucc)
          (hl : i.succ ≤ (sliceTowerHistory s).activeStage
            (restrictTime (sliceTowerHistory s) (sliceTowerTime s) (sliceTop s))),
          (sliceTowerHistory s).time i.succ ∈ Ioc (s.time - τ * r ^ 2) s.time →
          ∀ U : Set ((sliceTowerHistory s).stage i.succ).Carrier,
          U ⊆ riemannianBallOf ((sliceTowerHistory s).event i).outputMetric
            ((traceAtOfRestriction (sliceTowerHistory s) (sliceTowerTime s)
              (hat := hlt) A).point i.succ (hf.trans i.castSucc_lt_succ.le) hl) (20 * r) →
          IsPreconnected U →
          (∀ y ∈ U, metricScalarAt ((sliceTowerHistory s).event i).outputMetric y ≤
            (9 * K₀) / r ^ 2) →
          ∀ (x : ((sliceTowerHistory s).event i).incoming.terminalRegularOpen)
            (y : ((sliceTowerHistory s).stage i.succ).Carrier),
            y ∈ U → ((sliceTowerHistory s).event i).RegularCrossing x.val y →
            U ⊆ interior (range ((sliceTowerHistory s).event i).oldOutput)) →
      s.history.isTracedRegion (sliceTop s) y (2 * r) (τ * r ^ 2) (K₀ / r ^ 2) := by
  obtain ⟨T₀, ρ₀, K₀, hT, hρ, hK, henl⟩ := enlarged_rm_bound_along_seed_trace Hp ha hc₁
  refine ⟨T₀, ρ₀, K₀, hT, hρ, hK, ?_⟩
  intro s l hlt y r τ hr hτ hexp hl hsize hseed hbar
  obtain ⟨A, hA⟩ := henl s l hlt y r hr hsize hseed
  have hA' : ∀ (v : Icc (0 : ℝ) s.history.horizon) (hav : l ≤ v) (hvt : v ≤ sliceTop s),
      ∀ q ∈ riemannianBallOf (s.history.stageMetric (s.history.activeStage v) v)
        (A.point (s.history.activeStage v) (s.history.activeStage_mono hav)
          (s.history.activeStage_mono hvt)) (20 * r),
      Real.sqrt (normSq0S (s.history.stageMetric (s.history.activeStage v) v) q 4
        (metricRm04At (s.history.stageMetric (s.history.activeStage v) v) q)) ≤ K₀ / r ^ 2 :=
    fun v hav hvt q hq => hA v hav q hq
  exact slice_seed_tracedRegion_ball s hτ hr hK hexp hl hlt
    (DifferentialGeometry.RicciFlow.LongTime.mem_riemannianBallOf_self _ y hr) A hA' (fun i hf hl' ht U hU => hbar A hA' i hf hl' ht U hU)

end DifferentialGeometry.RicciFlow.LongTime
