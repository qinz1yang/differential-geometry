module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.IntervalTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Metric.Convergence.Scaling
public import DifferentialGeometry.Topology.Manifold.ContMDiff.OpenSubtype
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction

@[expose] public section

section

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Geometry.Metric.Convergence

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P : OrientedThreeStage.{u}}

private theorem rescale_time (a μ t : ℝ) (hμ : 0 < μ) :
    RicciFlow.parabolicTime a μ⁻¹ (t + (-a / μ)) = μ * t := by
  dsimp [RicciFlow.parabolicTime]
  field_simp [hμ.ne']
  ring

def scaledFlow
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)) (D : Analysis.TimeInterval.RealTimeInterval)
    (μ : ℝ) (hμ : 0 < μ) :
    DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) :=
  (RicciFlow.parabolicSolution S D.initial μ⁻¹ (inv_pos.mpr hμ)).timeShift
    (-D.initial / μ)

private theorem scaledFlow_metric {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier))
    (μ : ℝ) (hμ : 0 < μ) (t : ℝ) :
    (scaledFlow S D μ hμ).metric t =
      scaleMetric μ⁻¹ (inv_pos.mpr hμ) (S.metric (μ * t)) := by
  simp only [scaledFlow, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.timeShift_metric, RicciFlow.parabolicSolution_metric, rescale_time _ _ _ hμ]

private theorem scaledFlow_metric_eq {D : Analysis.TimeInterval.RealTimeInterval}
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier))
    (μ : ℝ) (hμ : 0 < μ) :
    (scaledFlow S D μ hμ).metric =
      fun t => scaleMetric μ⁻¹ (inv_pos.mpr hμ) (S.metric (μ * t)) :=
  funext (scaledFlow_metric S μ hμ)

theorem scaledFlow_equation {D D' : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier)}
    (hS : RicciFlow.IsSolutionOn S D) (μ : ℝ) (hμ : 0 < μ)
    (hcarrier : D'.carrier = {t | μ * t ∈ D.carrier})
    (hregular : D'.regular = {t | μ * t ∈ D.regular}) :
    RicciFlow.IsSolutionOn (scaledFlow S D μ hμ) D' := by
  apply RicciFlow.isSolutionOn_cast
    (RicciFlow.isSolutionOn_timeShift (RicciFlow.parabolicSolution_isSolutionOn S hS D.initial μ⁻¹ (inv_pos.mpr hμ)
      D.initial_mem) (-D.initial / μ))
  · rw [hcarrier]
    ext t
    simp only [Analysis.TimeInterval.RealTimeInterval.timeShift_carrier, mem_ofPred_eq, RicciFlow.parabolicInterval_carrier,
      rescale_time _ _ _ hμ]
  · rw [hregular]
    ext t
    simp only [Analysis.TimeInterval.RealTimeInterval.timeShift_regular, mem_ofPred_eq, RicciFlow.parabolicInterval_regular,
      rescale_time _ _ _ hμ]

theorem MetricSmoothUpTo.rescale {g : ℝ → P.Metric} {J J' : Set ℝ}
    (hg : P.MetricSmoothUpTo g J) (μ : ℝ) (hμ : 0 < μ)
    (hJ : MapsTo (fun t => μ * t) J' J) :
    P.MetricSmoothUpTo (fun t => scaleMetric μ⁻¹ (inv_pos.mpr hμ) (g (μ * t))) J' := by
  intro p t ht
  obtain ⟨U, hU, hp, hUb, V, hV, htV, A, hA, hEq⟩ := hg p (μ * t) (hJ ht)
  refine ⟨U, hU, hp, hUb, (fun s : ℝ => μ * s) ⁻¹' V,
    hV.preimage (continuous_const.mul continuous_id), htV,
    (fun z i j => μ⁻¹ * A (μ * z.1, z.2) i j), ?_, ?_⟩
  · intro i j
    have hmap : ContMDiff (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) ∞
        (fun z : ℝ × P.Carrier => (μ * z.1, z.2)) :=
      (contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd
    exact contMDiffOn_const.mul ((hA i j).comp hmap.contMDiffOn
      (fun z hz => ⟨hz.1, hz.2⟩))
  · intro s hs x hx i j
    change μ⁻¹ * A (μ * s, x) i j = _
    rw [hEq (μ * s) ⟨hs.1, hJ hs.2⟩ x hx i j, scaleMetric_inner]

def IncomingSlab.rescale {a b : ℝ} (G : P.IncomingSlab a b) (μ : ℝ) (hμ : 0 < μ) :
    P.IncomingSlab (a / μ) (b / μ) where
  lt := div_lt_div_of_pos_right G.lt hμ
  flow := scaledFlow G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) μ hμ
  equation := scaledFlow_equation G.equation μ hμ
    (Set.preimage_const_mul_Ico₀ a b hμ).symm (Set.preimage_const_mul_Ioo₀ a b hμ).symm
  smoothUpTo := by
    simpa only [scaledFlow_metric_eq] using G.smoothUpTo.rescale μ hμ
      (show MapsTo (fun t => μ * t) (Ico (a / μ) (b / μ)) (Ico a b) from
        fun t ht => by rwa [← Set.preimage_const_mul_Ico₀ a b hμ] at ht)

def ClosedSlab.rescale {a b : ℝ} (G : P.ClosedSlab a b) (μ : ℝ) (hμ : 0 < μ) :
    P.ClosedSlab (a / μ) (b / μ) where
  lt := div_lt_div_of_pos_right G.lt hμ
  flow := scaledFlow G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closed _ _ G.lt.le) μ hμ
  equation := scaledFlow_equation G.equation μ hμ
    (Set.preimage_const_mul_Icc₀ a b hμ).symm (Set.preimage_const_mul_Ioo₀ a b hμ).symm
  smoothUpTo := by
    simpa only [scaledFlow_metric_eq] using G.smoothUpTo.rescale μ hμ
      (show MapsTo (fun t => μ * t) (Icc (a / μ) (b / μ)) (Icc a b) from
        fun t ht => by rwa [← Set.preimage_const_mul_Icc₀ a b hμ] at ht)

@[simp] theorem IncomingSlab.rescale_metric {a b : ℝ} (G : P.IncomingSlab a b)
    (μ : ℝ) (hμ : 0 < μ) (t : ℝ) :
    (G.rescale μ hμ).flow.metric t =
      scaleMetric μ⁻¹ (inv_pos.mpr hμ) (G.flow.metric (μ * t)) :=
  scaledFlow_metric (D := DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) G.flow μ hμ t

@[simp] theorem ClosedSlab.rescale_metric {a b : ℝ} (G : P.ClosedSlab a b)
    (μ : ℝ) (hμ : 0 < μ) (t : ℝ) :
    (G.rescale μ hμ).flow.metric t =
      scaleMetric μ⁻¹ (inv_pos.mpr hμ) (G.flow.metric (μ * t)) :=
  scaledFlow_metric (D := DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closed _ _ G.lt.le) G.flow μ hμ t

theorem IncomingSlab.rescale_riemannNorm {a b : ℝ} (G : P.IncomingSlab a b)
    (μ : ℝ) (hμ : 0 < μ) (t : ℝ) (x : P.Carrier) :
    (G.rescale μ hμ).riemannNorm t x = μ * G.riemannNorm (μ * t) x := by
  have hsq := RicciFlow.parabolicRmNormSq G.flow a μ⁻¹ (inv_pos.mpr hμ)
    (t + (-a / μ)) x
  simp only [inv_inv, rescale_time _ _ _ hμ] at hsq
  change Real.sqrt (normSq0S ((G.rescale μ hμ).flow.metric t) x 4
    ((G.rescale μ hμ).flow.rm04 t x)) =
      μ * Real.sqrt (normSq0S (G.flow.metric (μ * t)) x 4 (G.flow.rm04 (μ * t) x))
  rw [show normSq0S ((G.rescale μ hμ).flow.metric t) x 4
      ((G.rescale μ hμ).flow.rm04 t x) =
      μ ^ 2 * normSq0S (G.flow.metric (μ * t)) x 4 (G.flow.rm04 (μ * t) x)
      from hsq,
    Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]

theorem IncomingSlab.rescale_terminalRegularRegion {a b : ℝ} (G : P.IncomingSlab a b)
    (μ : ℝ) (hμ : 0 < μ) :
    (G.rescale μ hμ).terminalRegularRegion = G.terminalRegularRegion := by
  ext x
  constructor
  · rintro ⟨U, hU, hx, d, hd, K, hK, hbound⟩
    have hd' : μ * d ∈ Ico a b := by
      rwa [← Set.preimage_const_mul_Ico₀ a b hμ] at hd
    refine ⟨U, hU, hx, μ * d, hd', K / μ, div_nonneg hK hμ.le, ?_⟩
    intro y hy t ht
    have ht' : t / μ ∈ Ico d (b / μ) := by
      constructor
      · exact (le_div_iff₀ hμ).mpr (by simpa only [mul_comm d μ] using ht.1)
      · exact (div_lt_div_iff_of_pos_right hμ).mpr ht.2
    have hb := hbound y hy (t / μ) ht'
    rw [rescale_riemannNorm, mul_div_cancel₀ t hμ.ne'] at hb
    exact (le_div_iff₀ hμ).mpr (by simpa only [mul_comm μ] using hb)
  · rintro ⟨U, hU, hx, d, hd, K, hK, hbound⟩
    refine ⟨U, hU, hx, d / μ,
      ⟨(div_le_div_iff_of_pos_right hμ).mpr hd.1,
        (div_lt_div_iff_of_pos_right hμ).mpr hd.2⟩,
      μ * K, mul_nonneg hμ.le hK, ?_⟩
    intro y hy t ht
    rw [rescale_riemannNorm]
    have ht' : μ * t ∈ Ico d b := by
      rwa [← Set.preimage_const_mul_Ico₀ d b hμ] at ht
    exact mul_le_mul_of_nonneg_left (hbound y hy (μ * t) ht') hμ.le

theorem IncomingSlab.rescale_terminalRegularOpen {a b : ℝ} (G : P.IncomingSlab a b)
    (μ : ℝ) (hμ : 0 < μ) :
    (G.rescale μ hμ).terminalRegularOpen = G.terminalRegularOpen := by
  apply TopologicalSpace.Opens.ext
  exact G.rescale_terminalRegularRegion μ hμ

private theorem restrictOpen_scaleMetric (g : P.Metric) (U : TopologicalSpace.Opens P.Carrier)
    (c : ℝ) (hc : 0 < c) :
    (scaleMetric c hc g).restrictOpen U = scaleMetric c hc (g.restrictOpen U) := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rfl

theorem IncomingSlab.TerminalLimitMetric.rescale_converges {a b : ℝ}
    {G : P.IncomingSlab a b} (L : G.TerminalLimitMetric) (μ : ℝ) (hμ : 0 < μ) :
    ∀ K : Set G.terminalRegularOpen, IsCompact K → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ d ∈ Ico (a / μ) (b / μ), ∀ t ∈ Ioo d (b / μ), ∀ x ∈ K,
        metricDerivNorm j (((G.rescale μ hμ).flow.metric t).restrictOpen
          G.terminalRegularOpen)
          (scaleMetric μ⁻¹ (inv_pos.mpr hμ) L.metric)
          (scaleMetric μ⁻¹ (inv_pos.mpr hμ) L.metric) x < ε := by
  intro K hK j ε hε
  let w : ℝ := Real.sqrt (μ ^ j)
  have hw : 0 < w := Real.sqrt_pos.mpr (pow_pos hμ j)
  obtain ⟨d, hd, hbound⟩ := L.converges K hK j (ε / w) (div_pos hε hw)
  refine ⟨d / μ, ⟨(div_le_div_iff_of_pos_right hμ).mpr hd.1,
    (div_lt_div_iff_of_pos_right hμ).mpr hd.2⟩, ?_⟩
  intro t ht x hx
  have ht' : μ * t ∈ Ioo d b := by
    rwa [← Set.preimage_const_mul_Ioo₀ d b hμ] at ht
  rw [IncomingSlab.rescale_metric, restrictOpen_scaleMetric,
    DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm_scale_all, inv_inv]
  exact (mul_lt_mul_of_pos_left (hbound (μ * t) ht' x hx) hw).trans_eq
    (by field_simp [hw.ne'])

def IncomingSlab.TerminalLimitMetric.rescale {a b : ℝ}
    {G : P.IncomingSlab a b} (L : G.TerminalLimitMetric) (μ : ℝ) (hμ : 0 < μ) :
    (G.rescale μ hμ).TerminalLimitMetric := by
  let T (U : TopologicalSpace.Opens P.Carrier) :=
    {gbar : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U //
      ∀ K : Set U, IsCompact K → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ d ∈ Ico (a / μ) (b / μ), ∀ t ∈ Ioo d (b / μ), ∀ x ∈ K,
          metricDerivNorm j (((G.rescale μ hμ).flow.metric t).restrictOpen U)
            gbar gbar x < ε}
  let old : T G.terminalRegularOpen :=
    ⟨scaleMetric μ⁻¹ (inv_pos.mpr hμ) L.metric, L.rescale_converges μ hμ⟩
  let new : T (G.rescale μ hμ).terminalRegularOpen :=
    (G.rescale_terminalRegularOpen μ hμ).symm ▸ old
  exact ⟨new.1, new.2⟩

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage

end

end

section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b : ℝ}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.cast_metric_inner {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 3) X]
    {U V : TopologicalSpace.Opens P.Carrier} (h : U = V)
    (q : ∀ U : TopologicalSpace.Opens P.Carrier, SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U → Prop)
    (g : {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U // q U g}) (f : C(X, U))
    (x : X) (v w : TangentSpace (𝓡∂ 3) x) :
    (h ▸ g).1.inner ((h ▸ f) x)
        (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (h ▸ f) x v)
        (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel (h ▸ f) x w) =
      g.1.inner (f x) (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x v)
        (mfderiv (𝓡∂ 3) DifferentialGeometry.Topology.Manifold.Background.ThreeModel f x w) := by
  cases h
  rfl

def _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.rescale (E : EventData.MetricCutCapEvent P Q a b) (r : ℝ) (hr : 0 < r) :
    EventData.MetricCutCapEvent P Q (a / r) (b / r) where
  discarded := E.discarded
  capped := E.capped
  transition := E.transition
  incoming := E.incoming.rescale r hr
  terminal := E.terminal.rescale r hr
  outputMetric := scaleMetric r⁻¹ (inv_pos.mpr hr) E.outputMetric
  old := E.old
  old_compact := E.old_compact
  old_retained := E.old_retained
  oldCharts := E.oldCharts
  oldSmooth := E.oldSmooth
  old_induced := E.old_induced
  oldTerminal := (E.incoming.rescale_terminalRegularOpen r hr).symm ▸ E.oldTerminal
  oldTerminal_eq := by
    intro x
    exact (DifferentialGeometry.Manifold.cast_continuousMap_apply_val _ E.oldTerminal x).trans (E.oldTerminal_eq x)
  oldOutput := E.oldOutput
  oldOutput_eq := E.oldOutput_eq
  old_metric_eq := by
    let _ := E.oldCharts
    intro x v w
    let q (U : TopologicalSpace.Opens P.Carrier) (gbar : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U) :=
      ∀ K : Set U, IsCompact K → ∀ j : ℕ, ∀ ε : ℝ, 0 < ε →
        ∃ d ∈ Ico (a / r) (b / r), ∀ t ∈ Ioo d (b / r), ∀ y ∈ K,
          DifferentialGeometry.Geometry.Metric.Convergence.metricDerivNorm j
            (((E.incoming.rescale r hr).flow.metric t).restrictOpen U) gbar gbar y < ε
    let old : {gbar : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel E.incoming.terminalRegularOpen //
        q E.incoming.terminalRegularOpen gbar} :=
      ⟨scaleMetric r⁻¹ (inv_pos.mpr hr) E.terminal.metric, E.terminal.rescale_converges r hr⟩
    have ht := EventData.MetricCutCapEvent.cast_metric_inner (E.incoming.rescale_terminalRegularOpen r hr).symm
      q old E.oldTerminal x v w
    apply ht.trans
    simpa only [old, scaleMetric_inner] using
      congrArg (fun z : ℝ => r⁻¹ * z) (E.old_metric_eq x v w)
  old_contains_outside := E.old_contains_outside
  every_child_meets_old := E.every_child_meets_old

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.rescale_discarded (E : EventData.MetricCutCapEvent P Q a b) (r : ℝ) (hr : 0 < r) :
    (E.rescale r hr).discarded = E.discarded := rfl

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.rescale_capped (E : EventData.MetricCutCapEvent P Q a b) (r : ℝ) (hr : 0 < r) :
    (E.rescale r hr).capped = E.capped := rfl

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.rescale_transition (E : EventData.MetricCutCapEvent P Q a b) (r : ℝ) (hr : 0 < r) :
    (E.rescale r hr).transition = E.transition := rfl

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.rescale_incoming_metric (E : EventData.MetricCutCapEvent P Q a b)
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    (E.rescale r hr).incoming.flow.metric t =
      scaleMetric r⁻¹ (inv_pos.mpr hr) (E.incoming.flow.metric (r * t)) :=
  E.incoming.rescale_metric r hr t

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.rescale_outputMetric (E : EventData.MetricCutCapEvent P Q a b) (r : ℝ) (hr : 0 < r) :
    (E.rescale r hr).outputMetric = scaleMetric r⁻¹ (inv_pos.mpr hr) E.outputMetric := rfl

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.rescale_old (E : EventData.MetricCutCapEvent P Q a b) (r : ℝ) (hr : 0 < r) :
    (E.rescale r hr).old = E.old := rfl

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.rescale_oldOutput (E : EventData.MetricCutCapEvent P Q a b) (r : ℝ) (hr : 0 < r) :
    (E.rescale r hr).oldOutput = E.oldOutput := rfl

end MetricCutCapEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end

noncomputable section

open Bundle Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.rescale (H : EventData.ObservedHistory.{u}) (r : ℝ) (hr : 0 < r) : EventData.ObservedHistory.{u} where
  horizon := H.horizon / r
  horizon_nonneg := div_nonneg H.horizon_nonneg hr.le
  eventCount := H.eventCount
  time := fun j => H.time j / r
  time_strictMono := fun _ _ hij => div_lt_div_of_pos_right (H.time_strictMono hij) hr
  time_zero := by rw [H.time_zero, zero_div]
  time_le_horizon := (div_le_div_iff_of_pos_right hr).mpr H.time_le_horizon
  stage := H.stage
  initialMetric := fun j => scaleMetric r⁻¹ (inv_pos.mpr hr) (H.initialMetric j)
  event := fun i => (H.event i).rescale r hr
  event_initial := by
    intro i
    rw [EventData.MetricCutCapEvent.rescale_incoming_metric, mul_div_cancel₀ _ hr.ne', H.event_initial]
  event_output := by
    intro i
    rw [EventData.MetricCutCapEvent.rescale_outputMetric, H.event_output]
  finalSlab := fun h =>
    (H.finalSlab ((div_lt_div_iff_of_pos_right hr).mp h)).rescale r hr
  final_initial := by
    intro h
    rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.rescale_metric, mul_div_cancel₀ _ hr.ne', H.final_initial]

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.rescale_horizon (H : EventData.ObservedHistory.{u}) (r : ℝ) (hr : 0 < r) :
    (H.rescale r hr).horizon = H.horizon / r := rfl

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.rescale_eventCount (H : EventData.ObservedHistory.{u}) (r : ℝ) (hr : 0 < r) :
    (H.rescale r hr).eventCount = H.eventCount := rfl

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.rescale_time (H : EventData.ObservedHistory.{u}) (r : ℝ) (hr : 0 < r)
    (j : Fin (H.eventCount + 1)) : (H.rescale r hr).time j = H.time j / r := rfl

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.rescale_stage (H : EventData.ObservedHistory.{u}) (r : ℝ) (hr : 0 < r)
    (j : Fin (H.eventCount + 1)) : (H.rescale r hr).stage j = H.stage j := rfl

@[simp] theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.rescale_initialMetric (H : EventData.ObservedHistory.{u}) (r : ℝ) (hr : 0 < r)
    (j : Fin (H.eventCount + 1)) :
    (H.rescale r hr).initialMetric j = scaleMetric r⁻¹ (inv_pos.mpr hr) (H.initialMetric j) := rfl

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.rescale_eventTimes (H : EventData.ObservedHistory.{u}) (r : ℝ) (hr : 0 < r) :
    (H.rescale r hr).eventTimes = (fun t => r * t) ⁻¹' H.eventTimes := by
  ext t
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (mul_div_cancel₀ (H.time i.succ) hr.ne').symm⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    change H.time i.succ / r = t
    apply (div_eq_iff hr.ne').mpr
    simpa only [mul_comm t r] using hi

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.rescale_discards (H : EventData.ObservedHistory.{u}) (r : ℝ) (hr : 0 < r)
    (D : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u} → Prop)
    (hD : ∀ i : Fin H.eventCount, D (H.event i).discarded) :
    ∀ i : Fin (H.rescale r hr).eventCount, D ((H.rescale r hr).event i).discarded := hD

end ObservedHistory

namespace InitialIdentification

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {H : EventData.ObservedHistory.{u}}

def rescale (A : InitialIdentification P g H) (r : ℝ) (hr : 0 < r) :
    InitialIdentification P (scaleMetric r⁻¹ (inv_pos.mpr hr) g) (H.rescale r hr) where
  map := A.map
  positive := A.positive
  metric_eq := by
    intro x v w
    simp only [scaleMetric_inner]
    exact congrArg (fun z : ℝ => r⁻¹ * z) (A.metric_eq x v w)

@[simp] theorem rescale_map (A : InitialIdentification P g H) (r : ℝ) (hr : 0 < r) :
    (A.rescale r hr).map = A.map := rfl

def rescaleFromScaled (r : ℝ) (hr : 0 < r)
    (A : InitialIdentification P (scaleMetric r hr g) H) :
    InitialIdentification P g (H.rescale r hr) where
  map := A.map
  positive := A.positive
  metric_eq := by
    intro x v w
    change (scaleMetric r⁻¹ (inv_pos.mpr hr) (H.initialMetric 0)).inner (A.map x)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel A.map x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel A.map x w) =
        g.inner x v w
    rw [scaleMetric_inner, A.metric_eq, scaleMetric_inner,
      ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

@[simp] theorem rescaleFromScaled_map (r : ℝ) (hr : 0 < r)
    (A : InitialIdentification P (scaleMetric r hr g) H) :
    (rescaleFromScaled r hr A).map = A.map := rfl

end InitialIdentification

end DifferentialGeometry.RicciFlow.Surgery.Topology
