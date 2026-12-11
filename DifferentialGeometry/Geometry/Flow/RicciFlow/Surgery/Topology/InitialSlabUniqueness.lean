module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.ClosedIntervalDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Noncollapsing.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabJointSmoothness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabUniqueness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Uniqueness.Forward.Compact

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Noncollapsing (FlowMetricBall)
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_incomingSlab_metric_eq (P : OrientedThreeStage.{u}) (g : P.Metric) (a : ℝ) :
    ∃ s : ℝ, a < s ∧ ∃ G : P.IncomingSlab a s, G.flow.metric a = g := by
  obtain ⟨d, had, Q, hinit, -, hjoint, -⟩ :=
    RicciFlow.exists_completeBoundedCurvatureSolutionOn_from_time_of_compact (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := P.Carrier) g a
  obtain ⟨s, has, hsd⟩ := exists_between had
  exact ⟨s, has, IncomingSlab.ofClosedOpen P had Q.solution Q.isSolution hjoint has hsd, hinit⟩

namespace IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : OrientedThreeStage.{u}} {a : ℝ}

theorem hasDerivWithinAt_inner_Ici {s : ℝ} (G : P.IncomingSlab a s) {t : ℝ} (ht : t ∈ Ico a s)
    (x : P.Carrier) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x) :
    HasDerivWithinAt (fun r => (G.flow.metric r).inner x v w)
      (-2 * ricciTensor (G.flow.metric t) x v w) (Ici a) t := by
  obtain ⟨c, htc, hcs⟩ := exists_between ht.2
  have hac : a < c := ht.1.trans_lt htc
  have h := RicciFlow.metric_inner_hasDerivWithinAt_on_closed_interval G.flow G.equation hac
    (fun r hr => ⟨hr.1, hr.2.trans_lt hcs⟩) (fun r hr => ⟨hr.1, hr.2.trans hcs⟩)
    ⟨ht.1, htc.le⟩ x v w
  have hmem : Icc a c ∈ 𝓝[Ici a] t :=
    mem_of_superset (inter_mem_nhdsWithin (Ici a) (Iio_mem_nhds htc))
      (fun r hr => ⟨hr.1, le_of_lt hr.2⟩)
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor] using h.mono_of_mem_nhdsWithin hmem

theorem scalar_eq_of_initial_eq {s₁ s₂ : ℝ} (G₁ : P.IncomingSlab a s₁)
    (G₂ : P.IncomingSlab a s₂) (h : G₁.flow.metric a = G₂.flow.metric a)
    {t : ℝ} (ht : t ∈ Ico a (min s₁ s₂)) :
    G₁.flow.scalar t = G₂.flow.scalar t := by
  unfold DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar
  rw [metric_eq_on_Ico_of_initial G₁ G₂ h t ht]

theorem riemannNorm_eq_of_initial_eq {s₁ s₂ : ℝ} (G₁ : P.IncomingSlab a s₁)
    (G₂ : P.IncomingSlab a s₂) (h : G₁.flow.metric a = G₂.flow.metric a)
    {t : ℝ} (ht : t ∈ Ico a (min s₁ s₂)) :
    G₁.riemannNorm t = G₂.riemannNorm t := by
  funext x
  unfold riemannNorm DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04
  rw [metric_eq_on_Ico_of_initial G₁ G₂ h t ht]

theorem rmNormSq_eq_of_initial_eq {s₁ s₂ : ℝ} (G₁ : P.IncomingSlab a s₁)
    (G₂ : P.IncomingSlab a s₂) (h : G₁.flow.metric a = G₂.flow.metric a)
    {t : ℝ} (ht : t ∈ Ico a (min s₁ s₂)) :
    FlowMetricBall.rmNormSq G₁.flow t = FlowMetricBall.rmNormSq G₂.flow t := by
  funext x
  unfold FlowMetricBall.rmNormSq DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04
  rw [metric_eq_on_Ico_of_initial G₁ G₂ h t ht]

theorem isRmControlled_of_initial_eq {s₁ s₂ : ℝ} (G₁ : P.IncomingSlab a s₁)
    (G₂ : P.IncomingSlab a s₂) (h : G₁.flow.metric a = G₂.flow.metric a)
    {τ₁ : (Analysis.TimeInterval.RealTimeInterval.closedOpen a s₁ G₁.lt).FlowTime}
    {τ₂ : (Analysis.TimeInterval.RealTimeInterval.closedOpen a s₂ G₂.lt).FlowTime} (hτ : (τ₁ : ℝ) = τ₂)
    (B₁ : FlowMetricBall G₁.flow τ₁) (B₂ : FlowMetricBall G₂.flow τ₂)
    (hc : B₂.center = B₁.center) (hr : B₂.radius = B₁.radius) (hB : B₁.IsRmControlled) :
    B₂.IsRmControlled := by
  obtain ⟨hsub, hbound⟩ := hB
  have hτ₂ : (τ₂ : ℝ) < s₂ := (show (τ₂ : ℝ) ∈ Ico a s₂ from τ₂.2).2
  have hmem : ∀ t ∈ Icc ((τ₂ : ℝ) - B₂.radius ^ 2) τ₂, t ∈ Ico a (min s₁ s₂) := by
    intro t ht
    rw [hr, ← hτ] at ht
    have h1 : t ∈ Ico a s₁ := hsub ht
    exact ⟨h1.1, lt_min h1.2 (ht.2.trans_lt (hτ ▸ hτ₂))⟩
  refine ⟨fun t ht => ?_, fun t ht x hx => ?_⟩
  · have ht' := hmem t ht
    exact ⟨ht'.1, ht'.2.trans_le (min_le_right _ _)⟩
  · have hm := metric_eq_on_Ico_of_initial G₁ G₂ h t (hmem t ht)
    have ht' : t ∈ Icc ((τ₁ : ℝ) - B₁.radius ^ 2) τ₁ := by rwa [hr, ← hτ] at ht
    have hx' : x ∈ B₁.setAt t := by
      simpa only [FlowMetricBall.setAt, mem_ofPred_eq, hc, hr, hm] using hx
    have hk := hbound t ht' x hx'
    simpa only [hr, FlowMetricBall.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04, hm] using hk

theorem isKappaNoncollapsed_of_initial_eq {s₁ s₂ : ℝ} (G₁ : P.IncomingSlab a s₁)
    (G₂ : P.IncomingSlab a s₂) (h : G₁.flow.metric a = G₂.flow.metric a)
    {τ₁ : (Analysis.TimeInterval.RealTimeInterval.closedOpen a s₁ G₁.lt).FlowTime}
    {τ₂ : (Analysis.TimeInterval.RealTimeInterval.closedOpen a s₂ G₂.lt).FlowTime} (hτ : (τ₁ : ℝ) = τ₂)
    (B₁ : FlowMetricBall G₁.flow τ₁) (B₂ : FlowMetricBall G₂.flow τ₂)
    (hc : B₂.center = B₁.center) (hr : B₂.radius = B₁.radius) {κ : ℝ}
    (hB : B₁.IsKappaNoncollapsed κ) : B₂.IsKappaNoncollapsed κ := by
  have hτ₁ : (τ₁ : ℝ) ∈ Ico a s₁ := τ₁.2
  have hτ₂ : (τ₂ : ℝ) ∈ Ico a s₂ := τ₂.2
  have hm := metric_eq_on_Ico_of_initial G₁ G₂ h τ₁ ⟨hτ₁.1, lt_min hτ₁.2 (hτ ▸ hτ₂.2)⟩
  have hvol : B₂.volume = B₁.volume := by
    simp only [FlowMetricBall.volume, FlowMetricBall.set,
      FlowMetricBall.setAt, Analysis.Integration.Measure.Family.volumeMeasureOn_eq_metric,
      hc, hr, ← hτ, hm]
  simp only [FlowMetricBall.IsKappaNoncollapsed, hr, hvol]
  exact hB

end IncomingSlab

theorem exists_uniform_kappaNoncollapsed_initial (P : OrientedThreeStage.{u}) (g : P.Metric)
    {ρ : ℝ} (hnc : ∀ (s : ℝ) (G : P.IncomingSlab 0 s), G.flow.metric 0 = g →
      RicciFlow.Noncollapsing.NoLocalCollapsing G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) ρ) :
    ∃ κ > 0, ∃ η > 0, ∀ (s : ℝ) (G : P.IncomingSlab 0 s), G.flow.metric 0 = g →
      ∀ (τ : (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 s G.lt).FlowTime)
        (B : FlowMetricBall G.flow τ), (τ : ℝ) ≤ η → B.radius ≤ ρ →
          B.IsRmControlled → B.IsKappaNoncollapsed κ := by
  obtain ⟨s₀, hs₀, G₀, hG₀⟩ := P.exists_incomingSlab_metric_eq g 0
  obtain ⟨κ, hκ, -, hK⟩ := hnc s₀ G₀ hG₀
  refine ⟨κ, hκ, s₀ / 2, half_pos hs₀, ?_⟩
  intro s G hG τ B hτη hBρ hB
  have hinit : G.flow.metric 0 = G₀.flow.metric 0 := hG.trans hG₀.symm
  have hτ : (τ : ℝ) ∈ Ico 0 s := τ.2
  have hτ₀ : (τ : ℝ) ∈ (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 s₀ G₀.lt).carrier :=
    ⟨hτ.1, by linarith⟩
  let τ₀ : (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 s₀ G₀.lt).FlowTime := ⟨τ, hτ₀⟩
  let B₀ : FlowMetricBall G₀.flow τ₀ := ⟨B.center, B.radius, B.radius_pos⟩
  have hB₀ := hK τ₀ B₀ hBρ
    (IncomingSlab.isRmControlled_of_initial_eq G G₀ hinit rfl B B₀ rfl rfl hB)
  exact IncomingSlab.isKappaNoncollapsed_of_initial_eq G₀ G hinit.symm rfl B₀ B rfl rfl hB₀



end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage
