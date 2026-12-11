module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ShrinkingCylinderGauge
public import DifferentialGeometry.Geometry.Neck.StaticCap
public import DifferentialGeometry.Geometry.Neck.BufferedRotation
public import DifferentialGeometry.Geometry.Neck.Orientation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceScalar
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.TensorError
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingNeckConstruction
public import DifferentialGeometry.Geometry.Neck.NeckBandEstimates
public import DifferentialGeometry.Geometry.Neck.ChartHeight

@[expose] public section


set_option autoImplicit false
noncomputable section

open Set Manifold Filter
open DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {δ : ℝ} {k : ℕ}
  {neck : Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k} {r : ℝ}

def IncomingBackwardNeck.sliceChart (B : IncomingBackwardNeck H i neck r) :
    C(Neck.StaticCap.neckBuffer δ, (H.stage i.castSucc).Carrier) :=
  B.stageChart i le_rfl (sub_lt_self _ (pow_pos B.radius_pos 2))

def IncomingBackwardNeck.sliceHeight (B : IncomingBackwardNeck H i neck r) :
    (H.stage i.castSucc).Carrier → ℝ :=
  Neck.chartHeight (B.sliceChart : Neck.StaticCap.neckBuffer δ → (H.stage i.castSucc).Carrier)

def IncomingBackwardNeck.sliceMetric (B : IncomingBackwardNeck H i neck r) (s : ℝ) :
    SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage i.castSucc).Carrier :=
  scaleMetric (r ^ 2)⁻¹ (inv_pos.mpr (pow_pos B.radius_pos 2))
    ((H.event i).incoming.flow.metric s)

theorem IncomingBackwardNeck.slice_band_estimates (B : IncomingBackwardNeck H i neck r)
    (hk : 2 ≤ k) (hδ : δ ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ s : ℝ, H.time i.succ - d ≤ s → s < H.time i.succ →
      IsOpen (Set.range B.sliceChart) ∧
      ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ∞ B.sliceHeight (Set.range B.sliceChart) ∧
      closure {p : (H.stage i.castSucc).Carrier |
          p ∈ Set.range B.sliceChart ∧ |B.sliceHeight p| < 20} ⊆
        Set.range B.sliceChart ∧
      (∀ p ∈ Set.range B.sliceChart, |B.sliceHeight p| < 20 →
        3 / 5 ≤ metricScalarAt (B.sliceMetric s) p) ∧
      (∀ p ∈ Set.range B.sliceChart, |B.sliceHeight p| < 20 →
        ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p,
          (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) B.sliceHeight p w) ^ 2 ≤
            2 * (B.sliceMetric s).inner p w w) := by
  have hr2 : 0 < r ^ 2 := pow_pos B.radius_pos 2
  have hlt : H.time i.castSucc < H.time i.succ := (H.event i).incoming.lt
  refine ⟨min (r ^ 2 / 2) (H.time i.succ - H.time i.castSucc), lt_min (by positivity)
    (by linarith), fun s hs1 hs2 => ?_⟩
  have hs1' : H.time i.succ - r ^ 2 / 2 ≤ s := hs1.trans' (by
    linarith [min_le_left (r ^ 2 / 2) (H.time i.succ - H.time i.castSucc)])
  have hs1'' : H.time i.castSucc ≤ s := hs1.trans' (by
    linarith [min_le_right (r ^ 2 / 2) (H.time i.succ - H.time i.castSucc)])
  set v : ℝ := (s - H.time i.succ) / r ^ 2 with hvdef
  have hv0 : v < 0 := div_neg_of_neg_of_pos (by linarith) hr2
  have hvhalf : -1 / 2 ≤ v := by
    rw [hvdef, le_div_iff₀ hr2]
    linarith
  have hsv : H.time i.succ + r ^ 2 * v = s := by
    have : r ^ 2 * v = s - H.time i.succ := by
      rw [hvdef, mul_div_assoc']
      exact mul_div_cancel_left₀ _ hr2.ne'
    linarith
  have h20 : 20 ≤ δ⁻¹ := by
    have hpos := neck.delta_pos
    rw [le_inv_comm₀ (by norm_num) hpos]
    linarith
  have ha : H.time i.succ - r ^ 2 < H.time i.succ := sub_lt_self _ hr2
  have hslab := B.metric_on_slab i le_rfl ha v ⟨by linarith, hv0⟩ (by rw [hsv]; exact hs1'')
    (by rw [hsv]; exact hs2)
  refine DifferentialGeometry.Geometry.Neck.chart_band_estimates (B.stageChart_smooth i le_rfl ha) h20 (B.sliceMetric s)
    (B.metric v) ?_ (a := 3 / 5) (C := 2) ?_ ?_
  · intro x V W
    change _ = (scaleMetric _ _ _).inner _ _ _
    rw [scaleMetric_inner, hslab x V W, hsv]
  · intro x hx
    exact (B.band_cyl hk hδ v ⟨hvhalf, hv0.le⟩ x (abs_le.mp (hx.le.trans h20))).1
  · intro x hx w
    exact (B.band_cyl hk hδ v ⟨hvhalf, hv0.le⟩ x (abs_le.mp (hx.le.trans h20))).2 w

theorem IncomingBackwardNeck.slice_band_estimates_half (B : IncomingBackwardNeck H i neck r)
    (hk : 2 ≤ k) (hδ : δ ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ s : ℝ, H.time i.succ - d ≤ s → s < H.time i.succ →
      IsOpen (Set.range B.sliceChart) ∧
      ContMDiffOn DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) ∞ B.sliceHeight (Set.range B.sliceChart) ∧
      closure {p : (H.stage i.castSucc).Carrier |
          p ∈ Set.range B.sliceChart ∧ |B.sliceHeight p| < 20} ⊆
        Set.range B.sliceChart ∧
      (∀ p ∈ Set.range B.sliceChart, |B.sliceHeight p| < 20 →
        1 / 2 ≤ metricScalarAt (B.sliceMetric s) p) ∧
      (∀ p ∈ Set.range B.sliceChart, |B.sliceHeight p| < 20 →
        ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p,
          (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) B.sliceHeight p w) ^ 2 ≤
            4 * (B.sliceMetric s).inner p w w) := by
  obtain ⟨d, hd, h⟩ := B.slice_band_estimates hk hδ
  refine ⟨d, hd, fun s hs1 hs2 => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h s hs1 hs2
  refine ⟨h1, h2, h3, fun p hp hz => (by norm_num : (1 : ℝ) / 2 ≤ 3 / 5).trans (h4 p hp hz),
    fun p hp hz w => ?_⟩
  have := h5 p hp hz w
  have h0 := metric_inner_self_nonneg (B.sliceMetric s) p w
  linarith

theorem GeometricCutoffRecord.two_le_order {p : CutoffParameters}
    (R : GeometricCutoffRecord H i p) (α : (H.event i).transition.trace.tubes.Index) :
    2 ≤ R.order α :=
  (by omega : 2 ≤ p.modelOrder + 6).trans ((le_max_left _ _).trans (R.order_lower α))

end DifferentialGeometry.RicciFlow.Surgery.Topology
