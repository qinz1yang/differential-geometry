module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingSliceBandEstimates
public import DifferentialGeometry.Geometry.Neck.ChartHeight

public section


set_option autoImplicit false
noncomputable section
open Set Manifold Filter
open DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section Slice

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {δ : ℝ} {k : ℕ}
  {neck : Neck.StaticCap.NormalizedNeck (H.event i).terminal.metric δ k} {r : ℝ}

theorem IncomingBackwardNeck.slice_band_estimates_wide
    (B : IncomingBackwardNeck H i neck r) (hk : 2 ≤ k) (hδ : δ ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ s : ℝ, H.time i.succ - d ≤ s → s < H.time i.succ →
      IsOpen (Set.range B.sliceChart) ∧
      ContMDiffOn Background.ThreeModel 𝓘(ℝ, ℝ) ∞ B.sliceHeight (Set.range B.sliceChart) ∧
      ∀ T : Set ℝ, (∀ z ∈ T, |z| ≤ δ⁻¹) →
        closure {p : (H.stage i.castSucc).Carrier |
            p ∈ Set.range B.sliceChart ∧ B.sliceHeight p ∈ T} ⊆
          Set.range B.sliceChart ∧
        (∀ p ∈ Set.range B.sliceChart, B.sliceHeight p ∈ T →
          3 / 5 ≤ metricScalarAt (B.sliceMetric s) p) ∧
        (∀ p ∈ Set.range B.sliceChart, B.sliceHeight p ∈ T →
          ∀ w : TangentSpace Background.ThreeModel p,
            (show ℝ from mfderiv Background.ThreeModel 𝓘(ℝ, ℝ) B.sliceHeight p w) ^ 2 ≤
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
  have ha : H.time i.succ - r ^ 2 < H.time i.succ := sub_lt_self _ hr2
  have hslab := B.metric_on_slab i le_rfl ha v ⟨by linarith, hv0⟩ (by rw [hsv]; exact hs1'')
    (by rw [hsv]; exact hs2)
  have hemb := B.stageChart_smooth i le_rfl ha
  refine ⟨Neck.isOpen_range_chart_of_embedding hemb, Neck.contMDiffOn_chartHeight hemb,
    fun T hT => ⟨DifferentialGeometry.Geometry.Neck.closure_height_set_chart hemb hT, ?_⟩⟩
  have hclosed : ∀ x : Neck.StaticCap.neckBuffer δ, x.1.2 ∈ T → x ∈ Neck.StaticCap.neckClosedTest δ := fun x hx =>
    abs_le.mp (hT _ hx)
  exact DifferentialGeometry.Geometry.Neck.chart_band_estimates_wide hemb (B.sliceMetric s) (B.metric v)
    (fun x V W => by
      change _ = (scaleMetric _ _ _).inner _ _ _
      rw [scaleMetric_inner, hslab x V W, hsv])
    (a := 3 / 5) (C := 2) (T := T)
    (fun x hx => (B.band_cyl hk hδ v ⟨hvhalf, hv0.le⟩ x (hclosed x hx)).1)
    (fun x hx w => (B.band_cyl hk hδ v ⟨hvhalf, hv0.le⟩ x (hclosed x hx)).2 w)

theorem IncomingBackwardNeck.slice_band_estimates_center
    (B : IncomingBackwardNeck H i neck r) (hk : 2 ≤ k) (hδ : δ ≤ 1 / 40000) :
    ∃ d : ℝ, 0 < d ∧ ∀ s : ℝ, H.time i.succ - d ≤ s → s < H.time i.succ →
      ∀ c₀ w : ℝ, |c₀| + w ≤ δ⁻¹ →
        closure {p : (H.stage i.castSucc).Carrier |
            p ∈ Set.range B.sliceChart ∧ |B.sliceHeight p - c₀| < w} ⊆
          Set.range B.sliceChart ∧
        (∀ p ∈ Set.range B.sliceChart, |B.sliceHeight p - c₀| < w →
          3 / 5 ≤ metricScalarAt (B.sliceMetric s) p) ∧
        (∀ p ∈ Set.range B.sliceChart, |B.sliceHeight p - c₀| < w →
          ∀ v : TangentSpace Background.ThreeModel p,
            (show ℝ from mfderiv Background.ThreeModel 𝓘(ℝ, ℝ) B.sliceHeight p v) ^ 2 ≤
              2 * (B.sliceMetric s).inner p v v) := by
  obtain ⟨d, hd, h⟩ := B.slice_band_estimates_wide hk hδ
  refine ⟨d, hd, fun s hs1 hs2 c₀ w hcw => ?_⟩
  have hT : ∀ z ∈ {z : ℝ | |z - c₀| < w}, |z| ≤ δ⁻¹ := fun z hz => by
    have h1 : |z| ≤ |c₀| + |z - c₀| := by
      calc |z| = |c₀ + (z - c₀)| := by rw [add_sub_cancel]
        _ ≤ |c₀| + |z - c₀| := abs_add_le _ _
    exact (h1.trans (by linarith [(show |z - c₀| < w from hz)]))
  exact (h s hs1 hs2).2.2 {z : ℝ | |z - c₀| < w} hT

end Slice

end DifferentialGeometry.RicciFlow.Surgery.Topology
