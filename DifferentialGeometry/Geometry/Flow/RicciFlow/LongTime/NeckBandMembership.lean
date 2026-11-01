import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAge
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterGood
import DifferentialGeometry.Analysis.Calculus.AdapterTrunc
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BackwardTraceDistortionTerminal
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceChainCapture
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceChainBuffers
import DifferentialGeometry.Geometry.Metric.Distance.SublevelMinimizer
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceTracedPositive
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceConstants
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceTracedLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceTracedSecondLevel2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.EarlierGoodTraceLocal
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AncientTimeControlFromTracedSeed
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalAncientLimitNoncollapse
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NeckScaleComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StaticCapSeparation
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SlicePinchingLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingAncientLimitSpatialAtClosedTime
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckWideBand
import DifferentialGeometry.Geometry.Metric.ChartDistance.FirstExit
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceSliceTerminal
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Geometry.Neck.HeightBand

set_option autoImplicit false

noncomputable section

open Bundle Filter Set MeasureTheory Manifold DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

section Band

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem mem_band_of_riemannianEDistOf_lt (g : SmoothRiemannianMetric ThreeModel M)
    {δ : ℝ} {c : neckBuffer δ → M} (hc : IsSmoothEmbedding NeckCylinderModel ThreeModel ∞ c)
    {L : ℝ} (hL : L ≤ δ⁻¹) {K : ℝ≥0} (hK : 0 < K)
    (hdz : ∀ p ∈ Set.range c, |chartHeight c p| ≤ L → ∀ v : TangentSpace ThreeModel p,
      (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (chartHeight c) p v) ^ 2 ≤
        (K : ℝ) ^ 2 * g.inner p v v)
    (w₀ : neckBuffer δ) {h₀ : ℝ} (hh₀ : |w₀.1.2| ≤ h₀) (hh₀L : h₀ < L)
    {q : M} (hq : riemannianEDistOf g (c w₀) q < ENNReal.ofReal (L - h₀) / K) :
    q ∈ Set.range c ∧ |chartHeight c q| < L := by
  refine DifferentialGeometry.Geometry.mem_range_of_riemannianEDistOf_lt_of_height_bound
    g (isOpen_range_chart_of_embedding hc) ((contMDiffOn_chartHeight hc).of_le (by norm_num)) ?_ hK hdz
    w₀ ?_ hh₀L hq
  · simpa only [Set.mem_Icc, abs_le] using
      closure_height_set_chart hc (T := Set.Icc (-L) L)
        (fun z hz => (abs_le.mpr hz).trans hL)
  · simpa only [chartHeight_chart hc.isEmbedding.injective] using hh₀

end Band

namespace GeometricCutoffRecord

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem mem_backwardNeck_range_of_dist_lt {H : ObservedHistory.{u}}
    {parameters : CutoffParameters} {e₁ e₂ : Fin H.eventCount}
    (G₂ : GeometricCutoffRecord H e₂ parameters) (α : (H.event e₂).transition.trace.tubes.Index)
    (hδ : G₂.delta α ≤ 1 / 40000) (hji : e₁.val < e₂.val) (hlt : H.time e₁.succ < H.time e₂.succ)
    (hhalf : H.time e₂.succ - H.time e₁.succ ≤ (G₂.nominalRadius ⟨α⟩) ^ 2 / 2)
    (hn : H.time e₂.succ - (G₂.nominalRadius ⟨α⟩) ^ 2 <
      H.time (⟨e₁.val + 1, by omega⟩ : Fin H.eventCount).succ)
    (w₀ : neckBuffer (G₂.delta α)) {h₀ : ℝ} (hh₀ : |w₀.1.2| ≤ h₀) (hh₀L : h₀ < (G₂.delta α)⁻¹)
    {q : (H.stage e₁.succ).Carrier}
    (hq : riemannianEDistOf (H.event e₁).outputMetric
        ((G₂.backward α).stageChart ⟨e₁.val + 1, by omega⟩
          (by change e₁.val + 1 ≤ e₂.val; omega) hn w₀) q <
      ENNReal.ofReal (((G₂.delta α)⁻¹ - h₀) * G₂.nominalRadius ⟨α⟩ / Real.sqrt 2)) :
    q ∈ Set.range ((G₂.backward α).stageChart ⟨e₁.val + 1, by omega⟩
      (by change e₁.val + 1 ≤ e₂.val; omega) hn) := by
  set r := G₂.nominalRadius ⟨α⟩ with hrdef
  have hr : 0 < r := G₂.nominal_pos ⟨α⟩
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set B := G₂.backward α with hBdef
  let nx : Fin H.eventCount := ⟨e₁.val + 1, by omega⟩
  have hnx : nx.val ≤ e₂.val := by
    change e₁.val + 1 ≤ e₂.val
    omega
  set v : ℝ := (H.time e₁.succ - H.time e₂.succ) / r ^ 2 with hvdef
  have hv0 : v < 0 := div_neg_of_neg_of_pos (by linarith) hr2
  have hvhalf : -1 / 2 ≤ v := by
    rw [hvdef, le_div_iff₀ hr2]
    linarith
  have hsv : H.time e₂.succ + r ^ 2 * v = H.time e₁.succ := by
    have : r ^ 2 * v = H.time e₁.succ - H.time e₂.succ := by
      rw [hvdef, mul_div_assoc']
      exact mul_div_cancel_left₀ _ hr2.ne'
    linarith
  have hstart : H.time nx.castSucc ≤ H.time e₂.succ + r ^ 2 * v := by
    rw [hsv]
    exact le_rfl
  have hend : H.time e₂.succ + r ^ 2 * v < H.time nx.succ := by
    rw [hsv]
    exact H.time_strictMono (Fin.castSucc_lt_succ (i := nx))
  have hslab := B.metric_on_slab nx hnx hn v ⟨by linarith, hv0⟩ hstart hend
  have hgs : (H.event nx).incoming.flow.base.metric (H.time e₁.succ) =
      (H.event e₁).outputMetric := by
    change (H.event nx).incoming.flow.base.metric (H.time nx.castSucc) = _
    rw [H.event_initial nx, H.event_output e₁]
    rfl
  let gm := scaleMetric (r ^ 2)⁻¹ (inv_pos.mpr hr2) (H.event e₁).outputMetric
  have hband := chart_band_estimates_wide (B.stageChart_smooth nx hnx hn) gm (B.metric v)
    (a := 3 / 5) (C := 2) (T := Icc (-(G₂.delta α)⁻¹) (G₂.delta α)⁻¹) (by
      intro z V W
      change _ = (scaleMetric _ _ _).inner _ _ _
      rw [scaleMetric_inner, hslab z V W, hsv, hgs])
    (fun z hz => (B.band_cyl (G₂.two_le_order α) hδ v ⟨hvhalf, hv0.le⟩ z hz).1)
    (fun z hz => (B.band_cyl (G₂.two_le_order α) hδ v ⟨hvhalf, hv0.le⟩ z hz).2)
  let K : ℝ≥0 := ⟨Real.sqrt 2 / r, by positivity⟩
  have hK : 0 < K := by
    change (0 : ℝ) < Real.sqrt 2 / r
    positivity
  have hKsq : (K : ℝ) ^ 2 = 2 * (r ^ 2)⁻¹ := by
    change (Real.sqrt 2 / r) ^ 2 = _
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
  have hdz : ∀ p ∈ Set.range (B.stageChart nx hnx hn),
      |chartHeight (B.stageChart nx hnx hn) p| ≤ (G₂.delta α)⁻¹ →
      ∀ w : TangentSpace ThreeModel p,
      (show ℝ from mfderiv ThreeModel 𝓘(ℝ, ℝ) (chartHeight (B.stageChart nx hnx hn)) p w) ^ 2 ≤
        (K : ℝ) ^ 2 * (H.event e₁).outputMetric.inner p w w := by
    intro p hp hZp w
    have h := hband.2 p hp (abs_le.mp hZp) w
    rw [hKsq]
    change _ ≤ 2 * ((r ^ 2)⁻¹ * (H.event e₁).outputMetric.inner p w w) at h
    linarith
  have hthr : ENNReal.ofReal (((G₂.delta α)⁻¹ - h₀) * r / Real.sqrt 2) =
      ENNReal.ofReal ((G₂.delta α)⁻¹ - h₀) / K := by
    have hKr : ((K : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt 2 / r) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      rfl
    rw [hKr, ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    field_simp
  rw [hthr] at hq
  exact (mem_band_of_riemannianEDistOf_lt (H.event e₁).outputMetric
    (B.stageChart_smooth nx hnx hn) le_rfl hK hdz w₀ hh₀ hh₀L hq).1

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology
