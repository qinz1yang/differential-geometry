module

public import DifferentialGeometry.Geometry.Neck.SpatialNeckBandBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckWideBand
public import DifferentialGeometry.Geometry.Neck.ChartHeight
public import DifferentialGeometry.Geometry.Metric.ChartDistance.HeightBand
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CapWindowRadialDistance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NeckScaleComparison
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StaticCapSeparation

public section

section

set_option autoImplicit false

noncomputable section

open Bundle Filter Set MeasureTheory Manifold DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal NNReal

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace in
theorem mem_backwardNeck_range_of_dist_lt {H : EventData.ObservedHistory.{u}}
    {parameters : CutoffParameters} {e₁ e₂ : Fin H.eventCount}
    (G₂ : GeometricCutoffRecord H e₂ parameters) (α : (H.event e₂).transition.trace.tubes.Index)
    (hδ : G₂.delta α ≤ 1 / 40000) (hji : e₁.val < e₂.val) (hlt : H.time e₁.succ < H.time e₂.succ)
    (hhalf : H.time e₂.succ - H.time e₁.succ ≤ (G₂.nominalRadius ⟨α⟩) ^ 2 / 2)
    (hn : H.time e₂.succ - (G₂.nominalRadius ⟨α⟩) ^ 2 <
      H.time (⟨e₁.val + 1, by omega⟩ : Fin H.eventCount).succ)
    (w₀ : Neck.StaticCap.neckBuffer (G₂.delta α)) {h₀ : ℝ} (hh₀ : |w₀.1.2| ≤ h₀) (hh₀L : h₀ < (G₂.delta α)⁻¹)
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
  have hgs : (H.event nx).incoming.flow.metric (H.time e₁.succ) =
      (H.event e₁).outputMetric := by
    change (H.event nx).incoming.flow.metric (H.time nx.castSucc) = _
    rw [H.event_initial nx, H.event_output e₁]
    rfl
  let gm := scaleMetric (r ^ 2)⁻¹ (inv_pos.mpr hr2) (H.event e₁).outputMetric
  have hband := DifferentialGeometry.Geometry.Neck.chart_band_estimates_wide (B.stageChart_smooth nx hnx hn) gm (B.metric v)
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
      |Neck.chartHeight (B.stageChart nx hnx hn) p| ≤ (G₂.delta α)⁻¹ →
      ∀ w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel p,
      (show ℝ from mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel 𝓘(ℝ, ℝ) (Neck.chartHeight (B.stageChart nx hnx hn)) p w) ^ 2 ≤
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
  exact (DifferentialGeometry.Geometry.mem_band_of_riemannianEDistOf_lt (H.event e₁).outputMetric
    (B.stageChart_smooth nx hnx hn) le_rfl hK hdz w₀ hh₀ hh₀L hq).1

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry.Geometry
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

theorem sep_closing {C s r Dx X h₀ dinv : ℝ} (hC : 0 < C) (hs : 0 < s) (hr : 0 < r)
    (hM3 : 3 / 5 ≤ C * (s ^ 2 * r ^ 2)) (hX : 0 ≤ X) (hXD : X < Dx)
    (hd : 8 * Real.sqrt (5 * C) * Dx ≤ dinv) (hd4 : 4 ≤ dinv) (hh₀ : h₀ ≤ 1 + dinv / 4) :
    Real.sqrt (3 / 2) / s * X < (dinv - h₀) * r / Real.sqrt 2 := by
  have hk := Real.sqrt_nonneg (5 * C)
  have hk2 : Real.sqrt (5 * C) ^ 2 = 5 * C := Real.sq_sqrt (by positivity)
  have h3 := Real.sqrt_nonneg 3
  have h32 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hDx : 0 < Dx := hX.trans_lt hXD
  have huk : Real.sqrt 3 ≤ r * s * Real.sqrt (5 * C) := by
    have hsq : (3 : ℝ) ≤ (r * s * Real.sqrt (5 * C)) ^ 2 := by
      have he : (r * s * Real.sqrt (5 * C)) ^ 2 = 5 * (C * (s ^ 2 * r ^ 2)) := by
        rw [mul_pow, hk2]
        ring
      rw [he]
      linarith
    calc Real.sqrt 3 ≤ Real.sqrt ((r * s * Real.sqrt (5 * C)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = r * s * Real.sqrt (5 * C) := Real.sqrt_sq (by positivity)
  have hgap : 4 * Real.sqrt (5 * C) * Dx ≤ dinv - h₀ := by linarith
  have hkey : Real.sqrt 3 * X < (dinv - h₀) * (r * s) := by
    have h1 : Real.sqrt 3 * X < Real.sqrt 3 * (4 * Dx) := by
      have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    have h2' : Real.sqrt 3 * (4 * Dx) ≤ 4 * Dx * (r * s * Real.sqrt (5 * C)) := by nlinarith
    have h3' : 4 * Dx * (r * s * Real.sqrt (5 * C)) ≤ (dinv - h₀) * (r * s) := by
      have hrs : 0 < r * s := mul_pos hr hs
      nlinarith
    linarith
  have hsplit : Real.sqrt (3 / 2) = Real.sqrt 3 / Real.sqrt 2 :=
    Real.sqrt_div (by norm_num) 2
  rw [hsplit]
  have hdiff : (dinv - h₀) * r / Real.sqrt 2 - Real.sqrt 3 / Real.sqrt 2 / s * X =
      ((dinv - h₀) * (r * s) - Real.sqrt 3 * X) / (Real.sqrt 2 * s) := by
    field_simp
  have hpos : 0 < ((dinv - h₀) * (r * s) - Real.sqrt 3 * X) / (Real.sqrt 2 * s) :=
    div_pos (by linarith) (mul_pos h2 hs)
  linarith

theorem sep_of_records :
    ∃ C : ℝ, 0 < C ∧
    ∀ {H : EventData.ObservedHistory.{u}} {p : CutoffParameters}
      (records : ∀ i, GeometricCutoffRecord H i p),
      (∀ i b, ((records i).static b).hasCanonicalWindow) →
      p.modelAccuracy ≤ 1 / 2 → 2 ≤ p.modelOrder →
    ∀ (B Q θ Dx : ℝ), 0 < Q → 0 ≤ θ → 16 * (B * θ) ≤ 1 →
    ∀ (e₁ e₂ : Fin H.eventCount) (hl : e₁.succ ≤ e₂.castSucc)
      (y : (H.stage e₂.castSucc).Carrier) (A : BackwardPointTrace H e₁.succ e₂.castSucc hl y)
      (b : (H.event e₁).RetainedBoundaryIndex) (x : Neck.StaticCap.standardCapWindow p.modelRadius),
      A.point e₁.succ le_rfl hl = ((records e₁).static b).window x →
      ‖x.val‖ < Dx → Dx ≤ p.modelRadius →
      H.time e₂.succ - H.time e₁.succ ≤ θ / Q →
      (∀ α, (records e₂).delta α *
        (8 * Real.sqrt (5 * C) * Dx + 40000 + 2 * p.recenterConstant) ≤ 1) →
      (∀ (y₂ : (H.stage e₂.succ).Carrier), (H.event e₂).RegularCrossing y y₂ →
        ∀ (b₂ : (H.event e₂).RetainedBoundaryIndex) (z₂ : Neck.StaticCap.standardCapWindow
            p.modelRadius),
          Neck.transitionEnd < ‖z₂.val‖ → ‖z₂.val‖ ≤ Neck.transitionEnd + 10 →
          ((records e₂).static b₂).neck.scale ≤ 4 * (B * Q) →
          ((records e₂).static b₂).window z₂ ≠ y₂) := by
  obtain ⟨C, hC, hM3⟩ := exists_scale_match.{u}
  refine ⟨C, hC, ?_⟩
  intro H p records hcan hε hm B Q θ Dx hQ hθ hBθ e₁ e₂ hl y A b x hanchor hxD hDx hT2 hδ
    y₂ hcross b₂ z₂ _ _ hscale heq
  set G₁ := records e₁ with hG₁
  set G₂ := records e₂ with hG₂
  set α := b₂.1.1 with hα
  set δ₂ := G₂.delta α with hδ₂def
  have hδpos : 0 < δ₂ := G₂.delta_pos α
  have hRc4 : 4 ≤ p.recenterConstant := p.recenterConstant_ge_four
  have hk := Real.sqrt_nonneg (5 * C)
  have hDx0 : 0 < Dx := (norm_nonneg x.val).trans_lt hxD
  have hδb : δ₂ * (8 * Real.sqrt (5 * C) * Dx + 40000 + 2 * p.recenterConstant) ≤ 1 := hδ α
  have hexp : δ₂ * (8 * Real.sqrt (5 * C) * Dx + 40000 + 2 * p.recenterConstant) =
      δ₂ * (8 * Real.sqrt (5 * C) * Dx) + 40000 * δ₂ + 2 * (p.recenterConstant * δ₂) := by ring
  have hn1 : 0 ≤ δ₂ * (8 * Real.sqrt (5 * C) * Dx) := by positivity
  have hn2 : 0 ≤ p.recenterConstant * δ₂ := by positivity
  have hRc : p.recenterConstant * δ₂ ≤ 1 / 2 := by linarith
  have hδ40 : δ₂ ≤ 1 / 40000 := by linarith
  have hkD : 0 ≤ 8 * Real.sqrt (5 * C) * Dx := by positivity
  have hdinv : 8 * Real.sqrt (5 * C) * Dx + 40000 + 2 * p.recenterConstant ≤ δ₂⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hδpos]
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    linarith
  have hhalf := G₂.time_sub_le_half_nominalRadius_sq (j := e₁) b₂ hQ hθ hBθ hscale hRc hT2
  have hr : 0 < G₂.nominalRadius ⟨α⟩ := G₂.nominal_pos ⟨α⟩
  have hT : H.time e₂.succ - (G₂.nominalRadius ⟨α⟩) ^ 2 < H.time e₁.succ := by
    nlinarith [pow_pos hr 2]
  have hlt : H.time e₁.succ < H.time e₂.succ :=
    H.time_strictMono (lt_of_le_of_lt hl (Fin.castSucc_lt_succ (i := e₂)))
  have hx0 : (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) ∈ Neck.StaticCap.standardCapWindow p.modelRadius := by
    change ‖(0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)‖ < p.modelRadius + 1
    rw [norm_zero]
    linarith [p.modelRadius_pos]
  obtain ⟨hji, hn, w, hw, hpx, hne⟩ :=
    G₁.sep_static hl G₂ A b x hanchor hx0 hcross b₂ z₂ heq hT
  have h4 : ((G₂.static b₂).delta)⁻¹ ≤ δ₂⁻¹ / 4 := by
    have h4' : ((G₂.static b₂).delta)⁻¹ ≤ (4 * δ₂)⁻¹ := by
      rw [G₂.recenter_delta b₂]
      exact inv_anti₀ (by positivity) (by nlinarith)
    have h4'' : (4 * δ₂)⁻¹ = δ₂⁻¹ / 4 := by
      rw [mul_inv]
      ring
    linarith
  have hwδ : |w.1.2| ≤ δ₂⁻¹ := by linarith
  have hh₀L : 1 + ((G₂.static b₂).delta)⁻¹ < δ₂⁻¹ := by linarith
  have hxR : ‖x.val‖ < p.modelRadius := hxD.trans_le hDx
  have hscale3 := hM3 G₁ G₂ b α (hcan e₁ b) hε hm hδ40 hji hlt hhalf hn w hwδ x hxR hpx
  have hM4 := (G₁.static b).window_tip_dist_le (hcan e₁ b) hε x hxR hx0
  have hq1 : 0 < (G₁.static b).neck.scale := (G₁.static b).neck.scale_pos
  have hs : 0 < Real.sqrt (G₁.static b).neck.scale := Real.sqrt_pos.mpr hq1
  have hs2 : Real.sqrt (G₁.static b).neck.scale ^ 2 = (G₁.static b).neck.scale :=
    Real.sq_sqrt hq1.le
  have hclose := sep_closing (C := C) (s := Real.sqrt (G₁.static b).neck.scale)
    (r := G₂.nominalRadius ⟨α⟩) (Dx := Dx) (X := ‖x.val‖) (h₀ := 1 + ((G₂.static b₂).delta)⁻¹)
    (dinv := δ₂⁻¹) hC hs hr (by rw [hs2]; exact hscale3) (norm_nonneg _) hxD (by linarith)
    (by linarith) (by linarith)
  have hdist : riemannianEDistOf (H.event e₁).outputMetric
      ((G₂.backward α).stageChart ⟨e₁.val + 1, by omega⟩
        (by change e₁.val + 1 ≤ e₂.val; omega) hn w)
      ((G₁.static b).window ⟨0, hx0⟩) <
      ENNReal.ofReal ((δ₂⁻¹ - (1 + ((G₂.static b₂).delta)⁻¹)) * G₂.nominalRadius ⟨α⟩ /
        Real.sqrt 2) := by
    rw [hpx]
    exact hM4.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by
      have := hclose
      have h0 : 0 ≤ Real.sqrt (3 / 2) / Real.sqrt (G₁.static b).neck.scale * ‖x.val‖ := by
        positivity
      linarith)).mpr hclose)
  obtain ⟨w', hw'⟩ := G₂.mem_backwardNeck_range_of_dist_lt α hδ40 hji hlt hhalf hn w hw
    hh₀L hdist
  exact hne w' hw'

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology
