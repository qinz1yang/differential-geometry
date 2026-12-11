module

public import DifferentialGeometry.Analysis.ODE.BackwardBarrier
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingScalarEvolutionRate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabSpatialNoncollapsing

public section

section

open DifferentialGeometry.Analysis.ODE

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open scoped Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem flow_scalar_tendsto_of_regularCrossing {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : EventData.MetricCutCapEvent P Q a s) {p : P.Carrier} {q : Q.Carrier} (h : E.RegularCrossing p q) :
    Tendsto (fun t => E.incoming.flow.scalar t p) (𝓝[<] s)
      (𝓝 (metricScalarAt E.outputMetric q)) := by
  let x : E.incoming.terminalRegularOpen := ⟨p, EventData.MetricCutCapEvent.RegularCrossing.mem_terminalRegularRegion E h⟩
  have h1 := E.terminal.tendsto_metricScalarAt x
  have h2 : metricScalarAt E.terminal.metric x = metricScalarAt E.outputMetric q :=
    EventData.MetricCutCapEvent.RegularCrossing.scalar_eq E (p := x) h
  rw [h2] at h1
  exact h1

theorem incoming_scalar_backward_barrier {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) (y : P.Carrier) {θ : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hP2 : ∀ t ∈ Ioo a s, θ t < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2)
    {M β σ0 L c : ℝ} (hac : a ≤ c) (hβ : 0 < β) (hβM : β * M < 1) (hσ0 : 0 ≤ σ0)
    (hθ : ∀ t ∈ Ioo a s, θ t ≤ M) (hden : 0 < β - 2 * C * (σ0 + (s - c)))
    (hL : Tendsto (fun v => G.flow.scalar v y) (𝓝[<] s) (𝓝 L))
    (hLB : L ≤ (β - 2 * C * σ0)⁻¹) :
    ∀ t ∈ Ioo c s, G.flow.scalar t y ≤ (β - 2 * C * (σ0 + (s - t)))⁻¹ := by
  intro t ht
  set den0 : ℝ := β - 2 * C * (σ0 + (s - t)) with hden0
  have hden0pos : 0 < den0 := by
    have : 2 * C * (σ0 + (s - t)) ≤ 2 * C * (σ0 + (s - c)) :=
      mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity)
    linarith
  set ε0 : ℝ := den0 / (2 * C) with hε0
  have hε0pos : 0 < ε0 := by positivity
  let ψ : ℝ → ℝ := fun ε => (β - 2 * C * (σ0 + ε + (s - t)))⁻¹
  have hψ0 : ψ 0 = den0⁻¹ := by simp only [ψ, hden0, add_zero]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), G.flow.scalar t y ≤ ψ ε := by
    filter_upwards [Ioo_mem_nhdsGT hε0pos] with ε hε
    have hdenε : 0 < β - 2 * C * (σ0 + ε + (s - t)) := by
      have : 2 * C * ε < den0 := by
        have := hε.2
        rw [hε0, lt_div_iff₀ (by positivity)] at this
        linarith
      simp only [hden0] at this
      linarith
    have hdenσ : 0 < β - 2 * C * (σ0 + ε) := by
      have : 2 * C * (σ0 + ε) ≤ 2 * C * (σ0 + ε + (s - t)) :=
        mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
      linarith
    have hlt : (β - 2 * C * σ0)⁻¹ < (β - 2 * C * (σ0 + ε))⁻¹ := by
      rw [inv_lt_inv₀ (by nlinarith [hε.1]) hdenσ]
      nlinarith [hε.1]
    have hLlt : L < (β - 2 * C * (σ0 + ε))⁻¹ := lt_of_le_of_lt hLB hlt
    obtain ⟨b, hb1, hb2⟩ := ((hL.eventually (gt_mem_nhds hLlt)).and
      (Ioo_mem_nhdsLT ht.2)).exists
    have hcb : Icc t b ⊆ Ioo a s := fun v hv =>
      ⟨lt_of_le_of_lt hac (lt_of_lt_of_le ht.1 hv.1), lt_of_le_of_lt hv.2 hb2.2⟩
    have hder : ∀ v ∈ Icc t b, HasDerivAt (fun w => G.flow.scalar w y)
        (scalarEvolutionRate (G.flow.metric v) y) v := fun v hv =>
      G.hasDerivAt_scalar_scalarEvolutionRate (hcb hv) y
    have hbar := backward_barrier (f := fun w => G.flow.scalar w y) (c := t) (b := b) (M := M)
      (C := C) (β := β) (σ0 := σ0 + ε) hC hβ hβM (by linarith [hε.1])
      (by
        have : 2 * C * (σ0 + ε + (b - t)) ≤ 2 * C * (σ0 + ε + (s - t)) :=
          mul_le_mul_of_nonneg_left (by linarith [hb2.2]) (by positivity)
        linarith)
      (fun v hv => (hder v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hder v (Ioc_subset_Icc_self hv)).differentiableAt.differentiableWithinAt)
      (fun v hv hMv => hP2 v (hcb (Ioc_subset_Icc_self hv))
        (lt_of_le_of_lt (hθ v (hcb (Ioc_subset_Icc_self hv))) hMv))
      (by simpa only [mul_add, add_assoc] using hb1.le)
    have h1 := hbar t ⟨le_rfl, hb2.1.le⟩
    refine h1.trans ?_
    apply inv_anti₀ hdenε
    have : 2 * C * (σ0 + ε + (b - t)) ≤ 2 * C * (σ0 + ε + (s - t)) :=
      mul_le_mul_of_nonneg_left (by linarith [hb2.2]) (by positivity)
    linarith
  have hcont : Tendsto ψ (𝓝[>] (0 : ℝ)) (𝓝 (ψ 0)) := by
    have : ContinuousAt ψ 0 := by
      refine ContinuousAt.inv₀ (by fun_prop) ?_
      simp only [add_zero]
      exact hden0pos.ne'
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hcont hev
  rwa [hψ0] at this

end DifferentialGeometry.RicciFlow.LongTime
end
end

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem scalar_continuousWithinAt_initial {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) (y : P.Carrier) :
    ContinuousWithinAt (fun v => G.flow.scalar v y) (Ico a s) a := by
  set φ := extChartAt DifferentialGeometry.Topology.Manifold.Background.ThreeModel y with hφ
  set W := interior φ.target with hWdef
  let F : ℝ × DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace → ℝ := fun z =>
    DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) y
      (metricScalarAt (G.flow.metric z.1)) z.2
  have hF : ContDiffOn ℝ ∞ F (Ico a s ×ˢ W) :=
    DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.scalarOnE_contDiffOn_of_chartGramFamilySmoothWithinOn _ y
      (G.chartGramFamilySmoothWithinOn_Ico y)
  have hW : W = φ.target := (isOpen_extChartAt_target y).interior_eq
  have hya : (a, φ y) ∈ Ico a s ×ˢ W :=
    ⟨⟨le_rfl, G.lt⟩, by rw [hW]; exact mem_extChartAt_target y⟩
  have hfun : (fun v => G.flow.scalar v y) = fun v => F (v, φ y) := by
    funext v
    exact (DifferentialGeometry.Geometry.Coordinates.Fields.scalarOnE_extChartAt y _
      (mem_extChartAt_source y)).symm
  rw [hfun]
  have hpair : ContinuousWithinAt (fun v : ℝ => (v, φ y)) (Ico a s) a :=
    continuousWithinAt_id.prodMk continuousWithinAt_const
  have hmaps : MapsTo (fun v : ℝ => (v, φ y)) (Ico a s) (Ico a s ×ˢ W) :=
    fun v hv => ⟨hv, by rw [hW]; exact mem_extChartAt_target y⟩
  exact ContinuousWithinAt.comp (g := F) (f := fun v : ℝ => (v, φ y))
    (hF.continuousOn.continuousWithinAt hya) hpair hmaps

theorem incoming_scalar_backward_barrier_Ico {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (G : P.IncomingSlab a s) (y : P.Carrier) {θ : ℝ → ℝ} {C : ℝ} (hC : 0 < C)
    (hP2 : ∀ t ∈ Ioo a s, θ t < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ C * G.flow.scalar t y ^ 2)
    {M β σ0 L c : ℝ} (hac : a ≤ c) (hcs : c < s) (hβ : 0 < β) (hβM : β * M < 1) (hσ0 : 0 ≤ σ0)
    (hθ : ∀ t ∈ Ioo a s, θ t ≤ M) (hden : 0 < β - 2 * C * (σ0 + (s - c)))
    (hL : Tendsto (fun v => G.flow.scalar v y) (𝓝[<] s) (𝓝 L))
    (hLB : L ≤ (β - 2 * C * σ0)⁻¹) :
    ∀ t ∈ Ico c s, G.flow.scalar t y ≤ (β - 2 * C * (σ0 + (s - t)))⁻¹ := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hlt
  · have hmem : Ico c s ∈ 𝓝[>] c :=
      mem_of_superset (Ioo_mem_nhdsGT hcs) Ioo_subset_Ico_self
    have hT : Tendsto (fun v => G.flow.scalar v y) (𝓝[>] c) (𝓝 (G.flow.scalar c y)) :=
      ((DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.continuousWithinAt_scalar_time G y ⟨hac, hcs⟩).mono (Ico_subset_Ico_left hac)).tendsto.mono_left
        (nhdsWithin_le_of_mem hmem)
    have hψ : Tendsto (fun v => (β - 2 * C * (σ0 + (s - v)))⁻¹) (𝓝[>] c)
        (𝓝 ((β - 2 * C * (σ0 + (s - c)))⁻¹)) := by
      have : ContinuousAt (fun v : ℝ => (β - 2 * C * (σ0 + (s - v)))⁻¹) c :=
        ContinuousAt.inv₀ (by fun_prop) hden.ne'
      exact this.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hT hψ ?_
    filter_upwards [Ioo_mem_nhdsGT hcs] with v hv
    exact incoming_scalar_backward_barrier G y hC hP2 hac hβ hβM hσ0 hθ hden hL hLB v hv
  · exact incoming_scalar_backward_barrier G y hC hP2 hac hβ hβM hσ0 hθ hden hL hLB t ⟨hlt, ht.2⟩

end DifferentialGeometry.RicciFlow.LongTime
