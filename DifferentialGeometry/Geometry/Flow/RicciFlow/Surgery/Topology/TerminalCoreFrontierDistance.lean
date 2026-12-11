module

public import DifferentialGeometry.Geometry.Metric.InverseSqrtGradientBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Regularity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.Terminal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarBall
public import DifferentialGeometry.Geometry.Metric.Distance.ScalarGradient

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.inv_sqrt_sub_inv_sqrt_scalar_le_of_gradientBoundBefore
    (L : G.TerminalLimitMetric) {Cgrad : ℝ≥0} {q m r : ℝ}
    (hgrad : G.GradientBoundBefore Cgrad q s) (hqm : q < m) {x y : G.terminalRegularOpen}
    (hx : m < metricScalarAt L.metric x) (hy : metricScalarAt L.metric y < m)
    (hxy : riemannianEDistOf L.metric x y < ENNReal.ofReal r) :
    (Real.sqrt m)⁻¹ - (Real.sqrt (metricScalarAt L.metric x))⁻¹ ≤ Cgrad / 2 * r := by
  have hr : 0 ≤ r := by
    by_contra hneg
    rw [ENNReal.ofReal_of_nonpos (not_le.mp hneg).le] at hxy
    exact ENNReal.not_lt_zero hxy
  rcases le_or_gt m 0 with hm0 | hm0
  · rw [Real.sqrt_eq_zero'.mpr hm0, inv_zero, zero_sub]
    exact (neg_nonpos.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans (by positivity)
  have hxpos : 0 < metricScalarAt L.metric x := hm0.trans hx
  have hlim : Tendsto (fun t => (Real.sqrt m)⁻¹ -
      (Real.sqrt (metricScalarAt (G.flow.metric t) x.1))⁻¹) (𝓝[<] s)
      (𝓝 ((Real.sqrt m)⁻¹ - (Real.sqrt (metricScalarAt L.metric x))⁻¹)) :=
    ((L.tendsto_metricScalarAt x).sqrt.inv₀ (Real.sqrt_pos.mpr hxpos).ne').const_sub _
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT G.lt, (L.tendsto_metricScalarAt x).eventually (lt_mem_nhds hx),
    (L.tendsto_metricScalarAt y).eventually (gt_mem_nhds hy),
    L.eventually_riemannianEDistOf_lt x y hxy] with t ht hxt hyt hd
  exact DifferentialGeometry.inv_sqrt_sub_inv_sqrt_le_of_gradient_bound
    (g := G.flow.metric t) (f := G.flow.scalar t)
    ((RicciFlow.scalarSmoothOfSolution G.flow t).of_le (by simp))
    Cgrad.coe_nonneg hqm (fun z hz v => hgrad z t ht hz v) hxt.le hyt.le hr
    (show riemannianEDistOf (G.flow.metric t) x.1 y.1 ≤ ENNReal.ofReal r from hd.le)

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

namespace DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem ofReal_lt_riemannianEDistOf_frontier_of_gradientBoundBefore {D : OneStepIncoming.{u}}
    {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ)
    (c : ConnectedComponents D.slab.terminalRegularOpen) (hc : c ∈ P.component)
    {Cgrad : ℝ≥0} {q A : ℝ} (hgrad : D.slab.GradientBoundBefore Cgrad q D.endTime)
    (hq : 0 < q) (hA : 0 ≤ A) (x : D.slab.terminalRegularOpen)
    (hx : 2 * max (Λ * (P.coreRadius ^ 2)⁻¹) q * (1 + Cgrad * A) ^ 2 <
      metricScalarAt D.terminal.metric x) :
    ∀ w ∈ frontier (P.core c),
      ENNReal.ofReal (A / Real.sqrt (metricScalarAt D.terminal.metric x)) <
        riemannianEDistOf D.terminal.metric x w := by
  intro w hw
  set μ := max (Λ * (P.coreRadius ^ 2)⁻¹) q with hμdef
  have hμ : 0 < μ := hq.trans_le (le_max_right _ _)
  have h2μ : 0 < 2 * μ := by positivity
  have hqm : q < 2 * μ := by linarith [le_max_right (Λ * (P.coreRadius ^ 2)⁻¹) q]
  have hwμ : metricScalarAt D.terminal.metric w < 2 * μ := by
    linarith [P.frontier_scalar_le c hc hw, le_max_left (Λ * (P.coreRadius ^ 2)⁻¹) q]
  have hx' : 2 * μ * (1 + Cgrad * A) ^ 2 < metricScalarAt D.terminal.metric x := by
    simpa only [μ] using hx
  have hxμ : 2 * μ < metricScalarAt D.terminal.metric x := by
    have hCA : 0 ≤ (Cgrad : ℝ) * A := mul_nonneg Cgrad.coe_nonneg hA
    have hsq : 1 ≤ (1 + (Cgrad : ℝ) * A) ^ 2 := by
      nlinarith [sq_nonneg ((Cgrad : ℝ) * A), hCA]
    nlinarith [mul_le_mul_of_nonneg_left hsq h2μ.le]
  refine DifferentialGeometry.Geometry.Metric.ofReal_lt_riemannianEDistOf_of_inv_sqrt_gap
    D.terminal.metric Cgrad.coe_nonneg h2μ hA hx' ?_
  intro r hr hball
  exact D.terminal.inv_sqrt_sub_inv_sqrt_scalar_le_of_gradientBoundBefore hgrad hqm hxμ hwμ hball


end DifferentialGeometry.RicciFlow.Surgery.Contract.TerminalCorePresentation
