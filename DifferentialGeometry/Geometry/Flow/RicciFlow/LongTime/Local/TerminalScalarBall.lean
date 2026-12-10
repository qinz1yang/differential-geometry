module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarBall

public section


set_option autoImplicit false

open Filter Set Bundle Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem TerminalLimitMetric.scalar_le_on_small_ball_of_gradient_bound_on_time_window_local
    {P : OrientedThreeStage.{u}} {a s c : ℝ} {G : P.IncomingSlab a s}
    (L : G.TerminalLimitMetric) {q Q : ℝ} (C : ℝ≥0)
    (hQ : 0 < Q) (hqQ : q ≤ Q) (hcs : c < s) (U : Set P.Carrier)
    (hgradient : ∀ x ∈ U, ∀ t ∈ Ioo a s, c ≤ t → q < G.flow.scalar t x →
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        |RicciFlow.Evolution.Curvature.scalarDifferential G.flow t x v| ≤ C * G.flow.scalar t x *
          Real.sqrt (G.flow.scalar t x) * Real.sqrt ((G.flow.metric t).inner x v v))
    (x : G.terminalRegularOpen)
    (hU : ∀ᶠ t in 𝓝[<] s, riemannianBallOf (G.flow.metric t) x.val
      (2 * (localPropagationRadius C / Real.sqrt (2 * Q))) ⊆ U)
    (hx : metricScalarAt L.metric x ≤ Q)
    (y : G.terminalRegularOpen)
    (hy : y ∈ riemannianClosedBallOf L.metric x
      (localPropagationRadius C / (2 * Real.sqrt (2 * Q)))) :
    metricScalarAt L.metric y ≤ 6 * Q := by
  have htwoQ : 0 < 2 * Q := by positivity
  have hrad : 0 < localPropagationRadius C / Real.sqrt (2 * Q) :=
    div_pos (localPropagationRadius_pos C.coe_nonneg) (Real.sqrt_pos.mpr htwoQ)
  have hdist : riemannianEDistOf L.metric x y <
      ENNReal.ofReal (localPropagationRadius C / Real.sqrt (2 * Q)) := by
    apply hy.trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff hrad).mpr
    have heq : localPropagationRadius C / (2 * Real.sqrt (2 * Q)) =
        (localPropagationRadius C / Real.sqrt (2 * Q)) / 2 := by ring
    rw [heq]
    exact half_lt_self hrad
  have hbase : ∀ᶠ t in 𝓝[<] s, G.flow.scalar t x.val < 2 * Q :=
    (L.tendsto_metricScalarAt x).eventually_lt_const (by linarith)
  apply le_of_tendsto (L.tendsto_metricScalarAt y)
  filter_upwards [Ioo_mem_nhdsLT G.lt, Ioo_mem_nhdsLT hcs, hbase,
    L.eventually_riemannianEDistOf_lt x y hdist, hU] with t ht hct hb hd hUt
  have hgrad (w : P.Carrier) (hwU : w ∈ U) (hw : 2 * (2 * Q) ≤ G.flow.scalar t w)
      (v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel w) :
      |RicciFlow.Evolution.Curvature.scalarDifferential G.flow t w v| ≤
        2 * C * (G.flow.scalar t w * Real.sqrt (G.flow.scalar t w)) *
          Real.sqrt ((G.flow.metric t).inner w v v) := by
    have hhigh : q < G.flow.scalar t w := by linarith
    have : 0 ≤ G.flow.scalar t w := by linarith
    have := hgradient w hwU t ht hct.1.le hhigh v
    have : 0 ≤ (C : ℝ) * G.flow.scalar t w * Real.sqrt (G.flow.scalar t w) *
        Real.sqrt ((G.flow.metric t).inner w v v) := by positivity
    nlinarith
  have hQsqrt : 0 < Real.sqrt (2 * Q) := Real.sqrt_pos.2 htwoQ
  have hsmall : (C : ℝ) *
      (2 * (localPropagationRadius C / Real.sqrt (2 * Q))) * Real.sqrt (2 * Q) <
      (Real.sqrt 2)⁻¹ - (Real.sqrt 3)⁻¹ := by
    have hCR : (C : ℝ) * localPropagationRadius C < 1 / 20 :=
      mul_localPropagationRadius_lt C.coe_nonneg
    have heq : (C : ℝ) *
        (2 * (localPropagationRadius C / Real.sqrt (2 * Q))) * Real.sqrt (2 * Q) =
        2 * ((C : ℝ) * localPropagationRadius C) := by
      field_simp [ne_of_gt hQsqrt]
    rw [heq]
    nlinarith [DifferentialGeometry.Geometry.Metric.one_div_ten_lt_inv_sqrt_two_sub_inv_sqrt_three,
      hCR]
  have hgrad' : ∀ w ∈ U, 2 * (2 * Q) ≤ G.flow.scalar t w →
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel w,
        |(NormedSpace.fromTangentSpace (G.flow.scalar t w))
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel (modelWithCornersSelf ℝ ℝ) (G.flow.scalar t) w v)| ≤
          2 * (C : ℝ) * (G.flow.scalar t w * Real.sqrt (G.flow.scalar t w)) *
            Real.sqrt ((G.flow.metric t).inner w v v) := by
    intro w hwU hw v
    change |DifferentialGeometry.RicciFlow.Evolution.Curvature.scalarDifferential
      G.flow t w v| ≤ _
    exact hgrad w hwU hw v
  have hh := DifferentialGeometry.Geometry.Metric.le_on_ball_of_gradient_bound_on_open
    (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := P.Carrier) (g := G.flow.metric t) (f := G.flow.scalar t)
    (RicciFlow.scalarSmoothOfSolution G.flow t) C.coe_nonneg htwoQ hrad hsmall U hUt hgrad'
    hb.le hd.le
  change G.flow.scalar t y.val ≤ 6 * Q
  simpa only [show (3 : ℝ) * (2 * Q) = 6 * Q by ring] using hh

theorem TerminalLimitMetric.scalar_le_on_small_ball_of_gradient_bound_local
    {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}
    (L : G.TerminalLimitMetric) {q Q : ℝ} (C : ℝ≥0)
    (hQ : 0 < Q) (hqQ : q ≤ Q) (U : Set P.Carrier)
    (hgradient : ∀ x ∈ U, ∀ t ∈ Ioo a s, q < G.flow.scalar t x →
      ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
        |RicciFlow.Evolution.Curvature.scalarDifferential G.flow t x v| ≤ C * G.flow.scalar t x *
          Real.sqrt (G.flow.scalar t x) * Real.sqrt ((G.flow.metric t).inner x v v))
    (x : G.terminalRegularOpen)
    (hU : ∀ᶠ t in 𝓝[<] s, riemannianBallOf (G.flow.metric t) x.val
      (2 * (localPropagationRadius C / Real.sqrt (2 * Q))) ⊆ U)
    (hx : metricScalarAt L.metric x ≤ Q)
    (y : G.terminalRegularOpen)
    (hy : y ∈ riemannianClosedBallOf L.metric x
      (localPropagationRadius C / (2 * Real.sqrt (2 * Q)))) :
    metricScalarAt L.metric y ≤ 6 * Q :=
  L.scalar_le_on_small_ball_of_gradient_bound_on_time_window_local C hQ hqQ G.lt U
    (fun x hx t ht _ => hgradient x hx t ht) x hU hx y hy

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab
