module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.TorusAreaRatio
public import DifferentialGeometry.Analysis.Integration.Measure.SliceVolume

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

theorem torus_halfProduct_volume_eq (Hc : HyperbolicCusp) (x : Topology.Torus) {z₁ r : ℝ} (hr : 0 ≤ r) :
    let A : ℝ → ℝ := fun s => (ballVolume Hc.torusMetric x s).toReal
    let μ₀ := @Measure.prod Topology.Torus ℝ (borel Topology.Torus) _
      (riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric) volume
    (μ₀ {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
        (p.2 - z₁) ^ 2 + (riemannianEDistOf Hc.torusMetric x p.1).toReal ^ 2 < r ^ 2}).toReal =
      ∫ y in max (-r) (-z₁)..r, A (Real.sqrt (r ^ 2 - y ^ 2)) := by
  intro A μ₀
  let : MeasurableSpace Topology.Torus := borel Topology.Torus
  have : BorelSpace Topology.Torus := ⟨rfl⟩
  let metricTorus : PseudoMetricSpace Topology.Torus := Hc.torusMetric.toPseudoMetricSpace
  let edistTorus : EDist Topology.Torus := metricTorus.toEDist
  let μ := riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric
  have : IsFiniteMeasure μ :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := torusModel)
      (M := Topology.Torus) Hc.torusMetric
  have hball (s : ℝ) : ballVolume Hc.torusMetric x s = μ (Metric.ball x s) := by
    rw [ballVolume]
    congr 1
    ext t
    simp only [riemannianBallOf, mem_ofPred_eq, Metric.mem_ball']
    rw [← edist_lt_ofReal, SmoothRiemannianMetric.toPseudoMetricSpace_edist]
  have h := MeasureTheory.prod_halfEllipsoid_volume_eq μ x z₁ r hr
  have hset : {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
      (p.2 - z₁) ^ 2 + (riemannianEDistOf Hc.torusMetric x p.1).toReal ^ 2 < r ^ 2} =
      {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
      (p.2 - z₁) ^ 2 + (edist x p.1).toReal ^ 2 < r ^ 2} := by
    ext p
    change 0 ≤ p.2 ∧
        (p.2 - z₁) ^ 2 + (riemannianEDistOf Hc.torusMetric x p.1).toReal ^ 2 < r ^ 2 ↔
      0 ≤ p.2 ∧
        (p.2 - z₁) ^ 2 + (edist x p.1).toReal ^ 2 < r ^ 2
    rw [← SmoothRiemannianMetric.toPseudoMetricSpace_edist (I := torusModel)
      (M := Topology.Torus) Hc.torusMetric]
  have hμ : (μ₀ {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
      (p.2 - z₁) ^ 2 + (riemannianEDistOf Hc.torusMetric x p.1).toReal ^ 2 < r ^ 2}) =
      (μ.prod volume) {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
      (p.2 - z₁) ^ 2 + (edist x p.1).toReal ^ 2 < r ^ 2} := by
    rw [hset]
  have hmeasure : μ₀ {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧
      (p.2 - z₁) ^ 2 + (riemannianEDistOf Hc.torusMetric x p.1).toReal ^ 2 < r ^ 2} =
      ENNReal.ofReal (∫ y in max (-r) (-z₁)..r,
        (μ (Metric.ball x (Real.sqrt (r ^ 2 - y ^ 2)))).toReal) := by
    rw [hμ]
    exact h
  let B : ℝ → ℝ := fun y => (μ (Metric.ball x (Real.sqrt (r ^ 2 - y ^ 2)))).toReal
  have hB0 : ∀ y, r ^ 2 - y ^ 2 ≤ 0 → B y = 0 := by
    intro y hy
    simp only [B, Real.sqrt_eq_zero'.2 hy, Metric.ball_zero, measure_empty,
      ENNReal.toReal_zero]
  have hI : 0 ≤ ∫ y in max (-r) (-z₁)..r, B y := by
    by_cases hle : max (-r) (-z₁) ≤ r
    · apply intervalIntegral.integral_nonneg hle
      intro y hy
      exact ENNReal.toReal_nonneg
    · have hzero : ∫ y in max (-r) (-z₁)..r, B y = 0 := by
        apply intervalIntegral.integral_zero_ae
        filter_upwards with y hy
        rw [uIoc_of_ge (le_of_not_ge hle)] at hy
        apply hB0
        nlinarith [hr, hy.1, sq_nonneg (y - r)]
      rw [hzero]
  rw [hmeasure]
  rw [ENNReal.toReal_ofReal hI]
  apply intervalIntegral.integral_congr
  intro y hy
  simp only [A, B, hball]


theorem torus_halfProduct_volume_div_cube_antitone (Hc : HyperbolicCusp) (x : Topology.Torus)
    {z₁ s b : ℝ} (hz₁ : 0 ≤ z₁) (hs : 0 < s) (hsb : s ≤ b) :
    let F : ℝ → ℝ := fun r =>
      ((@Measure.prod Topology.Torus ℝ (borel Topology.Torus) _
        (riemannianVolumeMeasure torusModel Topology.Torus Hc.torusMetric) volume)
        {p : Topology.Torus × ℝ | 0 ≤ p.2 ∧ (p.2 - z₁) ^ 2 +
          (riemannianEDistOf Hc.torusMetric x p.1).toReal ^ 2 < r ^ 2}).toReal
    F b / b ^ 3 ≤ F s / s ^ 3 := by
  intro F
  have hb : 0 < b := hs.trans_le hsb
  have hFb := torus_halfProduct_volume_eq Hc x (z₁ := z₁) hb.le
  have hFs := torus_halfProduct_volume_eq Hc x (z₁ := z₁) hs.le
  simp only at hFb hFs
  change F b = _ at hFb
  change F s = _ at hFs
  rw [hFb, hFs]
  exact torus_halfBall_div_cube_antitone Hc x hz₁ hs hsb

end DifferentialGeometry.Geometry.Collapse
