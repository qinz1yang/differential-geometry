module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Basic.Real.Basic
public import DifferentialGeometry.Analysis.Integration.Measure.HalfBallRatio
public import DifferentialGeometry.Geometry.Comparison.Volume.FirstCrossingScale
public import DifferentialGeometry.Geometry.Hyperbolic.Cusp

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Hyperbolic

theorem torus_halfBall_div_cube_antitone_of_area_ratio (Hc : HyperbolicCusp) (x : Topology.Torus)
    (hratio : ∀ s b : ℝ, 0 < s → s ≤ b →
      (ballVolume Hc.torusMetric x b).toReal / b ^ 2 ≤ (ballVolume Hc.torusMetric x s).toReal / s ^ 2)
    {z₁ s b : ℝ} (hz₁ : 0 ≤ z₁) (hs : 0 < s) (hsb : s ≤ b) :
    (∫ y in max (-b) (-z₁)..b, (ballVolume Hc.torusMetric x (Real.sqrt (b ^ 2 - y ^ 2))).toReal) /
        b ^ 3 ≤
      (∫ y in max (-s) (-z₁)..s, (ballVolume Hc.torusMetric x (Real.sqrt (s ^ 2 - y ^ 2))).toReal) /
        s ^ 3 := by
  let : MeasurableSpace Topology.Torus := borel Topology.Torus
  have hfin := Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
    (I := torusModel) (M := Topology.Torus) Hc.torusMetric
  have hmono : Monotone fun r : ℝ => (ballVolume Hc.torusMetric x r).toReal := by
    intro r t hrt
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_lt_ofReal_monotone _ (riemannianEDistOf Hc.torusMetric x) hrt)
  exact DifferentialGeometry.Analysis.halfBall_slice_integral_div_cube_antitone
    (fun _ => ENNReal.toReal_nonneg) hmono hratio hz₁ hs hsb

end DifferentialGeometry.Geometry.Hyperbolic
