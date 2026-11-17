module

public import DifferentialGeometry.Geometry.Collapse.BoundaryScale.TorusAreaRatio
public import DifferentialGeometry.Analysis.Integration.Measure.SliceVolume
public import DifferentialGeometry.Geometry.Hyperbolic.CuspVolume

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Topology.ThreeManifold
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Collapse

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
