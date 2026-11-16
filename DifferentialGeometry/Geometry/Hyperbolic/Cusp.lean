module

public import DifferentialGeometry.Geometry.Hyperbolic.CuspCurvatureFields

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Hyperbolic

abbrev CuspHalfSpace := Topology.Torus × EuclideanHalfSpace 1

def cuspDepth : ℝ := 100

def cuspDomain : Set CuspHalfSpace := {p | p.2.val 0 < cuspDepth}

structure HyperbolicCusp where
  torusMetric : SmoothRiemannianMetric torusModel Topology.Torus
  torus_flat : ∀ (p : Topology.Torus) (v w : TangentSpace torusModel p),
    metricRm04StandardAt torusMetric p v w w v = 0
  metric : SmoothRiemannianMetric halfCollarModel CuspHalfSpace
  metric_formula : ∀ (p : CuspHalfSpace) (v w : TangentSpace halfCollarModel p),
    metric.inner p v w = v.2 0 * w.2 0 +
      Real.exp (-p.2.val 0) * torusMetric.inner p.1 v.1 w.1

theorem cusp_constant_sectional_curvature (H : HyperbolicCusp)
    (p : CuspHalfSpace) (v w : TangentSpace halfCollarModel p) :
    metricRm04StandardAt H.metric p v w w v =
      -(1 / 4 : ℝ) * (H.metric.inner p v v * H.metric.inner p w w -
        H.metric.inner p v w ^ 2) := by
  exact cusp_constant_sectional_curvature_of_fields H.torusMetric H.torus_flat H.metric
    H.metric_formula p v w

theorem HyperbolicCusp.inner_le_exp_frozen (Hc : HyperbolicCusp) {p : CuspHalfSpace}
    {z₀ a : ℝ} (hz : |p.2.val 0 - z₀| ≤ a) (v : TangentSpace halfCollarModel p) :
    Real.exp (-a) * (v.2 0 ^ 2 + Real.exp (-z₀) * Hc.torusMetric.inner p.1 v.1 v.1) ≤
        Hc.metric.inner p v v ∧
      Hc.metric.inner p v v ≤
        Real.exp a * (v.2 0 ^ 2 + Real.exp (-z₀) * Hc.torusMetric.inner p.1 v.1 v.1) := by
  have hq : 0 ≤ Hc.torusMetric.inner p.1 v.1 v.1 := metric_inner_self_nonneg _ _ _
  have hv : 0 ≤ v.2 0 ^ 2 := sq_nonneg _
  have ha : 0 ≤ a := (abs_nonneg _).trans hz
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  have he1 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2 : 1 ≤ Real.exp a := Real.one_le_exp ha
  have hlow : Real.exp (-a) * Real.exp (-z₀) ≤ Real.exp (-p.2.val 0) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hup : Real.exp (-p.2.val 0) ≤ Real.exp a * Real.exp (-z₀) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [Hc.metric_formula]
  constructor
  · have h1 : Real.exp (-a) * v.2 0 ^ 2 ≤ v.2 0 * v.2 0 := by nlinarith
    have h2 : Real.exp (-a) * Real.exp (-z₀) * Hc.torusMetric.inner p.1 v.1 v.1 ≤
        Real.exp (-p.2.val 0) * Hc.torusMetric.inner p.1 v.1 v.1 :=
      mul_le_mul_of_nonneg_right hlow hq
    nlinarith
  · have h1 : v.2 0 * v.2 0 ≤ Real.exp a * v.2 0 ^ 2 := by nlinarith
    have h2 : Real.exp (-p.2.val 0) * Hc.torusMetric.inner p.1 v.1 v.1 ≤
        Real.exp a * Real.exp (-z₀) * Hc.torusMetric.inner p.1 v.1 v.1 :=
      mul_le_mul_of_nonneg_right hup hq
    nlinarith

end DifferentialGeometry.Geometry.Hyperbolic
