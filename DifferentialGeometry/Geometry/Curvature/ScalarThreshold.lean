module

public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Distance.Ball

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem metricScalarAt_le_max_of_threshold_points
    (g : SmoothRiemannianMetric I M) (p : M) {ρ q K : ℝ} (hρ : 0 < ρ)
    (hp : metricScalarAt g p ≤ q)
    (hE : ∀ y ∈ riemannianBallOf g p ρ, metricScalarAt g y = q →
      ∀ z ∈ riemannianBallOf g y (2 * ρ), metricScalarAt g z ≤ K * q) :
    ∀ z ∈ riemannianBallOf g p ρ, metricScalarAt g z ≤ max q (K * q) := by
  intro z hz
  rcases le_or_gt (metricScalarAt g z) q with hzq | hzq
  · exact hzq.trans (le_max_left _ _)
  have hconn := (isPathConnected_riemannianBallOf g p hρ).isConnected.isPreconnected
  have hpmem : p ∈ riemannianBallOf g p ρ := by
    change riemannianEDistOf g p p < ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hρ
  have hcont : Continuous (fun x : M => metricScalarAt g x) := (metricScalar_smooth g).continuous
  obtain ⟨y, hy, hyq⟩ := hconn.intermediate_value hpmem hz hcont.continuousOn ⟨hp, hzq.le⟩
  have hzy : z ∈ riemannianBallOf g y (2 * ρ) := by
    change riemannianEDistOf g y z < ENNReal.ofReal (2 * ρ)
    have h1 : riemannianEDistOf g y p < ENNReal.ofReal ρ := by
      rw [riemannianEDistOf_comm]
      exact hy
    have h2 : riemannianEDistOf g p z < ENNReal.ofReal ρ := hz
    calc riemannianEDistOf g y z ≤ riemannianEDistOf g y p + riemannianEDistOf g p z :=
          riemannianEDistOf_triangle g y p z
      _ < ENNReal.ofReal ρ + ENNReal.ofReal ρ := ENNReal.add_lt_add h1 h2
      _ = ENNReal.ofReal (2 * ρ) := by rw [two_mul, ENNReal.ofReal_add hρ.le hρ.le]
  exact (hE y hy hyq z hzy).trans (le_max_right _ _)

end DifferentialGeometry.Geometry.Curvature
