module

public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Topology.Manifold.Background

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry
open DifferentialGeometry.Topology.Manifold.Background
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Curvature

theorem exists_metricScalarAt_eq_of_mem_ball_of_lt_of_le {M : Type*} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric ThreeModel M) (p y : M) {r c : ℝ} (hr : 0 < r)
    (hy : y ∈ riemannianBallOf g p r) (hp : metricScalarAt g p < c)
    (hyc : c ≤ metricScalarAt g y) :
    ∃ z ∈ riemannianBallOf g p r, metricScalarAt g z = c ∧ z ∈ connectedComponent p := by
  have hpc := isPathConnected_riemannianBallOf (I := ThreeModel) g p hr
  have hpm : p ∈ riemannianBallOf g p r := by
    change riemannianEDistOf g p p < ENNReal.ofReal r
    rw [riemannianEDistOf_self]; exact ENNReal.ofReal_pos.mpr hr
  have hcont : Continuous (metricScalarAt g) := (metricScalar_smooth g).continuous
  have := hpc.isConnected.isPreconnected.intermediate_value hpm hy hcont.continuousOn
    ⟨hp.le, hyc⟩
  obtain ⟨z, hz, hzc⟩ := this
  exact ⟨z, hz, hzc, hpc.isConnected.isPreconnected.subset_connectedComponent hpm hz⟩

theorem exists_metricScalarAt_eq_of_lt_of_ge {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric ThreeModel M) (p : M) {ρ c : ℝ} (hρ : 0 < ρ)
    {y₁ y₂ : M} (hy₁ : y₁ ∈ riemannianBallOf g p ρ) (hy₂ : y₂ ∈ riemannianBallOf g p ρ)
    (h₁ : metricScalarAt g y₁ ≤ c) (h₂ : c ≤ metricScalarAt g y₂) :
    ∃ z ∈ riemannianBallOf g p ρ, metricScalarAt g z = c := by
  have hpc := isPathConnected_riemannianBallOf (I := ThreeModel) g p hρ
  have hcont : Continuous (metricScalarAt g) := (metricScalar_smooth g).continuous
  exact hpc.isConnected.isPreconnected.intermediate_value hy₁ hy₂ hcont.continuousOn ⟨h₁, h₂⟩

end DifferentialGeometry.Geometry.Curvature
