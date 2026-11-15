module

public import DifferentialGeometry.Geometry.Metric.Collar.TransverseShortcuts

@[expose] public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Metric.Collar

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

omit [T2Space M] [SigmaCompactSpace M] in
theorem exists_uniform_collar_section_diameter :
    ∃ D : ℝ, 0 < D ∧ ∀ (C : Neck.CylinderReference) (h : ℝ → SmoothRiemannianMetric Neck.CylinderModel Neck.Cylinder)
      (g : ℝ → SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M) (F : PartialDiffeomorph Neck.CylinderModel Topology.Manifold.ThreeSpaceModel Neck.Cylinder M ∞)
      (U : Set Neck.Cylinder) (times : Set ℝ) (order : ℕ) (eps z : ℝ),
      Comparison.MetricComparisonOn h g F U times order eps → h 0 = C.metric 0 → 0 ≤ eps → eps ≤ 1 →
      0 ∈ times → U ⊆ F.source → (∀ y : Sphere 2, (y, z) ∈ U) → ∀ p q : Sphere 2,
      riemannianEDistOf (g 0) (F (p, z)) (F (q, z)) ≤ ENNReal.ofReal D := by
  obtain ⟨D, hD, hshort⟩ := exists_uniform_transverse_shortcuts (M := M)
  refine ⟨D, hD, ?_⟩
  intro C h g F U times order eps z cmp hmetric heps heps1 hzero hsource hlevel p q
  obtain ⟨gamma, hstart, hend, hgamma, -, hlen⟩ :=
    hshort C h g F U times order eps z cmp hmetric heps heps1 hzero hsource hlevel p q
  have hdist := edistOf_le_metricPathELength (g 0) (by norm_num : (0 : ℝ) ≤ 1) hgamma
  rw [hstart, hend] at hdist
  exact hdist.trans hlen

end DifferentialGeometry.Geometry.Metric.Collar
