module

public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import DifferentialGeometry.Topology.Manifold.Background
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Geometry.Metric.Distance.Ball
public import DifferentialGeometry.Geometry.Metric.ThresholdLocalization

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Topology.Manifold.Background
open Set
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

theorem scalar_le_of_threshold_points {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric ThreeModel M) (p : M) {ρ q K : ℝ} (hρ : 0 < ρ)
    (hp : metricScalarAt g p ≤ q)
    (hE : ∀ y ∈ riemannianBallOf g p ρ, metricScalarAt g y = q →
      ∀ z ∈ riemannianBallOf g y (2 * ρ), metricScalarAt g z ≤ K * q) :
    ∀ z ∈ riemannianBallOf g p ρ, metricScalarAt g z ≤ max q (K * q) := by
  have hmain : ∀ z : M, riemannianEDistOf g p z < ENNReal.ofReal ρ →
      metricScalarAt g z ≤ max q (K * q) := by
    refine DifferentialGeometry.Geometry.Metric.le_max_of_level_set_local_bound
      (X := M) (d := fun x y => riemannianEDistOf g x y)
      (fun x => riemannianEDistOf_self g x)
      (fun x y => riemannianEDistOf_comm g x y)
      (fun x y z => riemannianEDistOf_triangle g x y z)
      (p := p) (ρ := ρ) (q := q) (K := K) hρ ?_ ?_ hp ?_
    · exact isPathConnected_riemannianBallOf g p hρ
    · exact (metricScalar_smooth g).continuous.continuousOn
    · intro y hy hyq z hz
      exact hE y hy hyq z hz
  intro z hz
  exact hmain z hz

end DifferentialGeometry.Geometry.Curvature.DimensionThree
