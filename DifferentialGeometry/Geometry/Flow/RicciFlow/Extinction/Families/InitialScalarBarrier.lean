module

public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
public import DifferentialGeometry.Topology.Manifold.Background

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Curvature

def InitialScalarBarrier {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M] (g : SmoothRiemannianMetric ThreeModel M) (c : ℝ) : Prop :=
  ∀ x : M, -3 / (2 * c) ≤ metricScalarAt g x

theorem initialScalarBarrier_of_nonnegScalarAt {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    {g : SmoothRiemannianMetric ThreeModel M} {c : ℝ} (hc : 0 < c)
    (h : ∀ x : M, 0 ≤ metricScalarAt g x) : InitialScalarBarrier g c :=
  fun x =>
    (div_neg_of_neg_of_pos (by norm_num) (by positivity : (0 : ℝ) < 2 * c)).le.trans (h x)

theorem roundThreeSphereShrinkerMetric_initialScalarBarrier {c : ℝ} (hc : 0 < c) :
    InitialScalarBarrier DifferentialGeometry.Geometry.roundThreeSphereShrinkerMetric c := by
  intro x
  rw [DifferentialGeometry.Geometry.roundThreeSphereShrinkerMetric_scalarCurvature x]
  exact (div_neg_of_neg_of_pos (by norm_num) (by positivity : (0 : ℝ) < 2 * c)).le.trans
    (by norm_num)

end DifferentialGeometry.RicciFlow.Surgery.Topology
