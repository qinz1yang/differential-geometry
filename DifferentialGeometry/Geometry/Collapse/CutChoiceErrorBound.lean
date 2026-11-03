module

public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Cutoff.UniformAxisCutoff
public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Geometry.Collapse.ClosedStaticRegisterConstruction
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeBaseAdaptedChart
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
public import DifferentialGeometry.Topology.UniformSpace.Periodic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric Bundle Manifold Filter
open scoped ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.MetricGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Analysis
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

namespace DifferentialGeometry.Geometry.Collapse

universe u

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem ClosedStaticChoices.qe_le_half {D : ClosedEarlyData} {T : ClosedStaticThresholds D}
    {st : ClosedStage D} (la : ClosedStaticChoices D T st) : la.err.co.qe ≤ 1 / 2 := by
  have h1 : la.err.co.qe < la.circle.θe ^ 2 / 10 ^ 8 :=
    la.qe_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h2 := la.θe_lt_hundredth
  have h3 := la.θe_pos
  have h4 : la.circle.θe ^ 2 / 10 ^ 8 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith only [h2, h3]
  linarith only [h1, h4]

end DifferentialGeometry.Geometry.Collapse
