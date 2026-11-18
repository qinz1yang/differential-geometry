module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceConstants

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false
noncomputable section

open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery
universe u

structure ClosedBirthConstants where
  (epsilon C1 C2 C1s C2s Cs tauMin Cbirth : ℝ)
  (Ctime Cgrad : ℝ≥0)
  epsilon_pos : 0 < epsilon
  epsilon_small : epsilon < 1 / 100
  C1_ge_one : 1 ≤ C1
  C2_ge_one : 1 ≤ C2
  C1spatial_ge_one : 1 ≤ C1s
  C2spatial_ge_one : 1 ≤ C2s
  Cs_ge_one : 1 ≤ Cs
  tauMin_pos : 0 < tauMin
  Cbirth_ge_one : 1 ≤ Cbirth
  epsilon_cone : epsilon ≤ coneAccuracy

end DifferentialGeometry.RicciFlow.Surgery
