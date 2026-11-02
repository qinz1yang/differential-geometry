import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ControlledExtinctionFromObservedHistory
import DifferentialGeometry.Topology.ThreeManifold.LocalClassRealizationTransport
import DifferentialGeometry.Topology.Manifold.IsotopyOrientation
import DifferentialGeometry.Topology.Manifold.Orientation.LocalClassTransport

noncomputable section

open Bundle Function Manifold Metric Set
open scoped ContDiff Manifold Topology

open private preservesTangentOrientation_of_preservesManifoldOrientation from
  DifferentialGeometry.Topology.Manifold.Orientation.LocalClassTransport

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]

nonrec
theorem preservesTangentOrientation_of_preservesManifoldOrientation
    {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [IsManifold ThreeModel ∞ N]
    (oM : TangentOrientationSection M) (oN : TangentOrientationSection N)
    (f : M ≃ₘ⟮ThreeModel, ThreeModel⟯ N)
    (h : f.preservesOrientation oM.toManifoldOrientation oN.toManifoldOrientation) :
    PreservesTangentOrientation oM oN f := by
  exact preservesTangentOrientation_of_preservesManifoldOrientation oM oN f h

end DifferentialGeometry.RicciFlow.Surgery.Topology
