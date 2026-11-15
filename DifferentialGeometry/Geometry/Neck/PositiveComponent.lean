module

public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

noncomputable def _root_.DifferentialGeometry.Geometry.Neck.positiveComponentOfDiffeomorphSphereThree
    (e : Diffeomorph (𝓡 3) Topology.Manifold.ThreeSpaceModel (Sphere 3) M ∞) :
    Geometry.Neck.PositiveComponent (M := M) Set.univ :=
  Geometry.Neck.PositiveComponent.sphere e.toPartialDiffeomorph
    (by simp [Diffeomorph.toPartialDiffeomorph]) (by simp [Diffeomorph.toPartialDiffeomorph])

noncomputable def _root_.DifferentialGeometry.Geometry.Neck.positiveComponentOfDiffeomorphProjective
    (Z : Type u) [TopologicalSpace Z] [ChartedSpace ThreeSpace Z] [IsManifold Topology.Manifold.ThreeSpaceModel ∞ Z]
    [T2Space Z] [CompactSpace Z] (P : Geometry.Neck.ProjectivePresentation Z)
    (e : Diffeomorph Topology.Manifold.ThreeSpaceModel Topology.Manifold.ThreeSpaceModel Z M ∞) :
    Geometry.Neck.PositiveComponent (M := M) Set.univ :=
  Geometry.Neck.PositiveComponent.projective Z P e.toPartialDiffeomorph
    (by simp [Diffeomorph.toPartialDiffeomorph]) (by simp [Diffeomorph.toPartialDiffeomorph])

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
