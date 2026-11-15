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
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

noncomputable def _root_.DifferentialGeometry.Geometry.Neck.positiveComponentOfDiffeomorphSphereThree
    (e : Diffeomorph (𝓡 3) ThreeSpaceModel (Sphere 3) M ∞) :
    PositiveComponent (M := M) Set.univ :=
  PositiveComponent.sphere e.toPartialDiffeomorph
    (by simp [Diffeomorph.toPartialDiffeomorph]) (by simp [Diffeomorph.toPartialDiffeomorph])

noncomputable def _root_.DifferentialGeometry.Geometry.Neck.positiveComponentOfDiffeomorphProjective
    (Z : Type u) [TopologicalSpace Z] [ChartedSpace ThreeSpace Z] [IsManifold ThreeSpaceModel ∞ Z]
    [T2Space Z] [CompactSpace Z] (P : ProjectivePresentation Z)
    (e : Diffeomorph ThreeSpaceModel ThreeSpaceModel Z M ∞) :
    PositiveComponent (M := M) Set.univ :=
  PositiveComponent.projective Z P e.toPartialDiffeomorph
    (by simp [Diffeomorph.toPartialDiffeomorph]) (by simp [Diffeomorph.toPartialDiffeomorph])

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
