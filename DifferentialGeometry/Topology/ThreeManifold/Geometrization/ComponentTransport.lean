module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.OrientedReconstruction
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.OrientationTransport
public import DifferentialGeometry.Topology.Manifold.ComponentDiffeomorph
public import DifferentialGeometry.Topology.Manifold.DisjointUnion
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardComponentwise
public import DifferentialGeometry.Topology.ThreeManifold.CutCapUncutComponentRealization
public import DifferentialGeometry.Topology.Manifold.DisjointUnionComponent

@[expose] public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold
universe u

theorem componentsGeometrize_of_orientedDiffeomorph
    {M N : ClosedOrientedManifold.{u} 3}
    (f : ClosedOrientedManifold.OrientedDiffeomorph M N)
    (h : ComponentsGeometrize N) : ComponentsGeometrize M := by
  intro C
  exact geometrizes_of_orientedDiffeomorph (f.component C).symm (h _)

theorem componentsGeometrize_iff (M : ConnectedClosedOrientedManifold.{u} 3) :
    ComponentsGeometrize M.toClosedOrientedManifold ↔ Geometrizes M := by
  constructor
  · intro h
    let C := ConnectedComponents.mk (Classical.choice (inferInstance : Nonempty M.Carrier))
    exact geometrizes_of_orientedDiffeomorph
      (M.toClosedOrientedManifold.componentOrientedDiffeomorph C) (h C)
  · intro h C
    exact geometrizes_of_orientedDiffeomorph
      (M.toClosedOrientedManifold.componentOrientedDiffeomorph C).symm h

theorem componentsGeometrize_of_isEmpty (M : ClosedOrientedManifold.{u} 3)
    [IsEmpty M.Carrier] : ComponentsGeometrize M := by
  intro C
  obtain ⟨x, _⟩ := ConnectedComponents.surjective_coe C
  exact isEmptyElim x

theorem componentsGeometrize_of_diffeomorph
    {M N : ClosedOrientedManifold.{u} 3}
    (f : M.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Carrier)
    (h : ComponentsGeometrize N) : ComponentsGeometrize M := by
  intro C
  exact geometrizes_of_diffeomorph
    (M := N.component (f.continuous.connectedComponentsMap C)) (N := M.component C)
    (ClosedOrientedManifold.diffeomorphComponent f C).symm (h _)

theorem componentsGeometrize_union {ι : Type u} [Fintype ι]
    (M : ι → ClosedOrientedManifold.{u} 3)
    (h : ∀ i, ComponentsGeometrize (M i)) : ComponentsGeometrize (closedOrientedUnion M) := by
  intro C
  obtain ⟨⟨i, x⟩, rfl⟩ := ConnectedComponents.surjective_coe C
  exact geometrizes_of_orientedDiffeomorph (closedOrientedUnionComponent M i x)
    (h i (ConnectedComponents.mk x))

end DifferentialGeometry.Topology.ThreeManifold
