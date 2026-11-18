module

public import DifferentialGeometry.Geometry.Neck.CylinderReference

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem frontier_image_univ_prod_Icc {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] {a b : ℝ} (hab : a ≤ b)
    (Φ : PartialDiffeomorph CylinderModel Topology.Manifold.ThreeSpaceModel Cylinder M ∞)
    (hsub : Set.univ ×ˢ Set.Icc a b ⊆ Φ.source)
    (hci : IsClosed (Φ '' (Set.univ ×ˢ Set.Icc a b))) :
    frontier (Φ '' (Set.univ ×ˢ Set.Icc a b)) = Φ '' (Set.univ ×ˢ ({a, b} : Set ℝ)) := by
  have h := Φ.toOpenPartialHomeomorph.image_frontier_of_subset_source hsub
    (isClosed_univ.prod isClosed_Icc) hci
  simpa only [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, frontier_univ_prod_eq,
    frontier_Icc hab] using h.symm

end DifferentialGeometry.Geometry.Neck
