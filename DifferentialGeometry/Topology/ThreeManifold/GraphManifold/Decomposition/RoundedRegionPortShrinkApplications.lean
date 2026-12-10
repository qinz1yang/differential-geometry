module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RoundedRegionPortShrink

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n}

theorem exists_shrinkPorts_protectedNhds (D : DecompositionCertificate W E) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (V : Set W.Carrier), IsOpen V ∧
      (D.shrinkPorts hδ hδ1).circ.roundedLevel ⊆ V ∧
      (∀ i, Disjoint V ((E.shrink hδ hδ1).collar i).target) ∧
      (E.shrink hδ hδ1).image = E.image := by
  obtain ⟨δ, hδ, hδ1, hbuf⟩ := D.exists_shrinkPorts_buffer
  refine ⟨δ, hδ, hδ1, (⋃ i, closure ((E.shrink hδ hδ1).collar i).target)ᶜ,
    (isClosed_iUnion_of_finite fun i => isClosed_closure).isOpen_compl, ?_, ?_,
    Geometrization.GraphPresentation.BoundaryTori.shrink_image E hδ hδ1⟩
  · intro x hx hxU
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxU
    exact (hbuf i).le_bot ⟨hi, hx⟩
  · intro i
    rw [Set.disjoint_left]
    intro x hxV hxT
    exact hxV (mem_iUnion.mpr ⟨i, subset_closure hxT⟩)

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
