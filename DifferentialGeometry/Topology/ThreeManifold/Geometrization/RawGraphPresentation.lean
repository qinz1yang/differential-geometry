module

public import Mathlib.Topology.Connected.Basic
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.GraphPresentation

@[expose] public section

open Set

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RawGraphPresentation

theorem connectedSpace_of_components_count_eq_one
    {K : CompactCarrier.{u}} (G : RawGraphPresentation K)
    (hc : G.components.count = 1) : ConnectedSpace K.Carrier := by
  let i : Fin G.components.count := ⟨0, by omega⟩
  let : ConnectedSpace (G.components.piece i) := G.components.connected i
  have hs : Function.Surjective
      (Subtype.val : G.components.piece i → G.cutCarrier.Carrier) := by
    intro x
    have hx : x ∈ ⋃ j, (G.components.piece j : Set G.cutCarrier.Carrier) := by
      rw [G.components.covers]
      trivial
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    have hji : j = i := Fin.ext (by have hjb := j.isLt; have hib := i.isLt; omega)
    exact ⟨⟨x, hji ▸ hj⟩, rfl⟩
  let : ConnectedSpace G.cutCarrier.Carrier := hs.connectedSpace continuous_subtype_val
  have hq : Function.Surjective (G.reconstruction ∘ G.pairing.quotientMap) :=
    G.reconstruction.surjective.comp Quotient.mk_surjective
  exact hq.connectedSpace (G.reconstruction.continuous.comp G.pairing.quotientMap.continuous)

theorem externalCount_eq_zero_of_boundary_eq_empty {W : CompactCarrier.{u}}
    (G : RawGraphPresentation W) (h : W.model.boundary W.Carrier = ∅) :
    G.externalCount = 0 := by
  by_contra hne
  have hx : G.external.torusMap ⟨0, Nat.pos_of_ne_zero hne⟩ 1 ∈ G.external.image :=
    mem_iUnion.mpr ⟨_, 1, rfl⟩
  rw [← G.external_exhausted, h] at hx
  exact hx

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.RawGraphPresentation
