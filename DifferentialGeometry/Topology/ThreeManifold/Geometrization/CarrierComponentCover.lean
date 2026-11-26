module

public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Carrier

@[expose] public section

noncomputable section

open Set Function
open DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold.CompactCarrier

universe u

theorem Components.exists_mem_piece_of_surjective_of_count_eq_two {K W : CompactCarrier.{u}}
    (D : K.Components) (hD : D.count = 2) (fold : K.Carrier → W.Carrier)
    (hsurj : Surjective fold) (y : W.Carrier) :
    (∃ x : D.piece (Fin.cast hD.symm (0 : Fin 2)), fold x = y) ∨
      ∃ x : D.piece (Fin.cast hD.symm (1 : Fin 2)), fold x = y := by
  obtain ⟨x, hx⟩ := hsurj y
  have hm : x ∈ ⋃ i, (D.piece i : Set K.Carrier) := D.covers.symm ▸ mem_univ x
  obtain ⟨i, hi⟩ := mem_iUnion.mp hm
  have hi2 : i.val = 0 ∨ i.val = 1 := by
    have hlt : i.val < 2 := hD ▸ i.isLt
    omega
  rcases hi2 with h0 | h1
  · left
    have hcast : Fin.cast hD.symm (0 : Fin 2) = i := by
      apply Fin.ext
      have hval : (Fin.cast hD.symm (0 : Fin 2)).val = 0 := by
        simp
      omega
    exact ⟨⟨x, hcast ▸ hi⟩, hx⟩
  · right
    have hcast : Fin.cast hD.symm (1 : Fin 2) = i := by
      apply Fin.ext
      have hval : (Fin.cast hD.symm (1 : Fin 2)).val = 1 := by
        simp [Fin.cast]
      omega
    exact ⟨⟨x, hcast ▸ hi⟩, hx⟩

end DifferentialGeometry.Topology.ThreeManifold.CompactCarrier
