module

public import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Decomposition

public section

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.TorusDecomposition

universe u

variable {M : ConnectedClosedOrientedManifold.{u} 3} (D : TorusDecomposition M)

theorem boundary_eq_empty_of_count_eq_zero (h : D.boundary.count = 0) :
    D.carrier.model.boundary D.carrier.Carrier = ∅ := by
  rw [D.boundary.boundary_exhausted]
  exact Set.iUnion_eq_empty.mpr fun i => (Fin.cast h i).elim0

theorem isInteriorPoint_of_count_eq_zero (h : D.boundary.count = 0) (x : D.carrier.Carrier) :
    D.carrier.model.IsInteriorPoint x := by
  rcases D.carrier.model.isInteriorPoint_or_isBoundaryPoint x with hx | hx
  · exact hx
  · have hb : x ∈ D.carrier.model.boundary D.carrier.Carrier := hx
    rw [D.boundary_eq_empty_of_count_eq_zero h] at hb
    exact hb.elim

theorem mem_interior_of_count_eq_zero (h : D.boundary.count = 0) (x : D.carrier.Carrier) :
    x ∈ D.carrier.interior :=
  D.isInteriorPoint_of_count_eq_zero h x

theorem mem_interiorImage_of_count_eq_zero (h : D.boundary.count = 0)
    (q : D.boundary.Assembled) : q ∈ D.reconstructionAtlas.interiorImage := by
  induction q using Quotient.inductionOn with
  | h x =>
    have hx := D.reconstructionAtlas.interior_map ⟨x, D.mem_interior_of_count_eq_zero h x⟩
    change D.boundary.quotientMap x ∈ D.reconstructionAtlas.interiorImage
    rw [← hx]
    exact (D.reconstructionAtlas.interiorDiffeomorph _).property

@[expose] def interiorDiffeomorphOfCountEqZero (h : D.boundary.count = 0) :
    D.carrier.interior ≃ₘ⟮D.carrier.model, 𝓡 3⟯ M.Carrier := by
  letI := D.reconstructionAtlas.charts
  letI := D.reconstructionAtlas.smooth
  exact (D.reconstructionAtlas.interiorDiffeomorph.trans
    (Diffeomorph.opensOfForallMem D.reconstructionAtlas.interiorImage
      (D.mem_interiorImage_of_count_eq_zero h))).trans D.reconstruction.val

@[expose] def carrierDiffeomorphOfCountEqZero (h : D.boundary.count = 0) :
    D.carrier.Carrier ≃ₘ⟮D.carrier.model, 𝓡 3⟯ M.Carrier :=
  (Diffeomorph.opensOfForallMem D.carrier.interior (D.mem_interior_of_count_eq_zero h)).symm.trans
    (D.interiorDiffeomorphOfCountEqZero h)

theorem connectedSpace_carrier_of_count_eq_zero (h : D.boundary.count = 0) :
    ConnectedSpace D.carrier.Carrier :=
  (D.carrierDiffeomorphOfCountEqZero h).toHomeomorph.connectedSpace_iff.mpr inferInstance

theorem piece_eq_top_of_count_eq_zero (h : D.boundary.count = 0)
    (i : Fin D.components.count) : D.components.piece i = ⊤ := by
  have := D.connectedSpace_carrier_of_count_eq_zero h
  have := D.components.connected i
  have hc : IsClopen (D.components.piece i : Set D.carrier.Carrier) :=
    ⟨D.components.closed i, (D.components.piece i).isOpen⟩
  rcases isClopen_iff.mp hc with he | hu
  · obtain ⟨x⟩ := (inferInstance : Nonempty (D.components.piece i))
    have hx : x.val ∈ (D.components.piece i : Set D.carrier.Carrier) := x.property
    rw [he] at hx
    exact hx.elim
  · exact TopologicalSpace.Opens.coe_eq_univ.mp hu

theorem components_count_eq_one_of_count_eq_zero (h : D.boundary.count = 0) :
    D.components.count = 1 := by
  by_contra hne
  have h2 : 1 < D.components.count := by
    have := D.components.count_pos
    omega
  let i : Fin D.components.count := ⟨0, D.components.count_pos⟩
  let j : Fin D.components.count := ⟨1, h2⟩
  have hij : i ≠ j := fun hij => absurd (congrArg Fin.val hij) (by simp [i, j])
  have := D.components.connected i
  obtain ⟨x⟩ := (inferInstance : Nonempty (D.components.piece i))
  have hd : Disjoint (D.components.piece i : Set D.carrier.Carrier) (D.components.piece j) :=
    D.components.disjoint hij
  rw [D.piece_eq_top_of_count_eq_zero h i, D.piece_eq_top_of_count_eq_zero h j] at hd
  have hx : x.val ∈ ((⊤ : TopologicalSpace.Opens D.carrier.Carrier) : Set D.carrier.Carrier) :=
    trivial
  exact Set.disjoint_left.mp hd hx hx

theorem mem_pieceInterior_of_count_eq_zero (h : D.boundary.count = 0)
    (i : Fin D.components.count) (x : D.carrier.Carrier) :
    x ∈ D.carrier.pieceInterior (D.components.piece i) := by
  refine ⟨?_, D.mem_interior_of_count_eq_zero h x⟩
  rw [D.piece_eq_top_of_count_eq_zero h i]
  trivial

theorem incompressible_of_count_eq_zero (h : D.boundary.count = 0) :
    D.reconstructionAtlas.Incompressible D.reconstruction :=
  fun i => (Fin.cast h i).elim0

end DifferentialGeometry.Topology.TorusDecomposition
