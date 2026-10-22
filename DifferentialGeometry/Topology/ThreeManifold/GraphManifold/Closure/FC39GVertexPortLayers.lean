import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.FC39P0Faces

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

def rowIndexEquiv_G1 (Rw : FC39RowsV2 W E) :
    Fin (Rw.zero.count + (n + Rw.slim.count)) ≃ Rw.slim.RowIndex :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)

def vertexLayer_G1 (Rw : FC39RowsV2 W E) : VertexLayer W where
  vertexCount := Rw.zero.count + (n + Rw.slim.count)
  vertex k := Rw.rowVertex (rowIndexEquiv_G1 Rw k)

theorem vertexLayer_G1_vertexCount (Rw : FC39RowsV2 W E) :
    (vertexLayer_G1 Rw).vertexCount = Rw.zero.count + (n + Rw.slim.count) :=
  rfl

def vertexModelLink_G1 (Rw : FC39RowsV2 W E) : VertexModelLink Rw (vertexLayer_G1 Rw) where
  index := rowIndexEquiv_G1 Rw
  vertex_eq _ := rfl

theorem vertexModelLink_G1_index (Rw : FC39RowsV2 W E)
    (k : Fin (vertexLayer_G1 Rw).vertexCount) :
    (vertexModelLink_G1 Rw).index k = rowIndexEquiv_G1 Rw k :=
  rfl

theorem exists_vertexLayer_G1 (Rw : FC39RowsV2 W E) :
    ∃ V : VertexLayer W, Nonempty (VertexModelLink Rw V) :=
  ⟨vertexLayer_G1 Rw, ⟨vertexModelLink_G1 Rw⟩⟩

theorem VertexModelLink.vertexCount_eq_G1 {Rw : FC39RowsV2 W E} {V : VertexLayer W}
    (vlink : VertexModelLink Rw V) : V.vertexCount = Rw.zero.count + (n + Rw.slim.count) := by
  simpa using Fintype.card_congr vlink.index

theorem VertexModelLink.image_eq_G1 {Rw : FC39RowsV2 W E} {V : VertexLayer W}
    (vlink : VertexModelLink Rw V) (k : Fin V.vertexCount) :
    (V.vertex k).image = Rw.slim.rowSet (vlink.index k) := by
  rw [vlink.vertex_eq k, Rw.rowVertex_image]

def portLayer_G1 (Rw : FC39RowsV2 W E) (V : VertexLayer W) (vlink : VertexModelLink Rw V) :
    PortLayer W E V where
  external_exhausted := Rw.cusp.ports
  externalOwner i := vlink.index.symm (.inr (.inl i))
  external_owned i := by
    rw [vlink.image_eq_G1, Equiv.apply_symm_apply]
    exact Rw.cusp.collar_owned i

theorem portLayer_G1_externalOwner (Rw : FC39RowsV2 W E) (V : VertexLayer W)
    (vlink : VertexModelLink Rw V) (i : Fin n) :
    (portLayer_G1 Rw V vlink).externalOwner i = vlink.index.symm (.inr (.inl i)) :=
  rfl

theorem portModelLink_G1 (Rw : FC39RowsV2 W E) (V : VertexLayer W)
    (vlink : VertexModelLink Rw V) : PortModelLink Rw vlink (portLayer_G1 Rw V vlink) :=
  ⟨fun i => vlink.index.apply_symm_apply (.inr (.inl i))⟩

theorem exists_portLayer_G1 (Rw : FC39RowsV2 W E) (V : VertexLayer W)
    (vlink : VertexModelLink Rw V) :
    ∃ O : PortLayer W E V, PortModelLink Rw vlink O :=
  ⟨portLayer_G1 Rw V vlink, portModelLink_G1 Rw V vlink⟩

theorem PortModelLink.externalOwner_eq_G1 {Rw : FC39RowsV2 W E} {V : VertexLayer W}
    {vlink : VertexModelLink Rw V} {O : PortLayer W E V} (olink : PortModelLink Rw vlink O)
    (i : Fin n) : O.externalOwner i = vlink.index.symm (.inr (.inl i)) := by
  rw [← olink.owner_index i, Equiv.symm_apply_apply]

theorem PortModelLink.owner_vertex_G1 {Rw : FC39RowsV2 W E} {V : VertexLayer W}
    {vlink : VertexModelLink Rw V} {O : PortLayer W E V} (olink : PortModelLink Rw vlink O)
    (i : Fin n) :
    V.vertex (O.externalOwner i) = .cuspCore (Rw.cusp.piece i) (Rw.cusp.product i) := by
  rw [vlink.vertex_eq, olink.owner_index i]
  rfl

theorem exists_vertexLayer_portLayer_G1 (Rw : FC39RowsV2 W E) :
    ∃ V : VertexLayer W, ∃ vlink : VertexModelLink Rw V, ∃ O : PortLayer W E V,
      PortModelLink Rw vlink O := by
  obtain ⟨V, ⟨vlink⟩⟩ := exists_vertexLayer_G1 Rw
  obtain ⟨O, olink⟩ := exists_portLayer_G1 Rw V vlink
  exact ⟨V, vlink, O, olink⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
