module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Faces

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

def rowIndexEquiv (Rw : Rows W E) :
    Fin (Rw.zero.count + (n + Rw.slim.count)) ≃ Rw.slim.RowIndex :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)

def vertexLayer (Rw : Rows W E) : VertexLayer W where
  vertexCount := Rw.zero.count + (n + Rw.slim.count)
  vertex k := Rw.rowVertex (rowIndexEquiv Rw k)

theorem vertexLayer_vertexCount (Rw : Rows W E) :
    (vertexLayer Rw).vertexCount = Rw.zero.count + (n + Rw.slim.count) :=
  rfl

def vertexModelLink (Rw : Rows W E) : VertexModelLink Rw (vertexLayer Rw) where
  index := rowIndexEquiv Rw
  vertex_eq _ := rfl

theorem vertexModelLink_index (Rw : Rows W E)
    (k : Fin (vertexLayer Rw).vertexCount) :
    (vertexModelLink Rw).index k = rowIndexEquiv Rw k :=
  rfl

theorem exists_vertexLayer (Rw : Rows W E) :
    ∃ V : VertexLayer W, Nonempty (VertexModelLink Rw V) :=
  ⟨vertexLayer Rw, ⟨vertexModelLink Rw⟩⟩

theorem VertexModelLink.vertexCount_eq {Rw : Rows W E} {V : VertexLayer W}
    (vlink : VertexModelLink Rw V) : V.vertexCount = Rw.zero.count + (n + Rw.slim.count) := by
  simpa using Fintype.card_congr vlink.index

theorem VertexModelLink.image_eq {Rw : Rows W E} {V : VertexLayer W}
    (vlink : VertexModelLink Rw V) (k : Fin V.vertexCount) :
    (V.vertex k).image = Rw.slim.rowSet (vlink.index k) := by
  rw [vlink.vertex_eq k, Rw.rowVertex_image]

def portLayer (Rw : Rows W E) (V : VertexLayer W) (vlink : VertexModelLink Rw V) :
    PortLayer W E V where
  external_exhausted := Rw.cusp.ports
  externalOwner i := vlink.index.symm (.inr (.inl i))
  external_owned i := by
    rw [vlink.image_eq, Equiv.apply_symm_apply]
    exact Rw.cusp.collar_owned i

theorem portLayer_externalOwner (Rw : Rows W E) (V : VertexLayer W)
    (vlink : VertexModelLink Rw V) (i : Fin n) :
    (portLayer Rw V vlink).externalOwner i = vlink.index.symm (.inr (.inl i)) :=
  rfl

theorem portModelLink (Rw : Rows W E) (V : VertexLayer W)
    (vlink : VertexModelLink Rw V) : PortModelLink Rw vlink (portLayer Rw V vlink) :=
  ⟨fun i => vlink.index.apply_symm_apply (.inr (.inl i))⟩

theorem exists_portLayer (Rw : Rows W E) (V : VertexLayer W)
    (vlink : VertexModelLink Rw V) :
    ∃ O : PortLayer W E V, PortModelLink Rw vlink O :=
  ⟨portLayer Rw V vlink, portModelLink Rw V vlink⟩

theorem PortModelLink.externalOwner_eq {Rw : Rows W E} {V : VertexLayer W}
    {vlink : VertexModelLink Rw V} {O : PortLayer W E V} (olink : PortModelLink Rw vlink O)
    (i : Fin n) : O.externalOwner i = vlink.index.symm (.inr (.inl i)) := by
  rw [← olink.owner_index i, Equiv.symm_apply_apply]

theorem PortModelLink.owner_vertex {Rw : Rows W E} {V : VertexLayer W}
    {vlink : VertexModelLink Rw V} {O : PortLayer W E V} (olink : PortModelLink Rw vlink O)
    (i : Fin n) :
    V.vertex (O.externalOwner i) = .cuspCore (Rw.cusp.piece i) (Rw.cusp.product i) := by
  rw [vlink.vertex_eq, olink.owner_index i]
  rfl

theorem exists_vertexLayer_portLayer (Rw : Rows W E) :
    ∃ V : VertexLayer W, ∃ vlink : VertexModelLink Rw V, ∃ O : PortLayer W E V,
      PortModelLink Rw vlink O := by
  obtain ⟨V, ⟨vlink⟩⟩ := exists_vertexLayer Rw
  obtain ⟨O, olink⟩ := exists_portLayer Rw V vlink
  exact ⟨V, vlink, O, olink⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
