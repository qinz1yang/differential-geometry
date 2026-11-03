module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Junctions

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

namespace Rows

variable (Rw : Rows W E)

def rowVertex : Rw.slim.RowIndex → Vertex W
  | .inl i =>
    match Rw.zero.model i with
    | .inl m => .zero (Rw.zero.piece i) m
    | .inr Cz => .closedZero Cz.1
  | .inr (.inl b) => .cuspCore (Rw.cusp.piece b) (Rw.cusp.product b)
  | .inr (.inr j) => .slim (Rw.slim.piece j) (Rw.slim.model j)

def rowPiece : Rw.slim.RowIndex → PieceEmbedding W
  | .inl i => Rw.zero.piece i
  | .inr (.inl b) => Rw.cusp.piece b
  | .inr (.inr j) => Rw.slim.piece j

theorem rowVertex_piece (a : Rw.slim.RowIndex) : (Rw.rowVertex a).piece = Rw.rowPiece a := by
  rcases a with i | b | j
  · simp only [rowVertex, rowPiece]
    rcases Rw.zero.model i with m | Cz
    · rfl
    · exact Cz.2
  · rfl
  · rfl

theorem rowVertex_image (a : Rw.slim.RowIndex) : (Rw.rowVertex a).image = Rw.slim.rowSet a := by
  rcases a with i | b | j
  · simp only [rowVertex, SlimPieces.rowSet]
    rcases Rw.zero.model i with m | Cz
    · rfl
    · change range Cz.1.piece.map = _
      rw [Cz.2]
  · rfl
  · rfl

abbrev SharedFace : Type :=
  Decomposition.SharedFace Rw.slim

def sharedSet (σ : Rw.SharedFace) : Set W.Carrier :=
  Rw.slim.endSet σ.1

def sharedShape (σ : Rw.SharedFace) : FaceShape :=
  Rw.slim.endShape σ.1

def sharedNeighbour (σ : Rw.SharedFace) : NeighbourFace Rw.zero Rw.cusp :=
  (Rw.slim.endKind σ.1).get σ.2

def neighbourIndex : NeighbourFace Rw.zero Rw.cusp → Rw.slim.RowIndex
  | .inl F => .inl F.1
  | .inr F => .inr (.inl F.1)

def slimIndex (σ : Rw.SharedFace) : Rw.slim.RowIndex :=
  .inr (.inr σ.1.1.1)

end Rows

structure VertexModelLink (Rw : Rows W E) (V : VertexLayer W) where
  index : Fin V.vertexCount ≃ Rw.slim.RowIndex
  vertex_eq : ∀ k, V.vertex k = Rw.rowVertex (index k)

theorem VertexModelLink.vertex_piece {Rw : Rows W E} {V : VertexLayer W}
    (VL : VertexModelLink Rw V) (k : Fin V.vertexCount) :
    (V.vertex k).piece = Rw.rowPiece (VL.index k) := by
  rw [VL.vertex_eq k, Rw.rowVertex_piece]

structure PortModelLink (Rw : Rows W E) {V : VertexLayer W} (VL : VertexModelLink Rw V)
    (O : PortLayer W E V) : Prop where
  owner_index : ∀ i, VL.index (O.externalOwner i) = .inr (.inl i)

structure SharedSafe (Rw : Rows W E) (N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier) :
    Prop where
  face_subset : ∀ σ, Rw.sharedSet σ ⊆ N σ
  closure_disjoint : Pairwise fun σ τ =>
    Disjoint (closure (N σ : Set W.Carrier)) (closure (N τ : Set W.Carrier))
  off_edge : ∀ σ, Disjoint (closure (N σ : Set W.Carrier)) Rw.edge.edgePiece
  off_region : ∀ σ, Disjoint (closure (N σ : Set W.Carrier)) Rw.circle.region
  off_external : ∀ σ i, Disjoint (closure (N σ : Set W.Carrier)) (E.collar i).target

structure SeamFacesLink (Rw : Rows W E) (V : VertexLayer W) (VL : VertexModelLink Rw V)
    (O : PortLayer W E V) {circ : CircleRegion W} (S : SeamLayer W V circ)
    (F : FaceLayer W E V S O) (N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier) where
  sphereEquiv : Fin S.sphereSeamCount ≃ {σ : Rw.SharedFace // Rw.sharedShape σ = .sphere}
  torusEquiv : Fin S.torusSeamCount ≃ {σ : Rw.SharedFace // Rw.sharedShape σ = .torus}
  sphere_slim : ∀ c,
    range (fun z => (S.sphereSeam c).collar (z, 0)) = Rw.sharedSet (sphereEquiv c).1
  sphere_neighbour : ∀ c, range (fun z => (S.sphereSeam c).collar (z, 0)) =
    neighbourSet (Rw.sharedNeighbour (sphereEquiv c).1)
  sphere_owner : ∀ c, ∃ b, VL.index (S.sphereSide c b) = Rw.slimIndex (sphereEquiv c).1 ∧
    VL.index (S.sphereSide c (!b)) = Rw.neighbourIndex (Rw.sharedNeighbour (sphereEquiv c).1)
  sphereSideFace : ∀ c b, ModelBoundaryFace (V.vertex (S.sphereSide c b)).piece
  sphereSideParam : ∀ c b, ClosureSphere.{u} → (V.vertex (S.sphereSide c b)).piece.Piece
  sphereSideParam_embedding : ∀ c b, IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ (sphereSideParam c b)
  sphereSideParam_range : ∀ c b, range (sphereSideParam c b) = (sphereSideFace c b).1
  sphereSide_map : ∀ c b z,
    (V.vertex (S.sphereSide c b)).piece.map (sphereSideParam c b z) =
      (S.sphereSeam c).collar (z, 0)
  sphere_closure : ∀ c,
    closure (S.sphereSeam c).collar.target ⊆ (N (sphereEquiv c).1 : Set W.Carrier)
  torusOwner : Fin S.torusSeamCount → Bool → Fin V.vertexCount
  torusSide_eq : ∀ c b, S.torusSide c b = some (torusOwner c b)
  torus_slim : ∀ c,
    range (fun t => (S.torusSeam c).collar (t, 0)) = Rw.sharedSet (torusEquiv c).1
  torus_neighbour : ∀ c, range (fun t => (S.torusSeam c).collar (t, 0)) =
    neighbourSet (Rw.sharedNeighbour (torusEquiv c).1)
  torus_owner : ∀ c, ∃ b, VL.index (torusOwner c b) = Rw.slimIndex (torusEquiv c).1 ∧
    VL.index (torusOwner c (!b)) = Rw.neighbourIndex (Rw.sharedNeighbour (torusEquiv c).1)
  torusSideFace : ∀ c b, ModelBoundaryFace (V.vertex (torusOwner c b)).piece
  torusSideParam : ∀ c b, Torus → (V.vertex (torusOwner c b)).piece.Piece
  torusSideParam_embedding : ∀ c b, IsSmoothEmbedding torusModel (𝓡∂ 3) ∞ (torusSideParam c b)
  torusSideParam_range : ∀ c b, range (torusSideParam c b) = (torusSideFace c b).1
  torusSide_map : ∀ c b t,
    (V.vertex (torusOwner c b)).piece.map (torusSideParam c b t) = (S.torusSeam c).collar (t, 0)
  torus_closure : ∀ c,
    closure (S.torusSeam c).collar.target ⊆ (N (torusEquiv c).1 : Set W.Carrier)
  externalSideFace : ∀ i, ModelBoundaryFace (V.vertex (O.externalOwner i)).piece
  externalSideFace_image : ∀ i,
    (V.vertex (O.externalOwner i)).piece.map '' (externalSideFace i).1 = range (E.torusMap i)
  faceEquiv : Fin F.faceCount ≃ Σ v : Fin V.vertexCount, ModelBoundaryFace (V.vertex v).piece
  faceEquiv_owner : ∀ f, (faceEquiv f).1 = F.faceOwner f
  face_image : ∀ f, F.face f = (V.vertex (faceEquiv f).1).piece.map '' (faceEquiv f).2.1
  kind_sphere : ∀ {f c b},
    F.faceKind f = .sphereSeam c b ↔ faceEquiv f = ⟨S.sphereSide c b, sphereSideFace c b⟩
  kind_torus : ∀ {f c b},
    F.faceKind f = .torusSeam c b ↔ faceEquiv f = ⟨torusOwner c b, torusSideFace c b⟩
  kind_external : ∀ {f i},
    F.faceKind f = .external i ↔ faceEquiv f = ⟨O.externalOwner i, externalSideFace i⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
