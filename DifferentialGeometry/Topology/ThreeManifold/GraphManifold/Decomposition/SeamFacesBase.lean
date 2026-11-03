module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SafeRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.VertexPortLayers
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HandleFaceResidual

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

theorem slimModelEnd_nonempty {P : PieceEmbedding W} (m : SlimModel P)
    (hm : slimModelIsInterval m) (b : Bool) : (slimModelEnd m b).Nonempty := by
  cases m with
  | sphereInterval e => exact ⟨_, ⟨ULift.up ⟨EuclideanSpace.single 0 1, by simp⟩, rfl⟩⟩
  | torusInterval e => exact ⟨_, ⟨1, rfl⟩⟩
  | overCircle p hp hsub fib hcl => exact hm.elim

theorem sharedSet_nonempty (σ : Rw.SharedFace) : (Rw.sharedSet σ).Nonempty :=
  (slimModelEnd_nonempty (Rw.slim.model σ.1.1.1) σ.1.2 σ.1.1.2).image _

theorem neighbourSet_subset_interior :
    ∀ F : NeighbourFace Rw.zero Rw.cusp, neighbourSet F ⊆ W.interior
  | .inl ⟨i, A⟩ => by
    intro x hx
    have hb : x ∈ pieceBoundary (Rw.zero.piece i) := image_mono A.subset hx
    rw [Rw.zero.boundary_eq i] at hb
    exact Rw.zero.near_interior i (Rw.zero.zero_subset_near i hb)
  | .inr ⟨b, A, hA⟩ => by
    intro x hx
    change x ∈ (Rw.cusp.piece b).map '' A.1 at hx
    rw [hA, Rw.cusp.internalModelFace_eq b] at hx
    obtain ⟨_, ⟨t, rfl⟩, rfl⟩ := hx
    have hx' : (Rw.cusp.piece b).map (Rw.cusp.product b (t, iccEnd true)) ∈
        {x | x ∈ Rw.cusp.near b ∧ Rw.cusp.cuspFn b x = 0} := by
      rw [← Rw.cusp.internal_eq b]
      exact ⟨t, rfl⟩
    exact Rw.cusp.near_interior b hx'.1

theorem sharedSet_subset_interior (σ : Rw.SharedFace) : Rw.sharedSet σ ⊆ W.interior := by
  rw [Rw.sharedSet_eq_neighbourSet σ]
  exact Rw.neighbourSet_subset_interior _

theorem sharedSet_injective {σ τ : Rw.SharedFace} (h : Rw.sharedSet σ = Rw.sharedSet τ) :
    σ = τ := by
  by_contra hne
  obtain ⟨x, hx⟩ := Rw.sharedSet_nonempty σ
  exact Set.disjoint_left.1 (Rw.sharedSet_pairwise_disjoint hne) hx (h ▸ hx)

include Rw in
theorem range_torusMap_subset_boundary (i : Fin n) :
    range (E.torusMap i) ⊆ W.model.boundary W.Carrier := by
  rw [Rw.cusp.ports]
  exact subset_iUnion (fun j => range (E.torusMap j)) i

theorem sharedSet_disjoint_torusMap (σ : Rw.SharedFace) (i : Fin n) :
    Disjoint (Rw.sharedSet σ) (range (E.torusMap i)) :=
  (W.model.disjoint_interior_boundary (M := W.Carrier)).mono
    (Rw.sharedSet_subset_interior σ) (Rw.range_torusMap_subset_boundary i)

def sideIndex (σ : Rw.SharedFace) (b : Bool) : Rw.slim.RowIndex :=
  cond b (Rw.neighbourIndex (Rw.sharedNeighbour σ)) (Rw.slimIndex σ)

theorem sideIndex_true_ne_false (σ : Rw.SharedFace) :
    Rw.sideIndex σ true ≠ Rw.sideIndex σ false := by
  simp only [sideIndex, Bool.cond_true, Bool.cond_false, slimIndex]
  rcases Rw.sharedNeighbour σ with F | F <;> simp [neighbourIndex]

theorem sideIndex_injective (σ : Rw.SharedFace) : Injective (Rw.sideIndex σ) := by
  intro b b' h
  cases b <;> cases b'
  · rfl
  · exact ((Rw.sideIndex_true_ne_false σ) h.symm).elim
  · exact ((Rw.sideIndex_true_ne_false σ) h).elim
  · rfl

theorem exists_rowFace (σ : Rw.SharedFace) (b : Bool) :
    ∃ m : ModelBoundaryFace (Rw.rowPiece (Rw.sideIndex σ b)),
      (Rw.rowPiece (Rw.sideIndex σ b)).map '' m.1 = Rw.sharedSet σ := by
  cases b
  · refine ⟨Rw.slim.endFace σ.1, ?_⟩
    change (Rw.slim.piece σ.1.1.1).map '' (Rw.slim.endFace σ.1).1 = Rw.slim.endSet σ.1
    rw [Rw.slim.endFace_eq σ.1]
    rfl
  · rw [Rw.sharedSet_eq_neighbourSet σ]
    change ∃ m : ModelBoundaryFace (Rw.rowPiece (Rw.neighbourIndex (Rw.sharedNeighbour σ))),
      (Rw.rowPiece (Rw.neighbourIndex (Rw.sharedNeighbour σ))).map '' m.1 =
        neighbourSet (Rw.sharedNeighbour σ)
    rcases Rw.sharedNeighbour σ with ⟨i, A⟩ | ⟨b, A, hA⟩
    · exact ⟨A, rfl⟩
    · exact ⟨A, rfl⟩

end Rows

theorem exists_face_of_eq {P Q : PieceEmbedding W} (h : P = Q) (m' : ModelBoundaryFace Q) :
    ∃ m : ModelBoundaryFace P, P.map '' m.1 = Q.map '' m'.1 := by
  subst h
  exact ⟨m', rfl⟩

theorem exists_sideFace (Rw : Rows W E) {V : VertexLayer W}
    (vlink : VertexModelLink Rw V) (σ : Rw.SharedFace) (b : Bool) :
    ∃ m : ModelBoundaryFace (V.vertex (vlink.index.symm (Rw.sideIndex σ b))).piece,
      (V.vertex (vlink.index.symm (Rw.sideIndex σ b))).piece.map '' m.1 = Rw.sharedSet σ := by
  have hP : (V.vertex (vlink.index.symm (Rw.sideIndex σ b))).piece =
      Rw.rowPiece (Rw.sideIndex σ b) := by
    rw [vlink.vertex_piece, Equiv.apply_symm_apply]
  obtain ⟨m', hm'⟩ := Rw.exists_rowFace σ b
  obtain ⟨m, hm⟩ := exists_face_of_eq hP m'
  exact ⟨m, hm.trans hm'⟩

theorem exists_externalFace (Rw : Rows W E) {V : VertexLayer W}
    {vlink : VertexModelLink Rw V} {O : PortLayer W E V} (olink : PortModelLink Rw vlink O)
    (i : Fin n) :
    ∃ m : ModelBoundaryFace (V.vertex (O.externalOwner i)).piece,
      (V.vertex (O.externalOwner i)).piece.map '' m.1 = range (E.torusMap i) := by
  have hP : (V.vertex (O.externalOwner i)).piece = Rw.cusp.piece i := by
    rw [olink.owner_vertex i]
    rfl
  obtain ⟨m, hm⟩ := exists_face_of_eq hP (Rw.cusp.externalModelFace i)
  refine ⟨m, hm.trans ?_⟩
  rw [Rw.cusp.externalModelFace_eq i]
  ext x
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, (Rw.cusp.external_end i t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, Rw.cusp.external_end i t⟩

abbrev Catalogue (V : VertexLayer W) : Type u :=
  Σ k : Fin V.vertexCount, ModelBoundaryFace (V.vertex k).piece

def catImage {V : VertexLayer W} (p : Catalogue V) : Set W.Carrier :=
  (V.vertex p.1).piece.map '' p.2.1

theorem catImage_nonempty {V : VertexLayer W} (p : Catalogue V) :
    (catImage p).Nonempty := by
  obtain ⟨x, hx, hc⟩ := p.2.2
  refine ⟨_, x, ?_, rfl⟩
  rw [hc]
  exact mem_connectedComponentIn hx

theorem catImage_subset_boundaryImage {V : VertexLayer W} (p : Catalogue V) :
    catImage p ⊆ (V.vertex p.1).boundaryImage :=
  image_mono p.2.subset

theorem catalogue_eq_of_meet {V : VertexLayer W} {p p' : Catalogue V} (h1 : p.1 = p'.1)
    (h : (catImage p ∩ catImage p').Nonempty) : p = p' := by
  obtain ⟨k, m⟩ := p
  obtain ⟨k', m'⟩ := p'
  dsimp only at h1
  subst h1
  obtain rfl := ModelBoundaryFace.eq_of_image_meet (m := m) (m' := m') h
  rfl

theorem catalogue_exhausted {V : VertexLayer W} {m : ℕ} (e : Fin m ≃ Catalogue V)
    (k : Fin V.vertexCount) :
    (⋃ (f : Fin m) (_ : (e f).1 = k), catImage (e f)) = (V.vertex k).boundaryImage := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun f hf => ?_
    rw [← hf]
    exact catImage_subset_boundaryImage (e f)
  · rintro _ ⟨q, hq, rfl⟩
    refine mem_iUnion₂.2 ⟨e.symm ⟨k, Component.of hq⟩, by rw [Equiv.apply_symm_apply], ?_⟩
    rw [Equiv.apply_symm_apply]
    exact ⟨q, mem_connectedComponentIn hq, rfl⟩

namespace Rows

variable (Rw : Rows W E)

abbrev SphereShared : Type := {σ : Rw.SharedFace // Rw.sharedShape σ = .sphere}

abbrev TorusShared : Type := {σ : Rw.SharedFace // Rw.sharedShape σ = .torus}

instance finite_sharedFace_GSF : Finite Rw.SharedFace :=
  Rw.finite_sharedFace

def sphereCount : ℕ := Nat.card Rw.SphereShared

def torusCount : ℕ := Nat.card Rw.TorusShared

def sphereEquiv : Fin Rw.sphereCount ≃ Rw.SphereShared :=
  (Finite.equivFin _).symm

def torusEquiv : Fin Rw.torusCount ≃ Rw.TorusShared :=
  (Finite.equivFin _).symm

theorem sphereShared_ne_torusShared (σ : Rw.SphereShared) (τ : Rw.TorusShared) :
    σ.1 ≠ τ.1 := by
  intro h
  have h1 := σ.2
  rw [h, τ.2] at h1
  cases h1

end Rows

section Entries

variable (Rw : Rows W E) (V : VertexLayer W) (vlink : VertexModelLink Rw V)
  (O : PortLayer W E V) (olink : PortModelLink Rw vlink O)

def sideVertex (σ : Rw.SharedFace) (b : Bool) : Fin V.vertexCount :=
  vlink.index.symm (Rw.sideIndex σ b)

def sideFace (σ : Rw.SharedFace) (b : Bool) :
    ModelBoundaryFace (V.vertex (sideVertex Rw V vlink σ b)).piece :=
  Classical.choose (exists_sideFace Rw vlink σ b)

theorem sideFace_image (σ : Rw.SharedFace) (b : Bool) :
    (V.vertex (sideVertex Rw V vlink σ b)).piece.map '' (sideFace Rw V vlink σ b).1 =
      Rw.sharedSet σ :=
  Classical.choose_spec (exists_sideFace Rw vlink σ b)

theorem image_sideVertex (σ : Rw.SharedFace) (b : Bool) :
    (V.vertex (sideVertex Rw V vlink σ b)).image = Rw.slim.rowSet (Rw.sideIndex σ b) := by
  rw [VertexModelLink.image_eq, sideVertex, Equiv.apply_symm_apply]

theorem index_sideVertex (σ : Rw.SharedFace) (b : Bool) :
    vlink.index (sideVertex Rw V vlink σ b) = Rw.sideIndex σ b :=
  Equiv.apply_symm_apply _ _

def externalFace (i : Fin n) : ModelBoundaryFace (V.vertex (O.externalOwner i)).piece :=
  Classical.choose (exists_externalFace Rw olink i)

theorem externalFace_image (i : Fin n) :
    (V.vertex (O.externalOwner i)).piece.map '' (externalFace Rw V vlink O olink i).1 =
      range (E.torusMap i) :=
  Classical.choose_spec (exists_externalFace Rw olink i)

def sEntry (c : Fin Rw.sphereCount) (b : Bool) : Catalogue V :=
  ⟨sideVertex Rw V vlink (Rw.sphereEquiv c).1 b, sideFace Rw V vlink _ b⟩

def tEntry (c : Fin Rw.torusCount) (b : Bool) : Catalogue V :=
  ⟨sideVertex Rw V vlink (Rw.torusEquiv c).1 b, sideFace Rw V vlink _ b⟩

def xEntry (i : Fin n) : Catalogue V :=
  ⟨O.externalOwner i, externalFace Rw V vlink O olink i⟩

theorem catImage_sEntry (c : Fin Rw.sphereCount) (b : Bool) :
    catImage (sEntry Rw V vlink c b) = Rw.sharedSet (Rw.sphereEquiv c).1 :=
  sideFace_image Rw V vlink _ b

theorem catImage_tEntry (c : Fin Rw.torusCount) (b : Bool) :
    catImage (tEntry Rw V vlink c b) = Rw.sharedSet (Rw.torusEquiv c).1 :=
  sideFace_image Rw V vlink _ b

theorem catImage_xEntry (i : Fin n) :
    catImage (xEntry Rw V vlink O olink i) = range (E.torusMap i) :=
  externalFace_image Rw V vlink O olink i

theorem sEntry_injective {c c' : Fin Rw.sphereCount} {b b' : Bool}
    (h : sEntry Rw V vlink c b = sEntry Rw V vlink c' b') : c = c' ∧ b = b' := by
  have himg := congrArg catImage h
  rw [catImage_sEntry, catImage_sEntry] at himg
  have hcc : c = c' :=
    (Rw.sphereEquiv).injective (Subtype.ext (Rw.sharedSet_injective himg))
  subst hcc
  refine ⟨rfl, Rw.sideIndex_injective (Rw.sphereEquiv c).1 ?_⟩
  have h1 := congrArg Sigma.fst h
  exact vlink.index.symm.injective h1

theorem tEntry_injective {c c' : Fin Rw.torusCount} {b b' : Bool}
    (h : tEntry Rw V vlink c b = tEntry Rw V vlink c' b') : c = c' ∧ b = b' := by
  have himg := congrArg catImage h
  rw [catImage_tEntry, catImage_tEntry] at himg
  have hcc : c = c' :=
    (Rw.torusEquiv).injective (Subtype.ext (Rw.sharedSet_injective himg))
  subst hcc
  refine ⟨rfl, Rw.sideIndex_injective (Rw.torusEquiv c).1 ?_⟩
  have h1 := congrArg Sigma.fst h
  exact vlink.index.symm.injective h1

theorem xEntry_injective {i i' : Fin n}
    (h : xEntry Rw V vlink O olink i = xEntry Rw V vlink O olink i') : i = i' := by
  have h1 := congrArg (fun p => vlink.index p.1) h
  simp only [xEntry, olink.owner_index] at h1
  simpa using h1

theorem sEntry_ne_tEntry (c : Fin Rw.sphereCount) (b : Bool)
    (c' : Fin Rw.torusCount) (b' : Bool) :
    sEntry Rw V vlink c b ≠ tEntry Rw V vlink c' b' := by
  intro h
  have himg := congrArg catImage h
  rw [catImage_sEntry, catImage_tEntry] at himg
  exact Rw.sphereShared_ne_torusShared _ _ (Rw.sharedSet_injective himg)

theorem sEntry_ne_xEntry (c : Fin Rw.sphereCount) (b : Bool) (i : Fin n) :
    sEntry Rw V vlink c b ≠ xEntry Rw V vlink O olink i := by
  intro h
  have himg := congrArg catImage h
  rw [catImage_sEntry, catImage_xEntry] at himg
  obtain ⟨x, hx⟩ := Rw.sharedSet_nonempty (Rw.sphereEquiv c).1
  exact Set.disjoint_left.1 (Rw.sharedSet_disjoint_torusMap _ i) hx (himg ▸ hx)

theorem tEntry_ne_xEntry (c : Fin Rw.torusCount) (b : Bool) (i : Fin n) :
    tEntry Rw V vlink c b ≠ xEntry Rw V vlink O olink i := by
  intro h
  have himg := congrArg catImage h
  rw [catImage_tEntry, catImage_xEntry] at himg
  obtain ⟨x, hx⟩ := Rw.sharedSet_nonempty (Rw.torusEquiv c).1
  exact Set.disjoint_left.1 (Rw.sharedSet_disjoint_torusMap _ i) hx (himg ▸ hx)

open Classical in
def kindOf (p : Catalogue V) : FaceKind n Rw.torusCount Rw.sphereCount :=
  if h : ∃ cb : Fin Rw.sphereCount × Bool, sEntry Rw V vlink cb.1 cb.2 = p then
    .sphereSeam h.choose.1 h.choose.2
  else if h' : ∃ cb : Fin Rw.torusCount × Bool, tEntry Rw V vlink cb.1 cb.2 = p then
    .torusSeam h'.choose.1 h'.choose.2
  else if h'' : ∃ i, xEntry Rw V vlink O olink i = p then .external h''.choose
  else .partitioned

variable {Rw V vlink O olink} in
theorem kindOf_sphereSeam_iff {p : Catalogue V} {c : Fin Rw.sphereCount} {b : Bool} :
    kindOf Rw V vlink O olink p = .sphereSeam c b ↔ p = sEntry Rw V vlink c b := by
  constructor
  · intro h
    unfold kindOf at h
    split_ifs at h with h1 h2 h3
    · injection h with hc hb
      rw [← h1.choose_spec, hc, hb]
  · rintro rfl
    unfold kindOf
    rw [dite_eq_left ⟨(c, b), rfl⟩]
    have h1 : ∃ cb : Fin Rw.sphereCount × Bool,
        sEntry Rw V vlink cb.1 cb.2 = sEntry Rw V vlink c b := ⟨(c, b), rfl⟩
    obtain ⟨hc, hb⟩ := sEntry_injective Rw V vlink h1.choose_spec
    rw [hc, hb]

variable {Rw V vlink O olink} in
theorem kindOf_torusSeam_iff {p : Catalogue V} {c : Fin Rw.torusCount} {b : Bool} :
    kindOf Rw V vlink O olink p = .torusSeam c b ↔ p = tEntry Rw V vlink c b := by
  constructor
  · intro h
    unfold kindOf at h
    split_ifs at h with h1 h2 h3
    · injection h with hc hb
      rw [← h2.choose_spec, hc, hb]
  · rintro rfl
    unfold kindOf
    rw [dite_eq_right (by
      rintro ⟨cb, hcb⟩
      exact sEntry_ne_tEntry Rw V vlink cb.1 cb.2 c b hcb), dite_eq_left ⟨(c, b), rfl⟩]
    have h1 : ∃ cb : Fin Rw.torusCount × Bool,
        tEntry Rw V vlink cb.1 cb.2 = tEntry Rw V vlink c b := ⟨(c, b), rfl⟩
    obtain ⟨hc, hb⟩ := tEntry_injective Rw V vlink h1.choose_spec
    rw [hc, hb]

variable {Rw V vlink O olink} in
theorem kindOf_external_iff {p : Catalogue V} {i : Fin n} :
    kindOf Rw V vlink O olink p = .external i ↔ p = xEntry Rw V vlink O olink i := by
  constructor
  · intro h
    unfold kindOf at h
    split_ifs at h with h1 h2 h3
    · injection h with hi
      rw [← h3.choose_spec, hi]
  · rintro rfl
    unfold kindOf
    rw [dite_eq_right (by
      rintro ⟨cb, hcb⟩
      exact sEntry_ne_xEntry Rw V vlink O olink cb.1 cb.2 i hcb), dite_eq_right (by
      rintro ⟨cb, hcb⟩
      exact tEntry_ne_xEntry Rw V vlink O olink cb.1 cb.2 i hcb), dite_eq_left ⟨i, rfl⟩]
    have h1 : ∃ i', xEntry Rw V vlink O olink i' = xEntry Rw V vlink O olink i := ⟨i, rfl⟩
    rw [xEntry_injective Rw V vlink O olink h1.choose_spec]

end Entries

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
