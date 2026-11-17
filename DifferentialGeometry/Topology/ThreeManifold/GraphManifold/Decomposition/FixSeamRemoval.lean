module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Faces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.VertexPortLayers
public import DifferentialGeometry.Topology.ClosedUnion
public import DifferentialGeometry.Topology.Planar.PolygonRounding
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Gluing
public import DifferentialGeometry.Topology.RelativeInterior
import all DifferentialGeometry.Topology.Planar.PolygonRounding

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

theorem interior_rowSet_disjoint_slimExcisedRegion {Z : ZeroDomains W} {C : CuspCores W E}
    (S : SlimPieces W Z C) (a : S.RowIndex) :
    Disjoint (interior (S.rowSet a)) (slimExcisedRegion S) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨hx1, hx2⟩
  rcases a with i | b | j
  · exact hx1 (interior_mono ((subset_iUnion (fun i => range (Z.piece i).map) i).trans
      subset_union_left) hx)
  · exact hx1 (interior_mono ((subset_iUnion (fun b => range (C.piece b).map) b).trans
      subset_union_right) hx)
  · exact hx2 (interior_inter_subset_relInt ⟨interior_mono
      (subset_iUnion (fun j => range (S.piece j).map) j) hx, hx1⟩)

theorem Junctions.slim_interior_subset_zeroCuspComplement {Z : ZeroDomains W} {C : CuspCores W E}
    {S : SlimPieces W Z C} {P : EdgeBundle W} {R : CircleBundle W}
    (J : Junctions W E Z C S P R) (j : Fin S.count) :
    interior (range (S.piece j).map) ⊆ zeroCuspComplement Z C := by
  intro x hx hxZC
  let Fam : Fin Z.count ⊕ Fin n → Set W.Carrier :=
    Sum.elim (fun i => range (Z.piece i).map) (fun b => range (C.piece b).map)
  have hcl : ∀ a, IsClosed (Fam a) := by
    rintro (i | b)
    · exact (Z.piece i).isClosed_range
    · exact (C.piece b).isClosed_range
  have hU : interior (range (S.piece j).map) ∩
      interior ((⋃ i, range (Z.piece i).map) ∪ ⋃ b, range (C.piece b).map) = ∅ := by
    refine eq_empty_of_subset_iUnion_closed_of_disjoint_interiors (F := Fam) hcl
      (isOpen_interior.inter isOpen_interior) ?_ ?_
    · intro y hy
      rcases interior_subset hy.2 with hy' | hy'
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
        exact mem_iUnion.2 ⟨Sum.inl i, hi⟩
      · obtain ⟨b, hb⟩ := mem_iUnion.1 hy'
        exact mem_iUnion.2 ⟨Sum.inr b, hb⟩
    · rintro (i | b)
      · have hd := J.interiors_disjoint
          (show (Sum.inl (Sum.inr (Sum.inr j)) : S.RowIndex ⊕ Bool) ≠ Sum.inl (Sum.inl i) by simp)
        exact hd.mono_left inter_subset_left
      · have hd := J.interiors_disjoint
          (show (Sum.inl (Sum.inr (Sum.inr j)) : S.RowIndex ⊕ Bool) ≠
            Sum.inl (Sum.inr (Sum.inl b)) by simp)
        exact hd.mono_left inter_subset_left
  have hmem : x ∈ interior (range (S.piece j).map) ∩
      interior ((⋃ i, range (Z.piece i).map) ∪ ⋃ b, range (C.piece b).map) := ⟨hx, hxZC⟩
  rw [hU] at hmem
  exact hmem

theorem Junctions.slim_interior_subset_relInt {Z : ZeroDomains W} {C : CuspCores W E}
    {S : SlimPieces W Z C} {P : EdgeBundle W} {R : CircleBundle W}
    (J : Junctions W E Z C S P R) (j : Fin S.count) :
    interior (range (S.piece j).map) ⊆ Topology.relInterior (zeroCuspComplement Z C) S.union := fun _ hx =>
  interior_inter_subset_relInt
    ⟨interior_mono (subset_iUnion (fun j => range (S.piece j).map) j) hx,
      J.slim_interior_subset_zeroCuspComplement j hx⟩

def seamSideInterval : Bool → Set ℝ
  | true => Ioc (-1) 0
  | false => Ico 0 1

def seamOpenSideInterval : Bool → Set ℝ
  | true => Ioo (-1) 0
  | false => Ioo 0 1

theorem isOpen_seamOpenSideInterval (b : Bool) : IsOpen (seamOpenSideInterval b) := by
  cases b
  · exact isOpen_Ioo
  · exact isOpen_Ioo

theorem seamOpenSideInterval_subset (b : Bool) : seamOpenSideInterval b ⊆ seamSideInterval b := by
  cases b
  · exact Ioo_subset_Ico_self
  · exact Ioo_subset_Ioc_self

theorem seamOpenSideInterval_subset_Ioo (b : Bool) :
    seamOpenSideInterval b ⊆ Ioo (-1 : ℝ) 1 := by
  cases b
  · exact Ioo_subset_Ioo (by norm_num) le_rfl
  · exact Ioo_subset_Ioo le_rfl (by norm_num)

theorem mem_seamOpenSideInterval_of_ne {b : Bool} {s : ℝ} (hs : s ∈ seamSideInterval b)
    (h0 : s ≠ 0) : s ∈ seamOpenSideInterval b := by
  cases b
  · obtain ⟨h1, h2⟩ := hs
    exact ⟨lt_of_le_of_ne h1 (Ne.symm h0), h2⟩
  · obtain ⟨h1, h2⟩ := hs
    exact ⟨h1, lt_of_le_of_ne h2 h0⟩

theorem sphereSeam_exists_of_mem_target (σ : SphereSeam W) {x : W.Carrier}
    (hx : x ∈ σ.collar.target) : ∃ z s, -1 < s ∧ s < 1 ∧ σ.collar (z, s) = x := by
  have hp := σ.collar.map_target hx
  rw [σ.source_eq, sphereSignedCollarSource] at hp
  exact ⟨_, _, hp.2.1, hp.2.2, σ.collar.right_inv hx⟩

theorem torusSeam_exists_of_mem_target (σ : TorusSeam W) {x : W.Carrier}
    (hx : x ∈ σ.collar.target) : ∃ t s, -1 < s ∧ s < 1 ∧ σ.collar (t, s) = x := by
  have hp := σ.collar.map_target hx
  rw [σ.source_eq, signedCollarSource] at hp
  exact ⟨_, _, hp.1, hp.2, σ.collar.right_inv hx⟩

theorem sphereSeam_isOpen_side (σ : SphereSeam W) (b : Bool) :
    IsOpen (σ.collar '' (univ ×ˢ seamOpenSideInterval b)) := by
  refine σ.collar.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (isOpen_univ.prod (isOpen_seamOpenSideInterval b)) ?_
  intro p hp
  change p ∈ σ.collar.source
  rw [σ.source_eq, sphereSignedCollarSource]
  exact ⟨mem_univ _, seamOpenSideInterval_subset_Ioo b hp.2⟩

theorem torusSeam_isOpen_side (σ : TorusSeam W) (b : Bool) :
    IsOpen (σ.collar '' (univ ×ˢ seamOpenSideInterval b)) := by
  refine σ.collar.toOpenPartialHomeomorph.isOpen_image_of_subset_source
    (isOpen_univ.prod (isOpen_seamOpenSideInterval b)) ?_
  intro p hp
  change p ∈ σ.collar.source
  rw [σ.source_eq, signedCollarSource]
  exact seamOpenSideInterval_subset_Ioo b hp.2

theorem SeamLayer.sphereSeam_mem_side {V : VertexLayer W} {circ : CircleRegion W}
    (S : SeamLayer W V circ) (c : Fin S.sphereSeamCount) (b : Bool) (z : ClosureSphere.{u})
    {s : ℝ} (hs : s ∈ seamSideInterval b) :
    (S.sphereSeam c).collar (z, s) ∈ (V.vertex (S.sphereSide c b)).image := by
  cases b
  · obtain ⟨h1, h2⟩ := hs
    exact S.sphereSide_pos c z s h1 h2
  · obtain ⟨h1, h2⟩ := hs
    exact S.sphereSide_neg c z s h2 h1

theorem SeamLayer.sphereSeam_mem_interior_side {V : VertexLayer W} {circ : CircleRegion W}
    (S : SeamLayer W V circ) (c : Fin S.sphereSeamCount) (b : Bool) (z : ClosureSphere.{u})
    {s : ℝ} (hs : s ∈ seamOpenSideInterval b) :
    (S.sphereSeam c).collar (z, s) ∈ interior (V.vertex (S.sphereSide c b)).image := by
  refine interior_maximal ?_ (sphereSeam_isOpen_side (S.sphereSeam c) b)
    ⟨(z, s), ⟨mem_univ _, hs⟩, rfl⟩
  rintro _ ⟨⟨z', s'⟩, ⟨-, hs'⟩, rfl⟩
  exact S.sphereSeam_mem_side c b z' (seamOpenSideInterval_subset b hs')

theorem Rows.rowSet_neighbourIndex_subset (Rw : Rows W E)
    (G : NeighbourFace Rw.zero Rw.cusp) :
    Rw.slim.rowSet (Rw.neighbourIndex G) ⊆
      (⋃ i, range (Rw.zero.piece i).map) ∪ ⋃ b, range (Rw.cusp.piece b).map := by
  rcases G with G | G
  · exact (subset_iUnion (fun i => range (Rw.zero.piece i).map) G.1).trans subset_union_left
  · exact (subset_iUnion (fun b => range (Rw.cusp.piece b).map) G.1).trans subset_union_right

section Seams

variable {Rw : Rows W E} {V : VertexLayer W} {VL : VertexModelLink Rw V}
  {O : PortLayer W E V} {circ : CircleRegion W} {S : SeamLayer W V circ}
  {F : FaceLayer W E V S O} {N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier}

theorem SeamFacesLink.sphereSlice_mem_relInt (L : SeamFacesLink Rw V VL O S F N)
    (c : Fin S.sphereSeamCount) (z : ClosureSphere.{u}) :
    (S.sphereSeam c).collar (z, 0) ∈ Topology.relInterior (zeroCuspComplement Rw.zero Rw.cusp) Rw.slim.union := by
  have h : (S.sphereSeam c).collar (z, 0) ∈ Rw.sharedSet (L.sphereEquiv c).1 := by
    rw [← L.sphere_slim c]
    exact ⟨z, rfl⟩
  exact Rw.junctions.shared_removed _ h

theorem SeamFacesLink.sphereSeam_target_disjoint (L : SeamFacesLink Rw V VL O S F N)
    (c : Fin S.sphereSeamCount) :
    Disjoint (S.sphereSeam c).collar.target (slimExcisedRegion Rw.slim) := by
  rw [Set.disjoint_left]
  intro x hx hxM
  obtain ⟨z, s, hs1, hs2, rfl⟩ := sphereSeam_exists_of_mem_target (S.sphereSeam c) hx
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hI := S.sphereSeam_mem_interior_side c true z
      (show s ∈ seamOpenSideInterval true from ⟨hs1, hs⟩)
    rw [VL.image_eq] at hI
    exact Set.disjoint_left.1 (interior_rowSet_disjoint_slimExcisedRegion Rw.slim _) hI hxM
  · exact hxM.2 (L.sphereSlice_mem_relInt c z)
  · have hI := S.sphereSeam_mem_interior_side c false z
      (show s ∈ seamOpenSideInterval false from ⟨hs, hs2⟩)
    rw [VL.image_eq] at hI
    exact Set.disjoint_left.1 (interior_rowSet_disjoint_slimExcisedRegion Rw.slim _) hI hxM

theorem SeamFacesLink.sphere_slimSide_removed (L : SeamFacesLink Rw V VL O S F N)
    (c : Fin S.sphereSeamCount) {b : Bool}
    (hb : VL.index (S.sphereSide c b) = Rw.slimIndex (L.sphereEquiv c).1)
    (z : ClosureSphere.{u}) {s : ℝ} (hs : s ∈ seamSideInterval b) :
    (S.sphereSeam c).collar (z, s) ∈ Topology.relInterior (zeroCuspComplement Rw.zero Rw.cusp) Rw.slim.union := by
  by_cases h0 : s = 0
  · subst h0
    exact L.sphereSlice_mem_relInt c z
  · have hI := S.sphereSeam_mem_interior_side c b z (mem_seamOpenSideInterval_of_ne hs h0)
    rw [VL.image_eq, hb] at hI
    exact Rw.junctions.slim_interior_subset_relInt (L.sphereEquiv c).1.1.1.1 hI

theorem SeamFacesLink.exists_sphere_slimSide_removed (L : SeamFacesLink Rw V VL O S F N)
    (c : Fin S.sphereSeamCount) :
    ∃ b, VL.index (S.sphereSide c b) = Rw.slimIndex (L.sphereEquiv c).1 ∧
      ∀ (z : ClosureSphere.{u}) (s : ℝ), s ∈ seamSideInterval b →
        (S.sphereSeam c).collar (z, s) ∈ Topology.relInterior (zeroCuspComplement Rw.zero Rw.cusp) Rw.slim.union := by
  obtain ⟨b, hb, -⟩ := L.sphere_owner c
  exact ⟨b, hb, fun z s hs => L.sphere_slimSide_removed c hb z hs⟩

theorem SeamFacesLink.sphere_neighbourSide_not_mem (L : SeamFacesLink Rw V VL O S F N)
    (c : Fin S.sphereSeamCount) {b : Bool}
    (hb : VL.index (S.sphereSide c b) =
      Rw.neighbourIndex (Rw.sharedNeighbour (L.sphereEquiv c).1))
    (z : ClosureSphere.{u}) {s : ℝ} (hs : s ∈ seamOpenSideInterval b) :
    (S.sphereSeam c).collar (z, s) ∉ zeroCuspComplement Rw.zero Rw.cusp := by
  have hI := S.sphereSeam_mem_interior_side c b z hs
  rw [VL.image_eq, hb] at hI
  exact fun hM => hM (interior_mono (Rw.rowSet_neighbourIndex_subset _) hI)

end Seams

section TorusSeams

variable {Rw : Rows W E} {V : VertexLayer W} {VL : VertexModelLink Rw V}
  {O : PortLayer W E V} {circ : CircleRegion W} {S : SeamLayer W V circ}
  {F : FaceLayer W E V S O} {N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier}

theorem SeamFacesLink.torusSeam_mem_side (L : SeamFacesLink Rw V VL O S F N)
    (c : Fin S.torusSeamCount) (b : Bool) (t : Torus) {s : ℝ} (hs : s ∈ seamSideInterval b) :
    (S.torusSeam c).collar (t, s) ∈ (V.vertex (L.torusOwner c b)).image := by
  cases b
  · obtain ⟨h1, h2⟩ := hs
    have h := S.torusSide_pos c t s h1 h2
    rw [L.torusSide_eq] at h
    exact h
  · obtain ⟨h1, h2⟩ := hs
    have h := S.torusSide_neg c t s h1 h2
    rw [L.torusSide_eq] at h
    exact h

theorem SeamFacesLink.torusSeam_mem_interior_side (L : SeamFacesLink Rw V VL O S F N)
    (c : Fin S.torusSeamCount) (b : Bool) (t : Torus) {s : ℝ}
    (hs : s ∈ seamOpenSideInterval b) :
    (S.torusSeam c).collar (t, s) ∈ interior (V.vertex (L.torusOwner c b)).image := by
  refine interior_maximal ?_ (torusSeam_isOpen_side (S.torusSeam c) b)
    ⟨(t, s), ⟨mem_univ _, hs⟩, rfl⟩
  rintro _ ⟨⟨t', s'⟩, ⟨-, hs'⟩, rfl⟩
  exact L.torusSeam_mem_side c b t' (seamOpenSideInterval_subset b hs')

theorem SeamFacesLink.torusSlice_mem_relInt (L : SeamFacesLink Rw V VL O S F N)
    (c : Fin S.torusSeamCount) (t : Torus) :
    (S.torusSeam c).collar (t, 0) ∈ Topology.relInterior (zeroCuspComplement Rw.zero Rw.cusp) Rw.slim.union := by
  have h : (S.torusSeam c).collar (t, 0) ∈ Rw.sharedSet (L.torusEquiv c).1 := by
    rw [← L.torus_slim c]
    exact ⟨t, rfl⟩
  exact Rw.junctions.shared_removed _ h

theorem SeamFacesLink.torusSeam_target_disjoint (L : SeamFacesLink Rw V VL O S F N)
    (c : Fin S.torusSeamCount) :
    Disjoint (S.torusSeam c).collar.target (slimExcisedRegion Rw.slim) := by
  rw [Set.disjoint_left]
  intro x hx hxM
  obtain ⟨t, s, hs1, hs2, rfl⟩ := torusSeam_exists_of_mem_target (S.torusSeam c) hx
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hI := L.torusSeam_mem_interior_side c true t
      (show s ∈ seamOpenSideInterval true from ⟨hs1, hs⟩)
    rw [VL.image_eq] at hI
    exact Set.disjoint_left.1 (interior_rowSet_disjoint_slimExcisedRegion Rw.slim _) hI hxM
  · exact hxM.2 (L.torusSlice_mem_relInt c t)
  · have hI := L.torusSeam_mem_interior_side c false t
      (show s ∈ seamOpenSideInterval false from ⟨hs, hs2⟩)
    rw [VL.image_eq] at hI
    exact Set.disjoint_left.1 (interior_rowSet_disjoint_slimExcisedRegion Rw.slim _) hI hxM

theorem SeamFacesLink.torus_slimSide_removed (L : SeamFacesLink Rw V VL O S F N)
    (c : Fin S.torusSeamCount) {b : Bool}
    (hb : VL.index (L.torusOwner c b) = Rw.slimIndex (L.torusEquiv c).1)
    (t : Torus) {s : ℝ} (hs : s ∈ seamSideInterval b) :
    (S.torusSeam c).collar (t, s) ∈ Topology.relInterior (zeroCuspComplement Rw.zero Rw.cusp) Rw.slim.union := by
  by_cases h0 : s = 0
  · subst h0
    exact L.torusSlice_mem_relInt c t
  · have hI := L.torusSeam_mem_interior_side c b t (mem_seamOpenSideInterval_of_ne hs h0)
    rw [VL.image_eq, hb] at hI
    exact Rw.junctions.slim_interior_subset_relInt (L.torusEquiv c).1.1.1.1 hI

theorem SeamFacesLink.exists_torus_slimSide_removed (L : SeamFacesLink Rw V VL O S F N)
    (c : Fin S.torusSeamCount) :
    ∃ b, VL.index (L.torusOwner c b) = Rw.slimIndex (L.torusEquiv c).1 ∧
      ∀ (t : Torus) (s : ℝ), s ∈ seamSideInterval b →
        (S.torusSeam c).collar (t, s) ∈ Topology.relInterior (zeroCuspComplement Rw.zero Rw.cusp) Rw.slim.union := by
  obtain ⟨b, hb, -⟩ := L.torus_owner c
  exact ⟨b, hb, fun t s hs => L.torus_slimSide_removed c hb t hs⟩

theorem SeamFacesLink.torus_neighbourSide_not_mem (L : SeamFacesLink Rw V VL O S F N)
    (c : Fin S.torusSeamCount) {b : Bool}
    (hb : VL.index (L.torusOwner c b) =
      Rw.neighbourIndex (Rw.sharedNeighbour (L.torusEquiv c).1))
    (t : Torus) {s : ℝ} (hs : s ∈ seamOpenSideInterval b) :
    (S.torusSeam c).collar (t, s) ∉ zeroCuspComplement Rw.zero Rw.cusp := by
  have hI := L.torusSeam_mem_interior_side c b t hs
  rw [VL.image_eq, hb] at hI
  exact fun hM => hM (interior_mono (Rw.rowSet_neighbourIndex_subset _) hI)

end TorusSeams

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
