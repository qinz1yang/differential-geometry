import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFacesBoundary
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFacesDisjoint
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFacesSeams

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

section Assembly

variable (Rw : FC39RowsV2 W E) (V : VertexLayer W) (vlink : VertexModelLink Rw V)
  (O : PortLayer W E V) (olink : PortModelLink Rw vlink O)
  (N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier) (hN : SharedSafe Rw N)

def sSeam_GSF (τ : Rw.SphereShared_GSF) : SphereSeam W :=
  Classical.choose (Rw.exists_sphereSeam_GSF N hN τ.1 τ.2)

def sParam_GSF (τ : Rw.SphereShared_GSF) : ClosureSphere.{u} → W.Carrier :=
  Classical.choose (Classical.choose_spec (Rw.exists_sphereSeam_GSF N hN τ.1 τ.2))

theorem sSeam_spec_GSF (τ : Rw.SphereShared_GSF) :
    IsSmoothEmbedding (𝓡 2) W.model ∞ (sParam_GSF Rw N hN τ) ∧
      (∀ z, (sSeam_GSF Rw N hN τ).collar (z, 0) = sParam_GSF Rw N hN τ z) ∧
      range (sParam_GSF Rw N hN τ) = Rw.sharedSet τ.1 ∧
      (∀ z s, s ≤ 0 → -1 < s → (sSeam_GSF Rw N hN τ).collar (z, s) ∈
        Rw.slim.rowSet (Rw.neighbourIndex (Rw.sharedNeighbour τ.1))) ∧
      (∀ z s, 0 ≤ s → s < 1 →
        (sSeam_GSF Rw N hN τ).collar (z, s) ∈ Rw.slim.rowSet (Rw.slimIndex τ.1)) ∧
      closure (sSeam_GSF Rw N hN τ).collar.target ⊆ (N τ.1 : Set W.Carrier) :=
  Classical.choose_spec (Classical.choose_spec (Rw.exists_sphereSeam_GSF N hN τ.1 τ.2))

def tSeam_GSF (τ : Rw.TorusShared_GSF) : TorusSeam W :=
  Classical.choose (Rw.exists_torusSeam_GSF N hN τ.1 τ.2)

def tParam_GSF (τ : Rw.TorusShared_GSF) : Torus → W.Carrier :=
  Classical.choose (Classical.choose_spec (Rw.exists_torusSeam_GSF N hN τ.1 τ.2))

theorem tSeam_spec_GSF (τ : Rw.TorusShared_GSF) :
    IsSmoothEmbedding torusModel W.model ∞ (tParam_GSF Rw N hN τ) ∧
      (∀ t, (tSeam_GSF Rw N hN τ).collar (t, 0) = tParam_GSF Rw N hN τ t) ∧
      range (tParam_GSF Rw N hN τ) = Rw.sharedSet τ.1 ∧
      (∀ t s, -1 < s → s ≤ 0 → (tSeam_GSF Rw N hN τ).collar (t, s) ∈
        Rw.slim.rowSet (Rw.neighbourIndex (Rw.sharedNeighbour τ.1))) ∧
      (∀ t s, 0 ≤ s → s < 1 →
        (tSeam_GSF Rw N hN τ).collar (t, s) ∈ Rw.slim.rowSet (Rw.slimIndex τ.1)) ∧
      closure (tSeam_GSF Rw N hN τ).collar.target ⊆ (N τ.1 : Set W.Carrier) :=
  Classical.choose_spec (Classical.choose_spec (Rw.exists_torusSeam_GSF N hN τ.1 τ.2))

theorem sphereSide_ne_GSF (c d : Fin Rw.sphereCount_GSF) (hcd : c ≠ d) :
    (Rw.sphereEquiv_GSF c).1 ≠ (Rw.sphereEquiv_GSF d).1 := fun h =>
  hcd ((Rw.sphereEquiv_GSF).injective (Subtype.ext h))

theorem torusSide_ne_GSF (c d : Fin Rw.torusCount_GSF) (hcd : c ≠ d) :
    (Rw.torusEquiv_GSF c).1 ≠ (Rw.torusEquiv_GSF d).1 := fun h =>
  hcd ((Rw.torusEquiv_GSF).injective (Subtype.ext h))

def seamLayer_GSF (circ : CircleRegion W) : SeamLayer W V circ where
  torusSeamCount := Rw.torusCount_GSF
  torusSeam c := tSeam_GSF Rw N hN (Rw.torusEquiv_GSF c)
  torusSide c b := some (sideVertex_GSF Rw V vlink (Rw.torusEquiv_GSF c).1 b)
  torusSide_neg c t s hs hs' := by
    change _ ∈ (V.vertex (sideVertex_GSF Rw V vlink (Rw.torusEquiv_GSF c).1 true)).image
    rw [image_sideVertex_GSF]
    exact (tSeam_spec_GSF Rw N hN _).2.2.2.1 t s hs hs'
  torusSide_pos c t s hs hs' := by
    change _ ∈ (V.vertex (sideVertex_GSF Rw V vlink (Rw.torusEquiv_GSF c).1 false)).image
    rw [image_sideVertex_GSF]
    exact (tSeam_spec_GSF Rw N hN _).2.2.2.2.1 t s hs hs'
  torusSeam_disjoint c d hcd :=
    (hN.closure_disjoint (torusSide_ne_GSF Rw c d hcd)).mono
      ((subset_closure.trans (tSeam_spec_GSF Rw N hN _).2.2.2.2.2).trans subset_closure)
      ((subset_closure.trans (tSeam_spec_GSF Rw N hN _).2.2.2.2.2).trans subset_closure)
  sphereSeamCount := Rw.sphereCount_GSF
  sphereSeam c := sSeam_GSF Rw N hN (Rw.sphereEquiv_GSF c)
  sphereSide c b := sideVertex_GSF Rw V vlink (Rw.sphereEquiv_GSF c).1 b
  sphereSide_neg c z s hs hs' := by
    rw [image_sideVertex_GSF]
    exact (sSeam_spec_GSF Rw N hN _).2.2.2.1 z s hs hs'
  sphereSide_pos c z s hs hs' := by
    rw [image_sideVertex_GSF]
    exact (sSeam_spec_GSF Rw N hN _).2.2.2.2.1 z s hs hs'
  sphereSeam_disjoint c d hcd :=
    (hN.closure_disjoint (sphereSide_ne_GSF Rw c d hcd)).mono
      ((subset_closure.trans (sSeam_spec_GSF Rw N hN _).2.2.2.2.2).trans subset_closure)
      ((subset_closure.trans (sSeam_spec_GSF Rw N hN _).2.2.2.2.2).trans subset_closure)
  sphere_torus_seam_disjoint c d :=
    (hN.closure_disjoint (Rw.sphereShared_ne_torusShared_GSF _ _)).mono
      ((subset_closure.trans (sSeam_spec_GSF Rw N hN _).2.2.2.2.2).trans subset_closure)
      ((subset_closure.trans (tSeam_spec_GSF Rw N hN _).2.2.2.2.2).trans subset_closure)

def faceLayer_GSF (circ : CircleRegion W) :
    FaceLayer W E V (seamLayer_GSF Rw V vlink N hN circ) O where
  faceCount := Nat.card (Catalogue_GSF V)
  face f := catImage_GSF (catEquiv_GSF V f)
  faceOwner f := (catEquiv_GSF V f).1
  faceModel f := catModel_GSF (catEquiv_GSF V f)
  face_exhausted k := catalogue_exhausted_GSF (catEquiv_GSF V) k
  faceKind f := kindOf_GSF Rw V vlink O olink (catEquiv_GSF V f)
  face_disjoint f f' hne hs ht := by
    refine catImage_disjoint_GSF Rw V vlink (fun h => hne ((catEquiv_GSF V).injective h))
      (fun c b hcb => hs c b ⟨?_, ?_⟩) (fun c b hcb => ht c b ⟨?_, ?_⟩)
    · exact (kindOf_sphereSeam_iff_GSF (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).2 hcb.1
    · exact (kindOf_sphereSeam_iff_GSF (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).2 hcb.2
    · exact (kindOf_torusSeam_iff_GSF (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).2 hcb.1
    · exact (kindOf_torusSeam_iff_GSF (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).2 hcb.2
  face_external f i h := by
    have hf := (kindOf_external_iff_GSF (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).1 h
    refine ⟨?_, ?_⟩
    · rw [hf]
      exact catImage_xEntry_GSF Rw V vlink O olink i
    · rw [hf]
      rfl
  external_face i := ⟨(catEquiv_GSF V).symm (xEntry_GSF Rw V vlink O olink i),
    (kindOf_external_iff_GSF (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).2 (Equiv.apply_symm_apply _ _)⟩
  face_torusSeam f c b h := by
    have hf := (kindOf_torusSeam_iff_GSF (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).1 h
    refine ⟨?_, ?_⟩
    · rw [hf]
      refine (catImage_tEntry_GSF Rw V vlink c b).trans ?_
      have h1 := (tSeam_spec_GSF Rw N hN (Rw.torusEquiv_GSF c)).2.1
      have h2 := (tSeam_spec_GSF Rw N hN (Rw.torusEquiv_GSF c)).2.2.1
      change _ = range fun t => (tSeam_GSF Rw N hN (Rw.torusEquiv_GSF c)).collar (t, 0)
      simp only [h1]
      exact h2.symm
    · change some (sideVertex_GSF Rw V vlink _ b) = some (catEquiv_GSF V f).1
      rw [hf]
      rfl
  torusSeam_face c b k hk := by
    refine ⟨(catEquiv_GSF V).symm (tEntry_GSF Rw V vlink c b), ?_,
      (kindOf_torusSeam_iff_GSF (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).2 (Equiv.apply_symm_apply _ _)⟩
    rw [Equiv.apply_symm_apply]
    exact Option.some_injective _ hk
  face_sphereSeam f c b h := by
    have hf := (kindOf_sphereSeam_iff_GSF (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).1 h
    refine ⟨?_, ?_⟩
    · rw [hf]
      refine (catImage_sEntry_GSF Rw V vlink c b).trans ?_
      have h1 := (sSeam_spec_GSF Rw N hN (Rw.sphereEquiv_GSF c)).2.1
      have h2 := (sSeam_spec_GSF Rw N hN (Rw.sphereEquiv_GSF c)).2.2.1
      change _ = range fun z => (sSeam_GSF Rw N hN (Rw.sphereEquiv_GSF c)).collar (z, 0)
      simp only [h1]
      exact h2.symm
    · change sideVertex_GSF Rw V vlink _ b = (catEquiv_GSF V f).1
      rw [hf]
      rfl
  sphereSeam_face c b := ⟨(catEquiv_GSF V).symm (sEntry_GSF Rw V vlink c b),
    by
      rw [Equiv.apply_symm_apply]
      rfl,
    (kindOf_sphereSeam_iff_GSF (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).2 (Equiv.apply_symm_apply _ _)⟩

theorem exists_sSideParam_GSF (c : Fin Rw.sphereCount_GSF) (b : Bool) :
    ∃ ψ : ClosureSphere.{u} →
        (V.vertex (sideVertex_GSF Rw V vlink (Rw.sphereEquiv_GSF c).1 b)).piece.Piece,
      IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ ψ ∧ range ψ = (sideFace_GSF Rw V vlink _ b).1 ∧
        ∀ z, (V.vertex (sideVertex_GSF Rw V vlink (Rw.sphereEquiv_GSF c).1 b)).piece.map (ψ z) =
          (sSeam_GSF Rw N hN (Rw.sphereEquiv_GSF c)).collar (z, 0) := by
  have hs := sSeam_spec_GSF Rw N hN (Rw.sphereEquiv_GSF c)
  obtain ⟨ψ, h1, h2, h3⟩ := exists_sideParam_GSF _ (sideFace_GSF Rw V vlink _ b) hs.1
    (hs.2.2.1.trans (sideFace_image_GSF Rw V vlink _ b).symm)
    (hs.2.2.1 ▸ Rw.sharedSet_subset_interior_GSF _)
  exact ⟨ψ, h1, h2, fun z => (h3 z).trans (hs.2.1 z).symm⟩

theorem exists_tSideParam_GSF (c : Fin Rw.torusCount_GSF) (b : Bool) :
    ∃ ψ : Torus → (V.vertex (sideVertex_GSF Rw V vlink (Rw.torusEquiv_GSF c).1 b)).piece.Piece,
      IsSmoothEmbedding torusModel (𝓡∂ 3) ∞ ψ ∧ range ψ = (sideFace_GSF Rw V vlink _ b).1 ∧
        ∀ t, (V.vertex (sideVertex_GSF Rw V vlink (Rw.torusEquiv_GSF c).1 b)).piece.map (ψ t) =
          (tSeam_GSF Rw N hN (Rw.torusEquiv_GSF c)).collar (t, 0) := by
  have hs := tSeam_spec_GSF Rw N hN (Rw.torusEquiv_GSF c)
  obtain ⟨ψ, h1, h2, h3⟩ := exists_sideParam_torus_GSF _ (sideFace_GSF Rw V vlink _ b) hs.1
    (hs.2.2.1.trans (sideFace_image_GSF Rw V vlink _ b).symm)
    (hs.2.2.1 ▸ Rw.sharedSet_subset_interior_GSF _)
  exact ⟨ψ, h1, h2, fun t => (h3 t).trans (hs.2.1 t).symm⟩

def seamFacesLink_GSF (circ : CircleRegion W) :
    SeamFacesLink Rw V vlink O (seamLayer_GSF Rw V vlink N hN circ)
      (faceLayer_GSF Rw V vlink O olink N hN circ) N where
  sphereEquiv := Rw.sphereEquiv_GSF
  torusEquiv := Rw.torusEquiv_GSF
  sphere_slim c := by
    have hs := sSeam_spec_GSF Rw N hN (Rw.sphereEquiv_GSF c)
    change (range fun z => (sSeam_GSF Rw N hN (Rw.sphereEquiv_GSF c)).collar (z, 0)) = _
    simp only [hs.2.1]
    exact hs.2.2.1
  sphere_neighbour c := by
    have hs := sSeam_spec_GSF Rw N hN (Rw.sphereEquiv_GSF c)
    change (range fun z => (sSeam_GSF Rw N hN (Rw.sphereEquiv_GSF c)).collar (z, 0)) = _
    simp only [hs.2.1]
    exact hs.2.2.1.trans (Rw.sharedSet_eq_neighbourSet_GSAFE _)
  sphere_owner c := ⟨false, Equiv.apply_symm_apply _ _, Equiv.apply_symm_apply _ _⟩
  sphereSideFace c b := sideFace_GSF Rw V vlink _ b
  sphereSideParam c b := Classical.choose (exists_sSideParam_GSF Rw V vlink N hN c b)
  sphereSideParam_embedding c b :=
    (Classical.choose_spec (exists_sSideParam_GSF Rw V vlink N hN c b)).1
  sphereSideParam_range c b :=
    (Classical.choose_spec (exists_sSideParam_GSF Rw V vlink N hN c b)).2.1
  sphereSide_map c b := (Classical.choose_spec (exists_sSideParam_GSF Rw V vlink N hN c b)).2.2
  sphere_closure c := (sSeam_spec_GSF Rw N hN (Rw.sphereEquiv_GSF c)).2.2.2.2.2
  torusOwner c b := sideVertex_GSF Rw V vlink (Rw.torusEquiv_GSF c).1 b
  torusSide_eq c b := rfl
  torus_slim c := by
    have hs := tSeam_spec_GSF Rw N hN (Rw.torusEquiv_GSF c)
    change (range fun t => (tSeam_GSF Rw N hN (Rw.torusEquiv_GSF c)).collar (t, 0)) = _
    simp only [hs.2.1]
    exact hs.2.2.1
  torus_neighbour c := by
    have hs := tSeam_spec_GSF Rw N hN (Rw.torusEquiv_GSF c)
    change (range fun t => (tSeam_GSF Rw N hN (Rw.torusEquiv_GSF c)).collar (t, 0)) = _
    simp only [hs.2.1]
    exact hs.2.2.1.trans (Rw.sharedSet_eq_neighbourSet_GSAFE _)
  torus_owner c := ⟨false, Equiv.apply_symm_apply _ _, Equiv.apply_symm_apply _ _⟩
  torusSideFace c b := sideFace_GSF Rw V vlink _ b
  torusSideParam c b := Classical.choose (exists_tSideParam_GSF Rw V vlink N hN c b)
  torusSideParam_embedding c b :=
    (Classical.choose_spec (exists_tSideParam_GSF Rw V vlink N hN c b)).1
  torusSideParam_range c b :=
    (Classical.choose_spec (exists_tSideParam_GSF Rw V vlink N hN c b)).2.1
  torusSide_map c b := (Classical.choose_spec (exists_tSideParam_GSF Rw V vlink N hN c b)).2.2
  torus_closure c := (tSeam_spec_GSF Rw N hN (Rw.torusEquiv_GSF c)).2.2.2.2.2
  externalSideFace i := externalFace_GSF Rw V vlink O olink i
  externalSideFace_image i := externalFace_image_GSF Rw V vlink O olink i
  faceEquiv := catEquiv_GSF V
  faceEquiv_owner _ := rfl
  face_image _ := rfl
  kind_sphere := kindOf_sphereSeam_iff_GSF (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)
  kind_torus := kindOf_torusSeam_iff_GSF (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)
  kind_external := kindOf_external_iff_GSF (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)

end Assembly

theorem exists_seams_faces_GSF (Rw : FC39RowsV2 W E)
    (V : VertexLayer W) (vlink : VertexModelLink Rw V)
    (circ : CircleRegion W)
    (O : PortLayer W E V) (olink : PortModelLink Rw vlink O)
    (N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier)
    (hN : SharedSafe Rw N) :
    ∃ S : SeamLayer W V circ,
    ∃ F : FaceLayer W E V S O,
      Nonempty (SeamFacesLink Rw V vlink O S F N) :=
  ⟨seamLayer_GSF Rw V vlink N hN circ, faceLayer_GSF Rw V vlink O olink N hN circ,
    ⟨seamFacesLink_GSF Rw V vlink O olink N hN circ⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FC39P0
