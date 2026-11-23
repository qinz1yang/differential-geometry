module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFacesBoundary
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFacesDisjoint
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamCollar
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFacesBase
public import DifferentialGeometry.Topology.Manifold.EndSliceEmbedding
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TraceAtlas
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFacesParams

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

section Assembly

variable (Rw : Rows W E) (V : VertexLayer W) (vlink : VertexModelLink Rw V)
  (O : PortLayer W E V) (olink : PortModelLink Rw vlink O)
  (N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier) (hN : SharedSafe Rw N)

def sSeam (τ : Rw.SphereShared) : SphereSeam W :=
  Classical.choose (Rw.exists_sphereSeam N hN τ.1 τ.2)

def sParam (τ : Rw.SphereShared) : ClosureSphere.{u} → W.Carrier :=
  Classical.choose (Classical.choose_spec (Rw.exists_sphereSeam N hN τ.1 τ.2))

theorem sSeam_spec (τ : Rw.SphereShared) :
    IsSmoothEmbedding (𝓡 2) W.model ∞ (sParam Rw N hN τ) ∧
      (∀ z, (sSeam Rw N hN τ).collar (z, 0) = sParam Rw N hN τ z) ∧
      range (sParam Rw N hN τ) = Rw.sharedSet τ.1 ∧
      (∀ z s, s ≤ 0 → -1 < s → (sSeam Rw N hN τ).collar (z, s) ∈
        Rw.slim.rowSet (Rw.neighbourIndex (Rw.sharedNeighbour τ.1))) ∧
      (∀ z s, 0 ≤ s → s < 1 →
        (sSeam Rw N hN τ).collar (z, s) ∈ Rw.slim.rowSet (Rw.slimIndex τ.1)) ∧
      closure (sSeam Rw N hN τ).collar.target ⊆ (N τ.1 : Set W.Carrier) :=
  Classical.choose_spec (Classical.choose_spec (Rw.exists_sphereSeam N hN τ.1 τ.2))

def tSeam (τ : Rw.TorusShared) : TorusSeam W :=
  Classical.choose (Rw.exists_torusSeam N hN τ.1 τ.2)

def tParam (τ : Rw.TorusShared) : Torus → W.Carrier :=
  Classical.choose (Classical.choose_spec (Rw.exists_torusSeam N hN τ.1 τ.2))

theorem tSeam_spec (τ : Rw.TorusShared) :
    IsSmoothEmbedding torusModel W.model ∞ (tParam Rw N hN τ) ∧
      (∀ t, (tSeam Rw N hN τ).collar (t, 0) = tParam Rw N hN τ t) ∧
      range (tParam Rw N hN τ) = Rw.sharedSet τ.1 ∧
      (∀ t s, -1 < s → s ≤ 0 → (tSeam Rw N hN τ).collar (t, s) ∈
        Rw.slim.rowSet (Rw.neighbourIndex (Rw.sharedNeighbour τ.1))) ∧
      (∀ t s, 0 ≤ s → s < 1 →
        (tSeam Rw N hN τ).collar (t, s) ∈ Rw.slim.rowSet (Rw.slimIndex τ.1)) ∧
      closure (tSeam Rw N hN τ).collar.target ⊆ (N τ.1 : Set W.Carrier) :=
  Classical.choose_spec (Classical.choose_spec (Rw.exists_torusSeam N hN τ.1 τ.2))

theorem sphereSide_ne (c d : Fin Rw.sphereCount) (hcd : c ≠ d) :
    (Rw.sphereEquiv c).1 ≠ (Rw.sphereEquiv d).1 := fun h =>
  hcd ((Rw.sphereEquiv).injective (Subtype.ext h))

theorem torusSide_ne (c d : Fin Rw.torusCount) (hcd : c ≠ d) :
    (Rw.torusEquiv c).1 ≠ (Rw.torusEquiv d).1 := fun h =>
  hcd ((Rw.torusEquiv).injective (Subtype.ext h))

def seamLayer (circ : CircleRegion W) : SeamLayer W V circ where
  torusSeamCount := Rw.torusCount
  torusSeam c := tSeam Rw N hN (Rw.torusEquiv c)
  torusSide c b := some (sideVertex Rw V vlink (Rw.torusEquiv c).1 b)
  torusSide_neg c t s hs hs' := by
    change _ ∈ (V.vertex (sideVertex Rw V vlink (Rw.torusEquiv c).1 true)).image
    rw [image_sideVertex]
    exact (tSeam_spec Rw N hN _).2.2.2.1 t s hs hs'
  torusSide_pos c t s hs hs' := by
    change _ ∈ (V.vertex (sideVertex Rw V vlink (Rw.torusEquiv c).1 false)).image
    rw [image_sideVertex]
    exact (tSeam_spec Rw N hN _).2.2.2.2.1 t s hs hs'
  torusSeam_disjoint c d hcd :=
    (hN.closure_disjoint (torusSide_ne Rw c d hcd)).mono
      ((subset_closure.trans (tSeam_spec Rw N hN _).2.2.2.2.2).trans subset_closure)
      ((subset_closure.trans (tSeam_spec Rw N hN _).2.2.2.2.2).trans subset_closure)
  sphereSeamCount := Rw.sphereCount
  sphereSeam c := sSeam Rw N hN (Rw.sphereEquiv c)
  sphereSide c b := sideVertex Rw V vlink (Rw.sphereEquiv c).1 b
  sphereSide_neg c z s hs hs' := by
    rw [image_sideVertex]
    exact (sSeam_spec Rw N hN _).2.2.2.1 z s hs hs'
  sphereSide_pos c z s hs hs' := by
    rw [image_sideVertex]
    exact (sSeam_spec Rw N hN _).2.2.2.2.1 z s hs hs'
  sphereSeam_disjoint c d hcd :=
    (hN.closure_disjoint (sphereSide_ne Rw c d hcd)).mono
      ((subset_closure.trans (sSeam_spec Rw N hN _).2.2.2.2.2).trans subset_closure)
      ((subset_closure.trans (sSeam_spec Rw N hN _).2.2.2.2.2).trans subset_closure)
  sphere_torus_seam_disjoint c d :=
    (hN.closure_disjoint (Rw.sphereShared_ne_torusShared _ _)).mono
      ((subset_closure.trans (sSeam_spec Rw N hN _).2.2.2.2.2).trans subset_closure)
      ((subset_closure.trans (tSeam_spec Rw N hN _).2.2.2.2.2).trans subset_closure)

def faceLayer (circ : CircleRegion W) :
    FaceLayer W E V (seamLayer Rw V vlink N hN circ) O where
  faceCount := Nat.card (Catalogue V)
  face f := catImage (catEquiv V f)
  faceOwner f := (catEquiv V f).1
  faceModel f := catModel (catEquiv V f)
  face_exhausted k := catalogue_exhausted (catEquiv V) k
  faceKind f := kindOf Rw V vlink O olink (catEquiv V f)
  face_disjoint f f' hne hs ht := by
    refine catImage_disjoint Rw V vlink (fun h => hne ((catEquiv V).injective h))
      (fun c b hcb => hs c b ⟨?_, ?_⟩) (fun c b hcb => ht c b ⟨?_, ?_⟩)
    · exact (kindOf_sphereSeam_iff (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).2 hcb.1
    · exact (kindOf_sphereSeam_iff (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).2 hcb.2
    · exact (kindOf_torusSeam_iff (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).2 hcb.1
    · exact (kindOf_torusSeam_iff (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).2 hcb.2
  face_external f i h := by
    have hf := (kindOf_external_iff (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).1 h
    refine ⟨?_, ?_⟩
    · rw [hf]
      exact catImage_xEntry Rw V vlink O olink i
    · rw [hf]
      rfl
  external_face i := ⟨(catEquiv V).symm (xEntry Rw V vlink O olink i),
    (kindOf_external_iff (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).2 (Equiv.apply_symm_apply _ _)⟩
  face_torusSeam f c b h := by
    have hf := (kindOf_torusSeam_iff (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).1 h
    refine ⟨?_, ?_⟩
    · rw [hf]
      refine (catImage_tEntry Rw V vlink c b).trans ?_
      have h1 := (tSeam_spec Rw N hN (Rw.torusEquiv c)).2.1
      have h2 := (tSeam_spec Rw N hN (Rw.torusEquiv c)).2.2.1
      change _ = range fun t => (tSeam Rw N hN (Rw.torusEquiv c)).collar (t, 0)
      simp only [h1]
      exact h2.symm
    · change some (sideVertex Rw V vlink _ b) = some (catEquiv V f).1
      rw [hf]
      rfl
  torusSeam_face c b k hk := by
    refine ⟨(catEquiv V).symm (tEntry Rw V vlink c b), ?_,
      (kindOf_torusSeam_iff (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).2 (Equiv.apply_symm_apply _ _)⟩
    rw [Equiv.apply_symm_apply]
    exact Option.some_injective _ hk
  face_sphereSeam f c b h := by
    have hf := (kindOf_sphereSeam_iff (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).1 h
    refine ⟨?_, ?_⟩
    · rw [hf]
      refine (catImage_sEntry Rw V vlink c b).trans ?_
      have h1 := (sSeam_spec Rw N hN (Rw.sphereEquiv c)).2.1
      have h2 := (sSeam_spec Rw N hN (Rw.sphereEquiv c)).2.2.1
      change _ = range fun z => (sSeam Rw N hN (Rw.sphereEquiv c)).collar (z, 0)
      simp only [h1]
      exact h2.symm
    · change sideVertex Rw V vlink _ b = (catEquiv V f).1
      rw [hf]
      rfl
  sphereSeam_face c b := ⟨(catEquiv V).symm (sEntry Rw V vlink c b),
    by
      rw [Equiv.apply_symm_apply]
      rfl,
    (kindOf_sphereSeam_iff (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)).2 (Equiv.apply_symm_apply _ _)⟩

theorem exists_sSideParam (c : Fin Rw.sphereCount) (b : Bool) :
    ∃ ψ : ClosureSphere.{u} →
        (V.vertex (sideVertex Rw V vlink (Rw.sphereEquiv c).1 b)).piece.Piece,
      IsSmoothEmbedding (𝓡 2) (𝓡∂ 3) ∞ ψ ∧ range ψ = (sideFace Rw V vlink _ b).1 ∧
        ∀ z, (V.vertex (sideVertex Rw V vlink (Rw.sphereEquiv c).1 b)).piece.map (ψ z) =
          (sSeam Rw N hN (Rw.sphereEquiv c)).collar (z, 0) := by
  have hs := sSeam_spec Rw N hN (Rw.sphereEquiv c)
  obtain ⟨ψ, h1, h2, h3⟩ := DifferentialGeometry.Topology.Manifold.exists_smoothEmbedding_factor_of_range_eq _ (sideFace Rw V vlink _ b) hs.1
    (hs.2.2.1.trans (sideFace_image Rw V vlink _ b).symm)
    (hs.2.2.1 ▸ Rw.sharedSet_subset_interior _)
  exact ⟨ψ, h1, h2, fun z => (h3 z).trans (hs.2.1 z).symm⟩

theorem exists_tSideParam (c : Fin Rw.torusCount) (b : Bool) :
    ∃ ψ : Torus → (V.vertex (sideVertex Rw V vlink (Rw.torusEquiv c).1 b)).piece.Piece,
      IsSmoothEmbedding torusModel (𝓡∂ 3) ∞ ψ ∧ range ψ = (sideFace Rw V vlink _ b).1 ∧
        ∀ t, (V.vertex (sideVertex Rw V vlink (Rw.torusEquiv c).1 b)).piece.map (ψ t) =
          (tSeam Rw N hN (Rw.torusEquiv c)).collar (t, 0) := by
  have hs := tSeam_spec Rw N hN (Rw.torusEquiv c)
  obtain ⟨ψ, h1, h2, h3⟩ := exists_sideParam_torus _ (sideFace Rw V vlink _ b) hs.1
    (hs.2.2.1.trans (sideFace_image Rw V vlink _ b).symm)
    (hs.2.2.1 ▸ Rw.sharedSet_subset_interior _)
  exact ⟨ψ, h1, h2, fun t => (h3 t).trans (hs.2.1 t).symm⟩

def seamFacesLink (circ : CircleRegion W) :
    SeamFacesLink Rw V vlink O (seamLayer Rw V vlink N hN circ)
      (faceLayer Rw V vlink O olink N hN circ) N where
  sphereEquiv := Rw.sphereEquiv
  torusEquiv := Rw.torusEquiv
  sphere_slim c := by
    have hs := sSeam_spec Rw N hN (Rw.sphereEquiv c)
    change (range fun z => (sSeam Rw N hN (Rw.sphereEquiv c)).collar (z, 0)) = _
    simp only [hs.2.1]
    exact hs.2.2.1
  sphere_neighbour c := by
    have hs := sSeam_spec Rw N hN (Rw.sphereEquiv c)
    change (range fun z => (sSeam Rw N hN (Rw.sphereEquiv c)).collar (z, 0)) = _
    simp only [hs.2.1]
    exact hs.2.2.1.trans (Rw.sharedSet_eq_neighbourSet _)
  sphere_owner c := ⟨false, Equiv.apply_symm_apply _ _, Equiv.apply_symm_apply _ _⟩
  sphereSideFace c b := sideFace Rw V vlink _ b
  sphereSideParam c b := Classical.choose (exists_sSideParam Rw V vlink N hN c b)
  sphereSideParam_embedding c b :=
    (Classical.choose_spec (exists_sSideParam Rw V vlink N hN c b)).1
  sphereSideParam_range c b :=
    (Classical.choose_spec (exists_sSideParam Rw V vlink N hN c b)).2.1
  sphereSide_map c b := (Classical.choose_spec (exists_sSideParam Rw V vlink N hN c b)).2.2
  sphere_closure c := (sSeam_spec Rw N hN (Rw.sphereEquiv c)).2.2.2.2.2
  torusOwner c b := sideVertex Rw V vlink (Rw.torusEquiv c).1 b
  torusSide_eq c b := rfl
  torus_slim c := by
    have hs := tSeam_spec Rw N hN (Rw.torusEquiv c)
    change (range fun t => (tSeam Rw N hN (Rw.torusEquiv c)).collar (t, 0)) = _
    simp only [hs.2.1]
    exact hs.2.2.1
  torus_neighbour c := by
    have hs := tSeam_spec Rw N hN (Rw.torusEquiv c)
    change (range fun t => (tSeam Rw N hN (Rw.torusEquiv c)).collar (t, 0)) = _
    simp only [hs.2.1]
    exact hs.2.2.1.trans (Rw.sharedSet_eq_neighbourSet _)
  torus_owner c := ⟨false, Equiv.apply_symm_apply _ _, Equiv.apply_symm_apply _ _⟩
  torusSideFace c b := sideFace Rw V vlink _ b
  torusSideParam c b := Classical.choose (exists_tSideParam Rw V vlink N hN c b)
  torusSideParam_embedding c b :=
    (Classical.choose_spec (exists_tSideParam Rw V vlink N hN c b)).1
  torusSideParam_range c b :=
    (Classical.choose_spec (exists_tSideParam Rw V vlink N hN c b)).2.1
  torusSide_map c b := (Classical.choose_spec (exists_tSideParam Rw V vlink N hN c b)).2.2
  torus_closure c := (tSeam_spec Rw N hN (Rw.torusEquiv c)).2.2.2.2.2
  externalSideFace i := externalFace Rw V vlink O olink i
  externalSideFace_image i := externalFace_image Rw V vlink O olink i
  faceEquiv := catEquiv V
  faceEquiv_owner _ := rfl
  face_image _ := rfl
  kind_sphere := kindOf_sphereSeam_iff (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)
  kind_torus := kindOf_torusSeam_iff (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)
  kind_external := kindOf_external_iff (Rw := Rw) (V := V) (vlink := vlink) (O := O) (olink := olink)

end Assembly

theorem exists_seams_faces (Rw : Rows W E)
    (V : VertexLayer W) (vlink : VertexModelLink Rw V)
    (circ : CircleRegion W)
    (O : PortLayer W E V) (olink : PortModelLink Rw vlink O)
    (N : Rw.SharedFace → TopologicalSpace.Opens W.Carrier)
    (hN : SharedSafe Rw N) :
    ∃ S : SeamLayer W V circ,
    ∃ F : FaceLayer W E V S O,
      Nonempty (SeamFacesLink Rw V vlink O S F N) :=
  ⟨seamLayer Rw V vlink N hN circ, faceLayer Rw V vlink O olink N hN circ,
    ⟨seamFacesLink Rw V vlink O olink N hN circ⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
