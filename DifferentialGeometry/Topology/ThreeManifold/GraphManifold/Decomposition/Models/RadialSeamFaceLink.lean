module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialFaceLayer
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Adapted
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialPreparedRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SublevelPieces
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereRecSides

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
section
attribute [local instance] Classical.propDecidable

theorem radial_cusp_faces_ne : cuspModelFace false ≠ cuspModelFace true := by
  intro he
  have hv : range (cuspEnd false) = range (cuspEnd true) := congrArg Subtype.val he
  have hp : cuspEnd false (1, 1) ∈ range (cuspEnd true) := hv ▸ mem_range_self (1, 1)
  rw [cuspEnd_range true] at hp
  change cliffordHeight (cuspEnd false (1, 1)).val = -(1 / 4 : ℝ) at hp
  have hh := cuspEnd_height false (1, 1)
  change cliffordHeight (cuspEnd false (1, 1)).val = 0 at hh
  linarith

theorem radial_slim_faces_ne : RadialTorusSlimCores.slimModelFace false ≠ RadialTorusSlimCores.slimModelFace true := by
  intro he
  have hv : range (RadialTorusSlimCores.slimEnd false) = range (RadialTorusSlimCores.slimEnd true) := congrArg Subtype.val he
  have hp : RadialTorusSlimCores.slimEnd false (1, 1) ∈ range (RadialTorusSlimCores.slimEnd true) := hv ▸ mem_range_self (1, 1)
  rw [RadialTorusSlimCores.slimEnd_range true] at hp
  change cliffordHeight (RadialTorusSlimCores.slimEnd false (1, 1)).val = -(1 / 2 : ℝ) at hp
  have hh := RadialTorusSlimCores.slimEnd_height false (1, 1)
  change cliffordHeight (RadialTorusSlimCores.slimEnd false (1, 1)).val = -(1 / 4 : ℝ) at hh
  linarith

def radialCuspModelEquiv : Bool ≃ ModelBoundaryFace RadialTorusCusp.cuspPiece where
  toFun := cuspModelFace
  invFun F := if F = cuspModelFace false then false else true
  left_inv b := by
    cases b
    · simp
    · simp [Ne.symm radial_cusp_faces_ne]
  right_inv F := by
    rcases cuspModelFace_cases F with h | h
    · subst F
      simp
    · subst F
      simp [Ne.symm radial_cusp_faces_ne]

def radialSlimModelEquiv : Bool ≃ ModelBoundaryFace RadialTorusSlim.slimPiece where
  toFun := RadialTorusSlimCores.slimModelFace
  invFun F := if F = RadialTorusSlimCores.slimModelFace false then false else true
  left_inv b := by
    cases b
    · simp
    · simp [Ne.symm radial_slim_faces_ne]
  right_inv F := by
    rcases RadialTorusSlimCores.slimModelFace_cases F with h | h
    · subst F
      simp
    · subst F
      simp [Ne.symm radial_slim_faces_ne]

def radialFacePair : Fin 4 ≃ (Fin 2 × Bool) where
  toFun f := if f = 0 then (0, false) else if f = 1 then (0, true) else
    if f = 2 then (1, false) else (1, true)
  invFun q := if q.1 = 0 then (if q.2 then 1 else 0) else (if q.2 then 3 else 2)
  left_inv f := by fin_cases f <;> rfl
  right_inv q := by rcases q with ⟨v, b⟩; fin_cases v <;> cases b <;> rfl

def radialModelFacePair : (Fin 2 × Bool) ≃
    (Σ v : Fin 2, ModelBoundaryFace (radialVertices.vertex v).piece) where
  toFun q := by
    rcases q with ⟨v, b⟩
    by_cases hv : v = 0
    · subst v
      exact ⟨(0 : Fin 2), radialCuspModelEquiv b⟩
    · have h1 : v = 1 := by omega
      subst v
      exact ⟨(1 : Fin 2), radialSlimModelEquiv b⟩
  invFun q := by
    rcases q with ⟨v, F⟩
    by_cases hv : v = 0
    · subst v
      exact ((0 : Fin 2), radialCuspModelEquiv.symm F)
    · have h1 : v = 1 := by omega
      subst v
      exact ((1 : Fin 2), radialSlimModelEquiv.symm F)
  left_inv q := by
    rcases q with ⟨v, b⟩
    fin_cases v
    · change ((0 : Fin 2), radialCuspModelEquiv.symm (radialCuspModelEquiv b)) = (0, b)
      rw [radialCuspModelEquiv.symm_apply_apply]
    · change ((1 : Fin 2), radialSlimModelEquiv.symm (radialSlimModelEquiv b)) = (1, b)
      rw [radialSlimModelEquiv.symm_apply_apply]
  right_inv q := by
    rcases q with ⟨v, F⟩
    fin_cases v
    · change @Sigma.mk (Fin 2) (fun v => ModelBoundaryFace (radialVertices.vertex v).piece)
        0 (radialCuspModelEquiv (radialCuspModelEquiv.symm F)) =
        @Sigma.mk (Fin 2) (fun v => ModelBoundaryFace (radialVertices.vertex v).piece) 0 F
      have he := radialCuspModelEquiv.apply_symm_apply (show ModelBoundaryFace RadialTorusCusp.cuspPiece from F)
      exact congrArg (fun m : ModelBoundaryFace RadialTorusCusp.cuspPiece =>
        @Sigma.mk (Fin 2) (fun v => ModelBoundaryFace (radialVertices.vertex v).piece) 0 m) he
    · change @Sigma.mk (Fin 2) (fun v => ModelBoundaryFace (radialVertices.vertex v).piece)
        1 (radialSlimModelEquiv (radialSlimModelEquiv.symm F)) =
        @Sigma.mk (Fin 2) (fun v => ModelBoundaryFace (radialVertices.vertex v).piece) 1 F
      have he := radialSlimModelEquiv.apply_symm_apply (show ModelBoundaryFace RadialTorusSlim.slimPiece from F)
      exact congrArg (fun m : ModelBoundaryFace RadialTorusSlim.slimPiece =>
        @Sigma.mk (Fin 2) (fun v => ModelBoundaryFace (radialVertices.vertex v).piece) 1 m) he

def radialFaceIndex : Fin 4 ≃
    (Σ v : Fin 2, ModelBoundaryFace (radialVertices.vertex v).piece) :=
  radialFacePair.trans radialModelFacePair

theorem radialFaceIndex_owner (f : Fin 4) : (radialFaceIndex f).1 = radialFaceOwner f := by
  fin_cases f <;> rfl

theorem radialCusp_model_image (b : Bool) : RadialTorusCusp.cuspPiece.map '' (cuspModelFace b).val =
    {p | height p = if b then -(1 / 4 : ℝ) else 0} := by
  change RadialTorusCusp.cuspToCarrier '' range (cuspEnd b) = _
  rw [← range_comp]
  exact RadialTorusCores.cuspEnd_map_range b

theorem radialSlim_model_image (b : Bool) : RadialTorusSlim.slimPiece.map '' (RadialTorusSlimCores.slimModelFace b).val =
    {p | height p = if b then -(1 / 2 : ℝ) else -(1 / 4 : ℝ)} := by
  change RadialTorusSlim.slimToCarrier '' range (RadialTorusSlimCores.slimEnd b) = _
  rw [← range_comp]
  exact RadialTorusSlimCores.slimEnd_map_range b

theorem radialFaceIndex_image (f : Fin 4) : radialFaceSet f =
    (radialVertices.vertex (radialFaceIndex f).1).piece.map '' (radialFaceIndex f).2.val := by
  fin_cases f
  · exact (radialCusp_model_image false).symm
  · exact (radialCusp_model_image true).symm
  · exact (radialSlim_model_image false).symm
  · exact (radialSlim_model_image true).symm

end

def radialSharedFace : radialRows.SharedFace := ⟨radialSharedEnd, by trivial⟩

theorem radial_shared_shape (σ : radialRows.SharedFace) : radialRows.sharedShape σ = .torus :=
  rfl

instance radialSharedSphereEmpty :
    IsEmpty {σ : radialRows.SharedFace // radialRows.sharedShape σ = .sphere} := by
  refine ⟨fun σ => ?_⟩
  have h := (radial_shared_shape σ.val).symm.trans σ.property
  cases h

def radialTorusSharedEquiv : Fin 1 ≃
    {σ : radialRows.SharedFace // radialRows.sharedShape σ = .torus} where
  toFun _ := ⟨radialSharedFace, rfl⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subtype.ext (radial_shared_indices_unique _ _)

def radialTorusFace (b : Bool) : ModelBoundaryFace (radialVertices.vertex
    (sideCopy b)).piece := by
  cases b
  · exact cuspModelFace true
  · exact RadialTorusSlimCores.slimModelFace false

def radialTorusParam (b : Bool) : Torus →
    (radialVertices.vertex (sideCopy b)).piece.Piece := by
  cases b
  · exact radialCuspSideParam
  · exact radialSlimSideParam

def radialSeamFaceLink : SeamFacesLink radialRows radialVertices radialVertexLink radialPorts
    radialSeams radialFaces radialSafe.shared where
  sphereEquiv := by
    change Fin 0 ≃ {σ : radialRows.SharedFace // radialRows.sharedShape σ = .sphere}
    exact Equiv.equivOfIsEmpty _ _
  torusEquiv := radialTorusSharedEquiv
  sphere_slim c := Fin.elim0 c
  sphere_neighbour c := Fin.elim0 c
  sphere_owner c := Fin.elim0 c
  sphereSideFace c := Fin.elim0 c
  sphereSideParam c := Fin.elim0 c
  sphereSideParam_embedding c := Fin.elim0 c
  sphereSideParam_range c := Fin.elim0 c
  sphereSide_map c := Fin.elim0 c
  sphere_closure c := Fin.elim0 c
  torusOwner _ b := sideCopy b
  torusSide_eq _ _ := rfl
  torus_slim c := radialSharedCollar_zero.trans (radial_shared_level _).symm
  torus_neighbour c := by
    change range (fun t : Torus => radialSharedCollar (t, 0)) =
      RadialTorusCusp.cuspPiece.map '' (cuspModelFace true).val
    exact radialSharedCollar_zero.trans (radialCusp_model_image true).symm
  torus_owner c := ⟨true, rfl, rfl⟩
  torusSideFace _ b := radialTorusFace b
  torusSideParam _ b := radialTorusParam b
  torusSideParam_embedding c b := by
    cases b
    · exact radialCuspSideParam_embedding
    · exact radialSlimSideParam_embedding
  torusSideParam_range c b := by
    cases b
    · exact radialCuspSideParam_range
    · exact radialSlimSideParam_range
  torusSide_map c b t := by
    cases b
    · exact radialCuspSideParam_map t
    · exact radialSlimSideParam_map t
  torus_closure c := radialSharedCollar_closure_safe
  externalSideFace _ := cuspModelFace false
  externalSideFace_image i := by
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    exact (radialCusp_model_image false).trans radial_external_range.symm
  faceEquiv := radialFaceIndex
  faceEquiv_owner := radialFaceIndex_owner
  face_image := radialFaceIndex_image
  kind_sphere {f c b} := Fin.elim0 c
  kind_torus {f c b} := by
    have hc : c = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance c 0
    subst c
    cases b
    · change radialFaceKind f = .torusSeam (0 : Fin 1) false ↔
        radialFaceIndex f = radialFaceIndex (1 : Fin 4)
      constructor
      · intro hk
        fin_cases f
        · cases hk
        · rfl
        · cases hk
        · cases hk
      · intro he
        have hf := radialFaceIndex.injective he
        subst f
        rfl
    · change radialFaceKind f = .torusSeam (0 : Fin 1) true ↔
        radialFaceIndex f = radialFaceIndex (2 : Fin 4)
      constructor
      · intro hk
        fin_cases f
        · cases hk
        · cases hk
        · rfl
        · cases hk
      · intro he
        have hf := radialFaceIndex.injective he
        subst f
        rfl
  kind_external {f i} := by
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    change radialFaceKind f = .external (0 : Fin 1) ↔
      radialFaceIndex f = radialFaceIndex (0 : Fin 4)
    constructor
    · intro hk
      fin_cases f
      · rfl
      · cases hk
      · cases hk
      · cases hk
    · intro he
      have hf := radialFaceIndex.injective he
      subst f
      rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
