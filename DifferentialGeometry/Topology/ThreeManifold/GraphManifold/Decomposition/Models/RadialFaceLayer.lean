module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFacesParams
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialVertexSeams
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
local instance radialFaceModelsCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance
local instance radialFaceModels_carrier_isManifold : IsManifold (𝓡∂ 3) ∞ carrier.Carrier := by
  change IsManifold (𝓡∂ 3) ∞ solidTorusSet.{0}
  exact inferInstance

theorem radialCuspEndCarrier_embedding (b : Bool) :
    Topology.IsEmbedding (fun t => RadialTorusCusp.cuspToCarrier (cuspEnd b t)) := by
  have hi : Injective (cuspEnd b) := by
    intro t u h
    exact congrArg Prod.fst (RadialTorusCusp.cuspProduct.injective h)
  exact ((RadialTorusCusp.cuspToCarrier_smooth.continuous.comp (cuspEnd_continuous b)).isClosedEmbedding
    (RadialTorusCusp.cuspToCarrier_injective.comp hi)).isEmbedding

def radialCuspFaceHomeo (b : Bool) :
    {p : carrier.Carrier | height p = if b then -(1 / 4 : ℝ) else 0} ≃ₜ Torus :=
  ((radialCuspEndCarrier_embedding b).toHomeomorph.trans
    (Homeomorph.setCongr (RadialTorusCores.cuspEnd_map_range b))).symm

theorem radialSlimEndCarrier_embedding (b : Bool) :
    Topology.IsEmbedding (fun t => RadialTorusSlim.slimToCarrier (RadialTorusSlimCores.slimEnd b t)) := by
  have hi : Injective (RadialTorusSlimCores.slimEnd b) := by
    intro t u h
    exact congrArg Prod.fst (RadialTorusSlim.slimProduct.injective h)
  have hc : Continuous (RadialTorusSlimCores.slimEnd b) :=
    RadialTorusSlim.slimProduct.continuous.comp (continuous_id.prodMk continuous_const)
  exact ((RadialTorusSlim.slimToCarrier_smooth.continuous.comp hc).isClosedEmbedding
    (RadialTorusSlim.slimToCarrier_injective.comp hi)).isEmbedding

def radialSlimFaceHomeo (b : Bool) :
    {p : carrier.Carrier | height p = if b then -(1 / 2 : ℝ) else -(1 / 4 : ℝ)} ≃ₜ Torus :=
  ((radialSlimEndCarrier_embedding b).toHomeomorph.trans
    (Homeomorph.setCongr (RadialTorusSlimCores.slimEnd_map_range b))).symm

theorem radialSharedParam_source (t : Torus) : (t, (0 : ℝ)) ∈ radialSharedCollar.source := by
  rw [radialSharedCollar_source]
  constructor <;> norm_num

theorem radialSharedParam_smooth : ContMDiff torusModel carrier.model ∞
    (fun t : Torus => radialSharedCollar (t, 0)) := by
  intro t
  exact (radialSharedCollar.contMDiffOn_toFun.contMDiffAt
    (radialSharedCollar.open_source.mem_nhds (radialSharedParam_source t))).comp t
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt

theorem radialSharedParam_embedding : IsSmoothEmbedding torusModel carrier.model ∞
    (fun t : Torus => radialSharedCollar (t, 0)) := by
  have hi : Injective (fun t : Torus => radialSharedCollar (t, 0)) := by
    intro t u h
    exact congrArg Prod.fst (radialSharedCollar.injOn (radialSharedParam_source t)
      (radialSharedParam_source u) h)
  have he := (radialSharedParam_smooth.continuous.isClosedEmbedding hi).isEmbedding
  have hincl : IsSmoothEmbedding torusModel signedCollarModel ∞
      (fun t : Torus => (t, (0 : ℝ))) := Manifold.isSmoothEmbedding_prodMk_const _
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_of_injective_mfderiv_of_interior (by simp) radialSharedParam_smooth he
  · intro t
    change Injective (mfderiv torusModel (𝓡∂ 3)
      (fun t : Torus => radialSharedCollar (t, 0)) t)
    have hloc := radialSharedCollar.isLocalDiffeomorphAt signedCollarModel (𝓡∂ 3) ∞
      (radialSharedParam_source t)
    have ho : Injective (mfderiv signedCollarModel (𝓡∂ 3) radialSharedCollar (t, 0)) := by
      change Injective (hloc.mfderivToContinuousLinearEquiv (by simp))
      exact (hloc.mfderivToContinuousLinearEquiv (by simp)).injective
    have hm : MDifferentiableAt signedCollarModel (𝓡∂ 3) radialSharedCollar (t, 0) :=
      (radialSharedCollar.contMDiffOn_toFun.contMDiffAt
        (radialSharedCollar.open_source.mem_nhds (radialSharedParam_source t))).mdifferentiableAt
          (by simp)
    have hc := mfderiv_comp t hm (hincl.contMDiff.mdifferentiableAt (by simp))
    exact hc.symm ▸ ho.comp (hincl.isImmersion.mfderiv_injective (by simp) t)
  · intro t
    exact radialSharedCollar_interior (radialSharedCollar.map_source (radialSharedParam_source t))

theorem radialCusp_boundary_height : (radialVertices.vertex (0 : Fin 2)).boundaryImage =
    {p | height p = (0 : ℝ)} ∪ {p | height p = -(1 / 4 : ℝ)} := by
  change RadialTorusCusp.cuspToCarrier '' (𝓡∂ 3).boundary RadialTorusCusp.cuspSet = _
  rw [cusp_boundary_eq_ends, image_union, ← range_comp, ← range_comp]
  change range (fun t => RadialTorusCusp.cuspToCarrier (cuspEnd false t)) ∪
    range (fun t => RadialTorusCusp.cuspToCarrier (cuspEnd true t)) = _
  exact congrArg₂ (fun A B : Set carrier.Carrier => A ∪ B)
    (RadialTorusCores.cuspEnd_map_range false) (RadialTorusCores.cuspEnd_map_range true)

theorem radialSlim_boundary_height : (radialVertices.vertex (1 : Fin 2)).boundaryImage =
    {p | height p = -(1 / 4 : ℝ)} ∪ {p | height p = -(1 / 2 : ℝ)} := by
  have hb : (𝓡∂ 3).boundary RadialTorusSlim.slimSet = range (RadialTorusSlimCores.slimEnd false) ∪ range (RadialTorusSlimCores.slimEnd true) := by
    rw [RadialTorusSlimCores.slimEnd_range false, RadialTorusSlimCores.slimEnd_range true]
    ext p
    change (𝓡∂ 3).IsBoundaryPoint p ↔ cliffordHeight p.val = -(1 / 4 : ℝ) ∨
      cliffordHeight p.val = -(1 / 2 : ℝ)
    exact RadialTorusSlimCores.slim_boundary_iff.trans or_comm
  change RadialTorusSlim.slimToCarrier '' (𝓡∂ 3).boundary RadialTorusSlim.slimSet = _
  rw [hb, image_union, ← range_comp, ← range_comp]
  change range (fun t => RadialTorusSlim.slimToCarrier (RadialTorusSlimCores.slimEnd false t)) ∪
    range (fun t => RadialTorusSlim.slimToCarrier (RadialTorusSlimCores.slimEnd true t)) = _
  exact congrArg₂ (fun A B : Set carrier.Carrier => A ∪ B)
    (RadialTorusSlimCores.slimEnd_map_range false) (RadialTorusSlimCores.slimEnd_map_range true)

theorem radialCuspSideData : ∃ ψ : Torus → RadialTorusCusp.cuspSet,
    IsSmoothEmbedding torusModel (𝓡∂ 3) ∞ ψ ∧ range ψ = (cuspModelFace true).val ∧
      ∀ t, RadialTorusCusp.cuspToCarrier (ψ t) = radialSharedCollar (t, 0) := by
  apply exists_sideParam_torus RadialTorusCusp.cuspPiece (cuspModelFace true) radialSharedParam_embedding
  · change range (fun t : Torus => radialSharedCollar (t, 0)) =
      RadialTorusCusp.cuspToCarrier '' range (cuspEnd true)
    rw [← range_comp]
    have hc : range (fun t => RadialTorusCusp.cuspToCarrier (cuspEnd true t)) =
        {p | height p = -(1 / 4 : ℝ)} := RadialTorusCores.cuspEnd_map_range true
    exact radialSharedCollar_zero.trans hc.symm
  · rintro p ⟨t, rfl⟩
    exact radialSharedCollar_interior (radialSharedCollar.map_source (radialSharedParam_source t))

theorem radialSlimSideData : ∃ ψ : Torus → RadialTorusSlim.slimSet,
    IsSmoothEmbedding torusModel (𝓡∂ 3) ∞ ψ ∧ range ψ = (RadialTorusSlimCores.slimModelFace false).val ∧
      ∀ t, RadialTorusSlim.slimToCarrier (ψ t) = radialSharedCollar (t, 0) := by
  apply exists_sideParam_torus RadialTorusSlim.slimPiece (RadialTorusSlimCores.slimModelFace false) radialSharedParam_embedding
  · change range (fun t : Torus => radialSharedCollar (t, 0)) =
      RadialTorusSlim.slimToCarrier '' range (RadialTorusSlimCores.slimEnd false)
    rw [← range_comp]
    have hs : range (fun t => RadialTorusSlim.slimToCarrier (RadialTorusSlimCores.slimEnd false t)) =
        {p | height p = -(1 / 4 : ℝ)} := RadialTorusSlimCores.slimEnd_map_range false
    exact radialSharedCollar_zero.trans hs.symm
  · rintro p ⟨t, rfl⟩
    exact radialSharedCollar_interior (radialSharedCollar.map_source (radialSharedParam_source t))

def radialCuspSideParam : Torus → RadialTorusCusp.cuspSet := Classical.choose radialCuspSideData

def radialSlimSideParam : Torus → RadialTorusSlim.slimSet := Classical.choose radialSlimSideData

theorem radialCuspSideParam_embedding :
    IsSmoothEmbedding torusModel (𝓡∂ 3) ∞ radialCuspSideParam :=
  (Classical.choose_spec radialCuspSideData).1

theorem radialSlimSideParam_embedding :
    IsSmoothEmbedding torusModel (𝓡∂ 3) ∞ radialSlimSideParam :=
  (Classical.choose_spec radialSlimSideData).1

theorem radialCuspSideParam_range : range radialCuspSideParam = (cuspModelFace true).val :=
  (Classical.choose_spec radialCuspSideData).2.1

theorem radialSlimSideParam_range : range radialSlimSideParam = (RadialTorusSlimCores.slimModelFace false).val :=
  (Classical.choose_spec radialSlimSideData).2.1

theorem radialCuspSideParam_map (t : Torus) :
    RadialTorusCusp.cuspToCarrier (radialCuspSideParam t) = radialSharedCollar (t, 0) :=
  (Classical.choose_spec radialCuspSideData).2.2 t

theorem radialSlimSideParam_map (t : Torus) :
    RadialTorusSlim.slimToCarrier (radialSlimSideParam t) = radialSharedCollar (t, 0) :=
  (Classical.choose_spec radialSlimSideData).2.2 t
local instance radialFaceLayerCarrierChartedSpace :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

def radialFaceHeight (f : Fin 4) : ℝ :=
  if f = 0 then 0 else if f = 3 then -(1 / 2 : ℝ) else -(1 / 4 : ℝ)

def radialFaceSet (f : Fin 4) : Set carrier.Carrier := {p | height p = radialFaceHeight f}

def radialFaceOwner (f : Fin 4) : Fin 2 := if f.val < 2 then 0 else 1

def radialFaceKind (f : Fin 4) : GraphManifold.FaceKind 1 1 0 :=
  if f = 0 then .external 0 else if f = 1 then .torusSeam 0 false else
    if f = 2 then .torusSeam 0 true else .partitioned

def radialFaceHomeo (f : Fin 4) : radialFaceSet f ≃ₜ Torus := by
  by_cases h0 : f = 0
  · subst f
    exact radialCuspFaceHomeo false
  by_cases h1 : f = 1
  · subst f
    exact radialCuspFaceHomeo true
  by_cases h2 : f = 2
  · subst f
    exact radialSlimFaceHomeo false
  have h3 : f = 3 := by omega
  subst f
  exact radialSlimFaceHomeo true

theorem radialFace_exhausted (k : Fin 2) :
    (⋃ (f : Fin 4) (_ : radialFaceOwner f = k), radialFaceSet f) =
      (radialVertices.vertex k).boundaryImage := by
  fin_cases k
  · apply Eq.trans (b := {p | height p = (0 : ℝ)} ∪
      {p | height p = -(1 / 4 : ℝ)}) ?_ radialCusp_boundary_height.symm
    ext p
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨f, hf, hp⟩
      fin_cases f
      · exact Or.inl hp
      · exact Or.inr hp
      · norm_num [radialFaceOwner] at hf
      · norm_num [radialFaceOwner] at hf
    · rintro (hp | hp)
      · exact ⟨(0 : Fin 4), rfl, hp⟩
      · exact ⟨(1 : Fin 4), rfl, hp⟩
  · apply Eq.trans (b := {p | height p = -(1 / 4 : ℝ)} ∪
      {p | height p = -(1 / 2 : ℝ)}) ?_ radialSlim_boundary_height.symm
    ext p
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨f, hf, hp⟩
      fin_cases f
      · norm_num [radialFaceOwner] at hf
      · norm_num [radialFaceOwner] at hf
      · exact Or.inl hp
      · exact Or.inr hp
    · rintro (hp | hp)
      · exact ⟨(2 : Fin 4), rfl, hp⟩
      · exact ⟨(3 : Fin 4), rfl, hp⟩

theorem radialFace_disjoint (f g : Fin 4) (hn : f ≠ g)
    (ht : ∀ c b, ¬ (radialFaceKind f = .torusSeam c b ∧
      radialFaceKind g = .torusSeam c (!b))) : Disjoint (radialFaceSet f) (radialFaceSet g) := by
  fin_cases f <;> fin_cases g
  all_goals try exact (hn rfl).elim
  all_goals try first
    | exact (ht (0 : Fin 1) false ⟨rfl, rfl⟩).elim
    | exact (ht (0 : Fin 1) true ⟨rfl, rfl⟩).elim
  all_goals rw [disjoint_left]
  all_goals intro p hp hq
  all_goals norm_num [radialFaceSet, radialFaceHeight] at hp hq
  all_goals linarith

theorem radial_external_range : range (boundary.torusMap (0 : Fin 1)) =
    {p : carrier.Carrier | height p = (0 : ℝ)} := by
  have hi : range (boundary.torusMap (0 : Fin 1)) = boundary.image := by
    ext p
    constructor
    · intro hp
      exact mem_iUnion.mpr ⟨0, hp⟩
    · intro hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      have he : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      exact hi
  rw [hi, ← boundary_exhausted]
  ext p
  change (𝓡∂ 3).IsBoundaryPoint p ↔ height p = 0
  exact solidTorus_isBoundaryPoint_iff p

def radialFaces : FaceLayer carrier boundary radialVertices radialSeams radialPorts where
  faceCount := 4
  face := radialFaceSet
  faceOwner := radialFaceOwner
  faceModel f := .inr (radialFaceHomeo f)
  face_exhausted := radialFace_exhausted
  faceKind := radialFaceKind
  face_disjoint f g hn _ ht := radialFace_disjoint f g hn ht
  face_external f i hk := by
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    fin_cases f
    · exact ⟨radial_external_range.symm, rfl⟩
    · cases hk
    · cases hk
    · cases hk
  external_face i := by
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    exact ⟨(0 : Fin 4), rfl⟩
  face_torusSeam f c b hk := by
    have hc : c = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance c 0
    subst c
    fin_cases f
    · cases hk
    · have hb : b = false := by
        change GraphManifold.FaceKind.torusSeam (0 : Fin 1) false = .torusSeam 0 b at hk
        injection hk with hindex hbool
        exact hbool.symm
      subst b
      exact ⟨radialSharedCollar_zero.symm, rfl⟩
    · have hb : b = true := by
        change GraphManifold.FaceKind.torusSeam (0 : Fin 1) true = .torusSeam 0 b at hk
        injection hk with hindex hbool
        exact hbool.symm
      subst b
      exact ⟨radialSharedCollar_zero.symm, rfl⟩
    · cases hk
  torusSeam_face c b k hk := by
    have hc : c = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance c 0
    subst c
    change some (if b then (1 : Fin 2) else (0 : Fin 2)) = some k at hk
    have he := Option.some.inj hk
    subst k
    cases b
    · exact ⟨(1 : Fin 4), rfl, rfl⟩
    · exact ⟨(2 : Fin 4), rfl, rfl⟩
  face_sphereSeam f c := Fin.elim0 c
  sphereSeam_face c := Fin.elim0 c

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
