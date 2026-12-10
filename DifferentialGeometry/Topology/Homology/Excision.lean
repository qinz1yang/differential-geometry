module

public import DifferentialGeometry.Topology.Homology.Algebra.CokernelQuasiIso
public import DifferentialGeometry.Topology.Homology.Relative.Map
public import DifferentialGeometry.Topology.Homology.SmallChains.Union
public import DifferentialGeometry.Topology.Homology.Algebra.EventualImage
public import DifferentialGeometry.Topology.Homology.Subdivision.EventualSmallness
public import DifferentialGeometry.Topology.Homology.Subdivision.SingularSupport

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

noncomputable section

universe u v

namespace DifferentialGeometry.Homology

section SmallChains

variable (X : TopCat.{u}) {ι : Type v} (U : ι → Set X)
  {k : Type u} [Ring k] (R : ModuleCat.{u} k)

theorem quasiIso_smallChainMap_of_interior_cover
    (hU : ∀ x : X, ∃ i, x ∈ interior (U i)) :
    QuasiIso (smallChainMap X U R) := by
  let := mono_smallChainMap X U R
  apply DifferentialGeometry.Topology.Homology.Algebra.HomologicalComplex.quasiIso_of_eventually_in_image
    (smallChainMap X U R) (smallSingularSubdivision X U R)
    (End.of (singularSubdivision R X))
    (smallSingularSubdivision_inclusion X U R).symm
    (singularSubdivisionHomotopy R X) (smallSingularSubdivisionHomotopyMap X U R)
  · intro n
    rw [singularSubdivisionHomotopy_hom]
    exact (smallSingularSubdivisionHomotopyMap_inclusion X U R n).symm
  · intro n c
    let V : ι → Set X := fun i => interior (U i)
    have hVopen : ∀ i, IsOpen (V i) := fun i => isOpen_interior
    have hVcover : ∀ x : X, ∃ i, x ∈ V i := hU
    obtain ⟨N, hN⟩ := exists_small_subdivision_power R X V hVopen hVcover n c
    refine ⟨N, ?_⟩
    obtain ⟨z, hz⟩ := hN
    refine ⟨(smallChainRefinement X V R U (fun i => ⟨i, interior_subset⟩)).f n z, ?_⟩
    have hcomp := congrArg (fun f => f.f n z)
      (smallChainRefinement_smallChainMap X V R U (fun i => ⟨i, interior_subset⟩))
    rw [HomologicalComplex.comp_f] at hcomp
    exact hcomp.trans hz

end SmallChains

section Relative

variable (X : TopCat.{u}) {k : Type u} [Ring k] (R : ModuleCat.{u} k)

private def nestedIntersectionHomeomorph (s t : Set X) :
    {x : s // (x : X) ∈ t} ≃ₜ (s ∩ t : Set X) where
  toFun x := ⟨x.1.1, x.1.2, x.2⟩
  invFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem relativeSmallSquare (s t : Set X) :
    IsPushout (relativeInclusion (TopCat.of s) {x : s | (x : X) ∈ t} R)
      (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map
        (relativeSubspaceMap
          (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))
          (show Set.MapsTo Subtype.val {x : s | (x : X) ∈ t} t from fun _ hx => hx)))
      (SSet.chainComplexMap (firstSubspaceToSmall X s t) R)
      (SSet.chainComplexMap (secondSubspaceToSmall X s t) R) := by
  apply (subspaceSmallChainSquare X s t R).of_iso'
    (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).mapIso
      (TopCat.isoOfHomeo (nestedIntersectionHomeomorph X s t)))
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · change _ ≫ _ = _ ≫ 𝟙 _
    erw [Category.comp_id]
    change ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map _ ≫
      ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map _ = _
    erw [← Functor.map_comp]
    rfl
  · change _ ≫ _ = _ ≫ 𝟙 _
    erw [Category.comp_id]
    change ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map _ ≫
      ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map _ = _
    erw [← Functor.map_comp]
    rfl
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]

theorem quasiIso_relativeChainMap_of_interior_cover {s t : Set X}
    (hcover : interior s ∪ interior t = Set.univ) :
    QuasiIso (relativeChainMap R
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))
      (show Set.MapsTo Subtype.val {x : s | (x : X) ∈ t} t from fun _ hx => hx)) := by
  let i := relativeInclusion (TopCat.of s) {x : s | (x : X) ∈ t} R
  let j := SSet.chainComplexMap (secondSubspaceToSmall X s t) R
  let a := ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map
    (relativeSubspaceMap
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))
      (show Set.MapsTo Subtype.val {x : s | (x : X) ∈ t} t from fun _ hx => hx))
  let b := SSet.chainComplexMap (firstSubspaceToSmall X s t) R
  have sq : IsPushout i a b j := relativeSmallSquare X R s t
  let q := cokernel.map i j a b sq.w
  have : IsIso q := isIso_cokernel_map_of_isPushout sq
  let I := smallChainMap X (twoSetFamily X s t) R
  have hjI : j ≫ I = relativeInclusion X t R := by
    change SSet.chainComplexMap _ R ≫ SSet.chainComplexMap _ R = _
    erw [← Functor.map_comp]
    rfl
  have hmono : Mono (relativeInclusion X t R) := inferInstance
  have : Mono (j ≫ I) := by
    rw [hjI]
    exact hmono
  have : Mono j := mono_of_mono j I
  have hcov : ∀ x : X, ∃ b, x ∈ interior (twoSetFamily X s t b) := by
    intro x
    have hx : x ∈ interior s ∪ interior t := hcover ▸ Set.mem_univ x
    rcases hx with hx | hx
    · exact ⟨true, by simpa [twoSetFamily] using hx⟩
    · exact ⟨false, by simpa [twoSetFamily] using hx⟩
  have hI : QuasiIso I :=
    quasiIso_smallChainMap_of_interior_cover X (twoSetFamily X s t) R hcov
  have hab : j ≫ I = 𝟙 _ ≫ relativeInclusion X t R := by simpa using hjI
  let q' := cokernel.map j (relativeInclusion X t R) (𝟙 _) I hab
  have : QuasiIso q' := DifferentialGeometry.Topology.Homology.Algebra.HomologicalComplex.quasiIso_cokernel_map
    j (relativeInclusion X t R) (𝟙 _) I hab (quasiIso_of_isIso (𝟙 _)) hI
  have heq : relativeChainMap R
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(s, X)))
      (show Set.MapsTo Subtype.val {x : s | (x : X) ∈ t} t from fun _ hx => hx) = q ≫ q' := by
    apply (cancel_epi (cokernel.π i)).mp
    change relativeProjection (TopCat.of s) {x : s | (x : X) ∈ t} R ≫ _ = _
    rw [relativeProjection_chainMap]
    change _ = cokernel.π i ≫ cokernel.map i j a b sq.w ≫
      cokernel.map j (relativeInclusion X t R) (𝟙 _) I hab
    erw [cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc]
    change _ = b ≫ I ≫ _
    have hbI : b ≫ I = relativeInclusion X s R := by
      change SSet.chainComplexMap _ R ≫ SSet.chainComplexMap _ R = _
      rw [← Functor.map_comp]
      rfl
    erw [← Category.assoc, hbI]
    rfl
  rw [heq]
  exact quasiIso_comp q q'

end Relative

theorem relativeHomologyExcision (X : TopCat.{u}) {U V : Set X}
    {k : Type u} [Ring k] (R : ModuleCat.{u} k)
    (h : interior U ∪ interior V = Set.univ) (n : ℕ) :
    IsIso (relativeHomologyMap R
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)))
      (show Set.MapsTo Subtype.val (Subtype.val ⁻¹' V) V from fun _ hx => hx) n) := by
  let _ := quasiIso_relativeChainMap_of_interior_cover (X := X) (s := U) (t := V) (R := R) h
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 inferInstance

end DifferentialGeometry.Homology
