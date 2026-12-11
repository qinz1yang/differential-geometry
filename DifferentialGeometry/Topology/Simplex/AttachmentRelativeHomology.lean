module

public import DifferentialGeometry.Topology.Simplex.Attachment
public import DifferentialGeometry.Topology.Simplex.RelativeHomology

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits Topology AlgebraicTopology

universe u

open Convexity.StdSimplex

namespace DifferentialGeometry.Simplex

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)

def singularChainHomotopyEquiv {Y Z : TopCat.{u}}
    (e : ContinuousMap.HomotopyEquiv Y Z) :
    HomotopyEquiv
      (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).obj Y)
      (((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).obj Z) := by
  let F := (singularChainComplexFunctor (ModuleCat.{u} k)).obj R
  refine {
    hom := F.map (TopCat.ofHom e.toFun)
    inv := F.map (TopCat.ofHom e.invFun)
    homotopyHomInvId := ?_
    homotopyInvHomId := ?_ }
  · have H : TopCat.Homotopy (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (𝟙 Y) :=
      e.left_inv.some
    have hh := H.singularChainComplexFunctorObjMap R
    rwa [F.map_comp, F.map_id] at hh
  · have H : TopCat.Homotopy (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (𝟙 Z) :=
      e.right_inv.some
    have hh := H.singularChainComplexFunctorObjMap R
    rwa [F.map_comp, F.map_id] at hh

private theorem quasiIso_relativeChainMap_openEmbedding {Y Z : TopCat.{u}}
    (j : Y ⟶ Z) (hj : IsOpenEmbedding j) (s : Set Y) (t : Set Z)
    (he : ∀ x, x ∈ s ↔ j x ∈ t) (ht : IsOpen t) (hcover : Set.range j ∪ t = Set.univ) :
    QuasiIso (DifferentialGeometry.Homology.relativeChainMap R j (fun x hx ↦ (he x).mp hx)) := by
  let e := hj.isEmbedding.toHomeomorph
  let q := DifferentialGeometry.Homology.relativeChainIso (X := Y) (Y := TopCat.of (Set.range j))
    (s := s) (t := {x : Set.range j | x.val ∈ t}) R e (fun x ↦ he x)
  let i : TopCat.of (Set.range j) ⟶ Z :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let q' := DifferentialGeometry.Homology.relativeChainMap R i
    (show Set.MapsTo i {x : Set.range j | x.val ∈ t} t from fun _ hx ↦ hx)
  have : QuasiIso q' := DifferentialGeometry.Homology.quasiIso_relativeChainMap_of_openCover
    Z (Set.range j) t R hj.isOpen_range ht hcover
  have heq : DifferentialGeometry.Homology.relativeChainMap R j (fun x hx ↦ (he x).mp hx) = q.hom ≫ q' := by
    exact DifferentialGeometry.Homology.relativeChainMap_comp R
      (TopCat.ofHom (⟨e, e.continuous⟩ : C(Y, Set.range j)))
      (fun x hx ↦ (he x).mp hx) i (fun _ hx ↦ hx)
  rw [heq]
  exact quasiIso_comp _ _

variable {I : Type u} [Fintype I] [Nonempty I]
  {X P : TopCat.{u}} {g : TopCat.of (boundary I) ⟶ X}
  {r : TopCat.of (coordinateSet ℝ I) ⟶ P} {b : X ⟶ P}
  (h : IsPushout Attachment.boundaryι g r b)

include h

omit [Nonempty I] in
theorem mapsTo_boundary_range_inr : Set.MapsTo r (boundary I) (Set.range b) := by
  intro d hd
  exact ⟨g ⟨d, hd⟩, (ConcreteCategory.congr_hom h.w ⟨d, hd⟩).symm⟩

def cellRelativeChainMap :
    DifferentialGeometry.Homology.relativeChainComplex (TopCat.of (coordinateSet ℝ I)) (boundary I) R ⟶
      DifferentialGeometry.Homology.relativeChainComplex P (Set.range b) R :=
  DifferentialGeometry.Homology.relativeChainMap R r (mapsTo_boundary_range_inr h)

def openCellMap : TopCat.of (openCell I) ⟶ P :=
  TopCat.ofHom ⟨fun d ↦ r d.val, r.hom.continuous.comp continuous_subtype_val⟩

omit h [Nonempty I] in
private theorem range_boundaryι : Set.range (Attachment.boundaryι (I := I)) = boundary I := by
  ext d
  constructor
  · rintro ⟨a, rfl⟩
    exact a.property
  · intro hd
    exact ⟨⟨d, hd⟩, rfl⟩

omit [Nonempty I] in
theorem isOpenEmbedding_openCellMap : IsOpenEmbedding (openCellMap (r := r)) := by
  let e : openCell I ≃ₜ {d : coordinateSet ℝ I // d ∉ Set.range (Attachment.boundaryι (I := I))} :=
    Homeomorph.setCongr (t := (Set.range (Attachment.boundaryι (I := I)))ᶜ)
      (by rw [range_boundaryι, openCell_eq_compl_boundary])
  exact (DifferentialGeometry.TopCat.isOpenEmbedding_inlComplement h
    Attachment.isClosedEmbedding_boundaryι).comp e.isOpenEmbedding

omit h in
theorem openCellMap_range_union_neighborhood :
    Set.range (openCellMap (r := r)) ∪ Attachment.puncturedNeighborhood (r := r) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p
  by_cases hp : p = r coordinateBarycenter
  · exact Or.inl ⟨⟨coordinateBarycenter, barycenter_mem_openCell⟩, hp.symm⟩
  · exact Or.inr hp

theorem mapsTo_punctured_neighborhood :
    Set.MapsTo r (punctured I) (Attachment.puncturedNeighborhood (r := r)) := by
  intro d hd he
  exact hd ((Attachment.inl_eq_barycenter_iff h d).mp he)

def puncturedCellRelativeChainMap :
    DifferentialGeometry.Homology.relativeChainComplex (TopCat.of (coordinateSet ℝ I)) (punctured I) R ⟶
      DifferentialGeometry.Homology.relativeChainComplex P (Attachment.puncturedNeighborhood (r := r)) R :=
  DifferentialGeometry.Homology.relativeChainMap R r (mapsTo_punctured_neighborhood h)

theorem quasiIso_puncturedCellRelativeChainMap :
    QuasiIso (puncturedCellRelativeChainMap R h) := by
  let j : TopCat.of (openCell I) ⟶ TopCat.of (coordinateSet ℝ I) :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hlocal : ∀ d : openCell I, d.val ∈ punctured I ↔
      openCellMap (r := r) d ∈ Attachment.puncturedNeighborhood (r := r) :=
    fun d ↦ (not_congr (Attachment.inl_eq_barycenter_iff h d.val)).symm
  have hq := quasiIso_relativeChainMap_openEmbedding R (openCellMap (r := r))
    (isOpenEmbedding_openCellMap h) {d : openCell I | d.val ∈ punctured I}
    (Attachment.puncturedNeighborhood (r := r)) hlocal (Attachment.isOpen_puncturedNeighborhood h)
    openCellMap_range_union_neighborhood
  have heq : openCellExcisionChainMap (I := I) R ≫ puncturedCellRelativeChainMap R h =
      DifferentialGeometry.Homology.relativeChainMap R (openCellMap (r := r))
        (fun d hd ↦ (hlocal d).mp hd) :=
    (DifferentialGeometry.Homology.relativeChainMap_comp R j (fun _ hx ↦ hx) r
      (mapsTo_punctured_neighborhood h)).symm
  have : QuasiIso (openCellExcisionChainMap (I := I) R) := quasiIso_openCellExcisionChainMap R
  have : QuasiIso (openCellExcisionChainMap (I := I) R ≫ puncturedCellRelativeChainMap R h) := by
    rw [heq]
    exact hq
  exact quasiIso_of_comp_left (openCellExcisionChainMap R) _

theorem mapsTo_range_inr_neighborhood :
    Set.MapsTo (𝟙 P) (Set.range b) (Attachment.puncturedNeighborhood (r := r)) := by
  rintro p ⟨x, rfl⟩
  exact Attachment.inr_ne_barycenter h x

def neighborhoodRelativeChainMap :
    DifferentialGeometry.Homology.relativeChainComplex P (Set.range b) R ⟶
      DifferentialGeometry.Homology.relativeChainComplex P (Attachment.puncturedNeighborhood (r := r)) R :=
  DifferentialGeometry.Homology.relativeChainMap R (𝟙 P) (mapsTo_range_inr_neighborhood h)

theorem quasiIso_neighborhoodRelativeChainMap :
    QuasiIso (neighborhoodRelativeChainMap R h) := by
  let F := (singularChainComplexFunctor (ModuleCat.{u} k)).obj R
  let a := DifferentialGeometry.Homology.relativeSubspaceMap (𝟙 P) (mapsTo_range_inr_neighborhood h)
  let e : X ≃ₜ Set.range b :=
    (DifferentialGeometry.TopCat.isClosedEmbedding_inr h
      Attachment.isClosedEmbedding_boundaryι).isEmbedding.toHomeomorph
  let i : X ⟶ TopCat.of (Set.range b) := (TopCat.isoOfHomeo e).hom
  have hia : i ≫ a = TopCat.ofHom (Attachment.oldToNeighborhood h) := by
    ext x
    rfl
  have : IsIso i := by dsimp [i]; infer_instance
  have : QuasiIso (F.map i ≫ F.map a) := by
    rw [← F.map_comp, hia]
    exact (singularChainHomotopyEquiv (Y := TopCat.of (Attachment.puncturedNeighborhood (r := r)))
      (Z := X) R (Attachment.neighborhoodHomotopyEquiv h)).quasiIso_inv
  have ha : QuasiIso (F.map a) := quasiIso_of_comp_left (F.map i) (F.map a)
  unfold neighborhoodRelativeChainMap DifferentialGeometry.Homology.relativeChainMap
  exact DifferentialGeometry.Topology.Homology.Algebra.HomologicalComplex.quasiIso_cokernel_map _ _ _ _ _ ha (quasiIso_of_isIso _)

theorem cellRelativeChainMap_neighborhood :
    cellRelativeChainMap R h ≫ neighborhoodRelativeChainMap R h =
      boundaryToPuncturedChainMap R ≫ puncturedCellRelativeChainMap R h := by
  unfold cellRelativeChainMap neighborhoodRelativeChainMap boundaryToPuncturedChainMap
    puncturedCellRelativeChainMap
  erw [← DifferentialGeometry.Homology.relativeChainMap_comp, ← DifferentialGeometry.Homology.relativeChainMap_comp]
  exact DifferentialGeometry.Homology.relativeChainMap_congr R _ _ (by simp)

theorem quasiIso_cellRelativeChainMap : QuasiIso (cellRelativeChainMap R h) := by
  have : QuasiIso (neighborhoodRelativeChainMap R h) := quasiIso_neighborhoodRelativeChainMap R h
  have : QuasiIso (cellRelativeChainMap R h ≫ neighborhoodRelativeChainMap R h) := by
    rw [cellRelativeChainMap_neighborhood]
    have : QuasiIso (boundaryToPuncturedChainMap (I := I) R) :=
      quasiIso_boundaryToPuncturedChainMap R
    have : QuasiIso (puncturedCellRelativeChainMap R h) := quasiIso_puncturedCellRelativeChainMap R h
    infer_instance
  exact quasiIso_of_comp_right (cellRelativeChainMap R h) (neighborhoodRelativeChainMap R h)

omit [Nonempty I] in
@[reassoc (attr := simp)]
theorem relativeProjection_cellRelativeChainMap :
    DifferentialGeometry.Homology.relativeProjection (TopCat.of (coordinateSet ℝ I)) (boundary I) R ≫
        cellRelativeChainMap R h =
      ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map r ≫
        DifferentialGeometry.Homology.relativeProjection P (Set.range b) R :=
  DifferentialGeometry.Homology.relativeProjection_chainMap R r (mapsTo_boundary_range_inr h)

def cellRelativeHomologyIso (n : ℕ) :
    DifferentialGeometry.Homology.relativeHomology (TopCat.of (coordinateSet ℝ I)) (boundary I) R n ≅
      DifferentialGeometry.Homology.relativeHomology P (Set.range b) R n := by
  have : QuasiIso (cellRelativeChainMap R h) := quasiIso_cellRelativeChainMap R h
  exact isoOfQuasiIsoAt (cellRelativeChainMap R h) n

@[simp]
theorem cellRelativeHomologyIso_hom (n : ℕ) :
    (cellRelativeHomologyIso R h n).hom =
      _root_.HomologicalComplex.homologyMap (cellRelativeChainMap R h) n := rfl

end DifferentialGeometry.Simplex
