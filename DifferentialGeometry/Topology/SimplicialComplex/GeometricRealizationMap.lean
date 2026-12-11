module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import DifferentialGeometry.Topology.Simplex.VertexMap
public import DifferentialGeometry.Topology.SimplicialComplex.OrderedSimplicialSet

@[expose] public section

set_option autoImplicit false
noncomputable section
open CategoryTheory Simplicial Opposite
open Convexity.StdSimplex
namespace DifferentialGeometry.Topology.SimplicialComplex
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  (K : Geometry.SimplicialComplex ℝ E)

theorem geometricVertexSum_mem_space {n : SimplexCategoryᵒᵖ}
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).obj n)
    (x : coordinateSet ℝ (Fin (n.unop.len + 1))) :
    DifferentialGeometry.Simplex.vertexMap s.val.obj x ∈ K.space := by
  have hs : Finset.univ.image s.val.obj ∈ K.faces := s.prop
  have hh : DifferentialGeometry.Simplex.vertexMap s.val.obj x ∈
      convexHull ℝ (↑(Finset.univ.image s.val.obj) : Set E) := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      DifferentialGeometry.Simplex.vertexMap_mem_convexHull s.val.obj x
  exact Geometry.SimplicialComplex.convexHull_subset_space (K := K) hs hh

def geometricSimplexMap {n : SimplexCategoryᵒᵖ}
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).obj n) :
    C(coordinateSet ℝ (Fin (n.unop.len + 1)), K.space) where
  toFun x := ⟨DifferentialGeometry.Simplex.vertexMap s.val.obj x, geometricVertexSum_mem_space K s x⟩
  continuous_toFun := (DifferentialGeometry.Simplex.vertexMap s.val.obj).continuous.subtype_mk _

@[simp]
theorem geometricSimplexMap_apply {n : SimplexCategoryᵒᵖ}
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).obj n)
    (x : coordinateSet ℝ (Fin (n.unop.len + 1))) :
    (geometricSimplexMap K s x : E) = ∑ i, x.val i • s.val.obj i := rfl

theorem geometricSimplexMap_naturality {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).obj m)
    (x : coordinateSet ℝ (Fin (n.unop.len + 1))) :
    geometricSimplexMap K ((orderedSimplicialSet K.toPreAbstractSimplicialComplex).map f s) x =
      geometricSimplexMap K s (coordinateMap f.unop.toOrderHom x) := by
  apply Subtype.ext
  exact (DifferentialGeometry.Simplex.vertexMap_map s.val.obj f.unop.toOrderHom x).symm

def geometricSingularMap : orderedSimplicialSet K.toPreAbstractSimplicialComplex ⟶
    TopCat.toSSet.obj (TopCat.of K.space) where
  app n := ↾fun s => (TopCat.toSSetObjEquiv (TopCat.of K.space) n).symm
    ((geometricSimplexMap K s).comp
      (ContinuousMap.ofClass (coordinateHomeomorph ℝ (Fin (n.unop.len + 1)))))
  naturality {m n} f := by
    ext s
    apply (TopCat.toSSetObjEquiv (TopCat.of K.space) n).injective
    apply ContinuousMap.ext
    intro x
    change geometricSimplexMap K
      ((orderedSimplicialSet K.toPreAbstractSimplicialComplex).map f s)
        (coordinateEquiv ℝ _ x) =
      geometricSimplexMap K s (coordinateEquiv ℝ _ (map f.unop.toOrderHom x))
    rw [coordinateEquiv_map]
    exact geometricSimplexMap_naturality K f s (coordinateEquiv ℝ _ x)

def geometricRealizationMap :
    SSet.toTop.obj (orderedSimplicialSet K.toPreAbstractSimplicialComplex) ⟶ TopCat.of K.space :=
  (sSetTopAdj.homEquiv _ _).symm (geometricSingularMap K)

theorem geometricRealizationMap_unit :
    sSetTopAdj.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex) ≫
      TopCat.toSSet.map (geometricRealizationMap K) = geometricSingularMap K :=
  (sSetTopAdj.homEquiv _ _).apply_symm_apply (geometricSingularMap K)

theorem geometricRealizationMap_unit_apply {n : SimplexCategoryᵒᵖ}
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).obj n)
    (t : coordinateSet ℝ (Fin (n.unop.len + 1))) :
    geometricRealizationMap K
      ((TopCat.toSSetObjEquiv _ n)
        ((sSetTopAdj.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex)).app n s)
          ((coordinateHomeomorph ℝ _).symm t)) =
      geometricSimplexMap K s t := by
  have hh := congrArg (fun f : orderedSimplicialSet K.toPreAbstractSimplicialComplex ⟶
      TopCat.toSSet.obj (TopCat.of K.space) => f.app n s) (geometricRealizationMap_unit K)
  have h := congrArg (fun f => TopCat.toSSetObjEquiv (TopCat.of K.space) n f
    ((coordinateHomeomorph ℝ _).symm t)) hh
  change geometricRealizationMap K
    ((TopCat.toSSetObjEquiv _ n)
      ((sSetTopAdj.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex)).app n s)
        ((coordinateHomeomorph ℝ _).symm t)) = geometricSimplexMap K s
    ((coordinateHomeomorph ℝ _) ((coordinateHomeomorph ℝ _).symm t)) at h
  simpa only [Homeomorph.apply_symm_apply] using h

theorem geometricSimplexMap_injective {n : ℕ}
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).nonDegenerate n) :
    Function.Injective (geometricSimplexMap K s.val) := by
  have hs := ((orderedSimplicialSet_mem_nonDegenerate_iff K.toPreAbstractSimplicialComplex s.val).mp
    s.prop).injective
  let e : Fin (n + 1) ↪ (Finset.univ.image s.val.val.obj) :=
    ⟨fun i => ⟨s.val.val.obj i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩,
      fun _ _ h => hs (congrArg Subtype.val h)⟩
  have hv : AffineIndependent ℝ s.val.val.obj := (K.indep s.val.prop).comp_embedding e
  intro x y h
  exact DifferentialGeometry.Simplex.vertexMap_injective hv (congrArg Subtype.val h)

theorem geometricRealizationMap_surjective : Function.Surjective (geometricRealizationMap K) := by
  intro x
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp x.prop
  let n := s.card - 1
  have hn : s.card = n + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr (K.nonempty_of_mem_faces hs))).symm
  let a := orderedSimplexOfFace K.toPreAbstractSimplicialComplex s hs hn
  have hrange : Set.range a.val.val.obj = (s : Set E) := by
    rw [← vertices_orderedSimplexOfFace K.toPreAbstractSimplicialComplex s hs hn]
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rfl
  have hx' : x.val ∈ Set.range (DifferentialGeometry.Simplex.vertexMap a.val.val.obj) := by
    rw [DifferentialGeometry.Simplex.range_vertexMap, hrange]
    exact hx
  obtain ⟨t, ht⟩ := hx'
  refine ⟨(TopCat.toSSetObjEquiv _ (op ⦋n⦌))
    ((sSetTopAdj.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex)).app _ a.val)
      ((coordinateHomeomorph ℝ _).symm t), ?_⟩
  exact (geometricRealizationMap_unit_apply K a.val t).trans (Subtype.ext ht)

end DifferentialGeometry.Topology.SimplicialComplex
