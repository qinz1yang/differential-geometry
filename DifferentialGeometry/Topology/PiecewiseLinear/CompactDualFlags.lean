/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnIntrinsicInterior
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualInteriorSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactCellSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualCells
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualIncidence
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualStructure
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualTetraBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactPatchRecognition
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphDualCellSubgraph
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactResidualRecognition
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexSpace
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactEdgeTraces
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactTriangleTraces
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexComplementLink
public import DifferentialGeometry.Topology.PiecewiseLinear.SimplexGeometry
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualTriangleBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactTriangleEndpoints
public import DifferentialGeometry.Topology.PiecewiseLinear.UpperLinkBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactIncidentEdges
public import DifferentialGeometry.Topology.PiecewiseLinear.BoundedLabelUnion
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualOuterBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactDualSplitBoundary
import all DifferentialGeometry.Topology.PiecewiseLinear.CompactFacePoset
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactOuterRecognition
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.Set.Lattice.Indexed
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Logic.Relation
public import DifferentialGeometry.Topology.PiecewiseLinear.CellComplexCombinatorics

@[expose] public section

section CompactDualPatchBoundary

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem compactTetraBoundary_eq_iUnion_faces
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (t : CompactSimplexIndex K 4) :
    (boundaryComplex 3 (restrict M (convexHull ℝ (t.1 : Set E3)))).space =
      ⋃ (s : CompactSimplexIndex K 3) (_ : Incident s.1 t.1),
        convexHull ℝ (s.1 : Set E3) := by
  let dNative : DecidableEq E3 := inferInstance
  let : DecidableEq E3 := Classical.decEq E3
  let S := restrict M (convexHull ℝ (t.1 : Set E3))
  let B := boundaryComplex 3 S
  have hNativeBoundary : @boundaryComplex E3 _ _ dNative 3 S = B :=
    congrArg (fun d : DecidableEq E3 => @boundaryComplex E3 _ _ d 3 S)
      (Subsingleton.elim _ _)
  change (@boundaryComplex E3 _ _ dNative 3 S).space = _
  rw [hNativeBoundary]
  let _ : Finite S.faces := (restrict_faces_finite M _).to_subtype
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 S).to_subtype
  have hSB : B = simplexBoundary t.1 (M.indep (hKM t.2.1)) := by
    dsimp only [B, S]
    rw [restrict_convexHull_eq_simplexComplex M (hKM t.2.1)]
    exact boundaryComplex_simplexComplex (M.indep (hKM t.2.1)) t.2.2
  have hSball : IsPLBall 3 S.space := by
    rw [show S.space = convexHull ℝ (t.1 : Set E3) from restrict_convexHull_space (hKM t.2.1)]
    exact isPLBall_convexHull_of_affineIndependent t.1 (M.indep (hKM t.2.1)) t.2.2
  have hB : IsPLSphere 2 B.space := isPLSphere_boundaryComplex_space_of_isPLBall S hSball
  apply Subset.antisymm
  · intro z hz
    obtain ⟨r, hr, hzr⟩ := B.mem_space_iff.mp hz
    obtain ⟨s, hsB, hrs, hsc⟩ := exists_face_superset_card_eq_of_isPLSphere B hB hr
    have hsS := boundaryComplex_faces_subset 3 S hsB
    obtain ⟨hsne, hst⟩ := (mem_restrict_convexHull_faces_iff M (hKM t.2.1)).mp hsS
    let f : CompactSimplexIndex K 3 := ⟨s, K.down_closed t.2.1 hst hsne, hsc⟩
    exact mem_iUnion₂.mpr ⟨f,
      (Finset.coe_subset.mpr hst).trans (subset_convexHull ℝ _),
      convexHull_mono (Finset.coe_subset.mpr hrs) hzr⟩
  · intro z hz
    obtain ⟨s, hst, hzs⟩ := mem_iUnion₂.mp hz
    have hsub := face_subset_of_incident s.2.1 t.2.1 hst
    have hsB : s.1 ∈ B.faces := by
      rw [hSB]
      refine ⟨hsub, K.nonempty_of_mem_faces s.2.1, ?_⟩
      intro heq
      have hc := congrArg Finset.card heq
      rw [s.2.2, t.2.2] at hc
      omega
    exact B.convexHull_subset_space hsB hzs

open Classical in
theorem compactDualPatch_inter_tetraBoundary
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (x : CompactPatchIndex K K) :
    compactDualCutCell M K hKM (.patch x) ∩
        (boundaryComplex 3 (restrict M (convexHull ℝ (x.1.1.1 : Set E3)))).space =
      ⋃ (a : CompactArcIndex K K)
        (_ : a.1.2 = x.1.2 ∧ Incident a.1.1.1 x.1.1.1),
          compactDualCutCell M K hKM (.faceArc a) := by
  let : DecidableEq E3 := Classical.decEq E3
  let t := x.1.1
  let w := x.1.2
  let v := w.1.centroid ℝ id
  let L := restrict K (compactGraphSkeleton K)
  have hvM : {v} ∈ M.faces := by
    rw [show ({v} : Finset E3) = w.1 from singleton_centroid_eq_compactVertexIndex w]
    exact hKM w.2.1
  rw [compactTetraBoundary_eq_iUnion_faces M K hKM t]
  apply Subset.antisymm
  · rintro z ⟨hp, hb⟩
    obtain ⟨s, hst, hzs⟩ := mem_iUnion₂.mp hb
    have hsub := face_subset_of_incident s.2.1 t.2.1 hst
    have hzR : z ∈ compactDualResidualCell M K s.1 :=
      (compactDualResidualCell_inter_convexHull M K hKM t.2.1 s.2.1 hsub) ▸ ⟨hp.1, hzs⟩
    have hvs : v ∈ s.1 := by
      have hzD := graphDualCell_space_subset_closedStar M L v hp.2
      rw [closedStar_barycentricSubdivision_eq_dualCell M hvM] at hzD
      have h := subset_of_mem_dualCell_of_mem_convexHull M hvM (hKM s.2.1) hzD hzs
      exact Finset.singleton_subset_iff.mp h
    have hws : Incident w.1 s.1 := by
      rw [← singleton_centroid_eq_compactVertexIndex w]
      intro q hq
      have hqv : q = v := Finset.mem_singleton.mp hq
      subst q
      exact subset_convexHull ℝ _ hvs
    let a : CompactArcIndex K K := ⟨(s, w), hws⟩
    exact mem_iUnion₂.mpr ⟨a, ⟨rfl, hst⟩, hp.2, hzR⟩
  · intro z hz
    obtain ⟨a, ⟨haw, hat⟩, hza⟩ := mem_iUnion₂.mp hz
    have hsub := face_subset_of_incident a.1.1.2.1 t.2.1 hat
    have hzI : z ∈ compactDualResidualCell M K t.1 ∩
        convexHull ℝ (a.1.1.1 : Set E3) :=
      (compactDualResidualCell_inter_convexHull M K hKM t.2.1 a.1.1.2.1 hsub).symm ▸ hza.2
    refine ⟨⟨hzI.1, ?_⟩, mem_iUnion₂.mpr ⟨a.1.1, hat, hzI.2⟩⟩
    simpa only [haw] using hza.1

open Classical in
theorem compactDualCutBoundary_patch_eq_union
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (x : CompactPatchIndex K K) :
    compactDualCutBoundary M K hKM (.patch x) =
      (⋃ (a : CompactArcIndex K K)
        (_ : a.1.2 = x.1.2 ∧ Incident a.1.1.1 x.1.1.1),
          compactDualCutCell M K hKM (.faceArc a)) ∪
      ⋃ (i : CompactEdgeArcIndex K K)
        (_ : i.1.1 = x.1.1 ∧ x.1.2.1 ⊆ i.1.2.1),
          compactDualCutCell M K hKM (.edgeArc i) := by
  let dNative : DecidableEq E3 := inferInstance
  let : DecidableEq E3 := Classical.decEq E3
  let t := x.1.1
  let w := x.1.2
  let v := w.1.centroid ℝ id
  let L := restrict K (compactGraphSkeleton K)
  let S := restrict M (convexHull ℝ (t.1 : Set E3))
  let G := restrict L S.space
  let I := {e : Finset E3 // e ∈ G.faces ∧ e.card = 2 ∧ v ∈ e}
  have hSsp : S.space = convexHull ℝ (t.1 : Set E3) := restrict_convexHull_space (hKM t.2.1)
  have hLM : L.faces ⊆ M.faces := (restrict_faces_subset K _).trans hKM
  have hLc : ∀ e ∈ L.faces, e.card ≤ 2 :=
    fun e he => card_le_two_of_mem_restrict_compactGraphSkeleton he
  have hvw : v ∈ w.1 := by
    rw [← singleton_centroid_eq_compactVertexIndex w]
    exact Finset.mem_singleton_self _
  have hsplit (e : CompactEdgeIndex K K) (hwe : w.1 ⊆ e.1) :
      compactDualSplitDisk M K hKM e ⊆ compactDualVertexBall M K w := by
    have hvE := hwe hvw
    obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (by rw [e.2.2.1]; omega : 1 < e.1.card) v
    have heL : e.1 ∈ L.faces := ⟨e.2.1, e.2.2.2⟩
    have hi := graphDualCell_space_inter_of_mem M L hLM hLc heL hvE hu huv.symm
    exact hi.symm.subset.trans inter_subset_left
  obtain ⟨q, hq, hqb⟩ := exists_isPLHomeomorphOn_compactDualPatch_with_boundary M K hKM x
  have hlocal := isPLCellOn_id_of_isPLBall hq
  have hcanonical : IsPLCellOn 2 (compactDualCutCell M K hKM (.patch x))
      (compactDualCutBoundary M K hKM (.patch x)) :=
    isPLCellOn_of_isPLBall_restrict_space (@secondDerived E3 _ _ dNative M) ⟨q, hq⟩
      (restrict_compactDualCutCell_space M K hKM (.patch x))
  rw [hcanonical.boundary_eq hlocal, hqb, inter_union_distrib_left,
    compactDualPatch_inter_tetraBoundary M K hKM x]
  congr 1
  change compactDualCutCell M K hKM (.patch x) ∩
      (⋃ e : I, (splittingDisk M e.1 (hKM e.2.1.1.1)).space) = _
  apply Subset.antisymm
  · rintro z ⟨hp, he⟩
    obtain ⟨e, hze⟩ := mem_iUnion.mp he
    let e' : CompactEdgeIndex K K :=
      ⟨e.1, e.2.1.1.1, e.2.2.1, e.2.1.1.2⟩
    have het : Incident e'.1 t.1 :=
      (subset_convexHull ℝ _).trans (e.2.1.2.trans hSsp.subset)
    let i : CompactEdgeArcIndex K K := ⟨(t, e'), het⟩
    have hwe : w.1 ⊆ e'.1 := by
      rw [← singleton_centroid_eq_compactVertexIndex w]
      exact Finset.singleton_subset_iff.mpr e.2.2.2
    exact mem_iUnion₂.mpr ⟨i, ⟨rfl, hwe⟩, hp.1, hze⟩
  · intro z hz
    obtain ⟨i, ⟨hit, hwe⟩, hzi⟩ := mem_iUnion₂.mp hz
    let e := i.1.2
    have het : Incident e.1 t.1 := by simpa only [hit] using i.2
    have heS : convexHull ℝ (e.1 : Set E3) ⊆ S.space := by
      rw [hSsp]
      exact convexHull_min het (convex_convexHull ℝ _)
    let e' : I := ⟨e.1, ⟨⟨e.2.1, e.2.2.2⟩, heS⟩, e.2.2.1, hwe hvw⟩
    have hzR : z ∈ compactDualResidualCell M K t.1 := by simpa only [hit] using hzi.1
    exact ⟨⟨hzR, hsplit e hwe hzi.2⟩, mem_iUnion.mpr ⟨e', hzi.2⟩⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end CompactDualPatchBoundary

section CompactDualTriangleEndpoints

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem compactDualCutBoundary_faceArc_eq_pair
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (a : CompactArcIndex K K)
    {w z : E3} (hws : w ∈ a.1.1.1) (hzs : z ∈ a.1.1.1)
    (hvw : a.1.2.1.centroid ℝ id ≠ w) (hvz : a.1.2.1.centroid ℝ id ≠ z)
    (hwz : w ≠ z) :
    compactDualCutBoundary M K hKM (.faceArc a) =
      {({({a.1.2.1.centroid ℝ id, w} : Finset E3).centroid ℝ id,
          a.1.1.1.centroid ℝ id} : Finset E3).centroid ℝ id,
        ({({a.1.2.1.centroid ℝ id, z} : Finset E3).centroid ℝ id,
          a.1.1.1.centroid ℝ id} : Finset E3).centroid ℝ id} := by
  let s := a.1.1
  let v := a.1.2.1.centroid ℝ id
  let S := restrict M (convexHull ℝ (s.1 : Set E3))
  let H := restrict (restrict K (compactGraphSkeleton K)) S.space
  let _ : Finite S.faces := (restrict_faces_finite M _).to_subtype
  have hsS : s.1 ∈ S.faces := ⟨hKM s.2.1, subset_rfl⟩
  have hmax : ∀ r ∈ S.faces, r ⊆ s.1 :=
    fun r hr => ((mem_restrict_convexHull_faces_iff M (hKM s.2.1)).mp hr).2
  have hH : ∀ r, r ∈ H.faces ↔ r ∈ S.faces ∧ r ≠ s.1 :=
    mem_compactTriangleGraph_faces_iff M K hKM s
  have hvK : {v} ∈ K.faces := by
    rw [show ({v} : Finset E3) = a.1.2.1 from
      singleton_centroid_eq_compactVertexIndex a.1.2]
    exact a.1.2.2.1
  have hvConv : v ∈ convexHull ℝ (s.1 : Set E3) := a.2 (by
    rw [← singleton_centroid_eq_compactVertexIndex a.1.2]
    exact Finset.mem_singleton_self _)
  have hvS : {v} ∈ S.faces := ⟨hKM hvK, by
    simpa only [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff] using hvConv⟩
  have hvs : v ∈ s.1 := hmax {v} hvS (Finset.mem_singleton_self _)
  let G := @upperLink E3 _ _ (Classical.decEq E3) (dualCell S {v} hvS)
    {s.1.centroid ℝ id}
  let _ : Finite (dualCell S {v} hvS).faces := (dualCell_faces_finite S hvS).to_subtype
  let _ : Finite G.faces :=
    (@upperLink_faces_finite E3 _ _ (Classical.decEq E3) _ _ _).to_subtype
  have htrace : compactDualCutCell M K hKM (.faceArc a) = G.space :=
    (compactDualFaceArc_eq_localTrace M K hKM a).trans
      (graphDualCell_inter_derivedNeighborhoodCell_eq_upperLink S H hvS hsS hH)
  have hball : IsPLBall 1 G.space := by
    rw [← graphDualCell_inter_derivedNeighborhoodCell_eq_upperLink S H hvS hsS hH]
    exact isPLBall_graphDualCell_inter_triangleCell S H hsS hvs s.2.2 hmax hH
  obtain ⟨q, hq⟩ := hball
  have hlocal := isPLCellOn_id_of_isPLBall hq
  rw [hq.image_stdSimplexBoundary_eq_boundaryComplex G rfl] at hlocal
  have hglobal := isPLCellOn_compactDualFaceArc M K hKM a
  rw [htrace] at hglobal
  rw [hglobal.boundary_eq hlocal]
  have hb := boundaryComplex_triangle_vertex_trace_eq_pair S H hsS s.2.2 hmax hH hvS
    hvs hws hzs hvw hvz hwz
  have htransport := congrArg (fun d : DecidableEq E3 =>
    letI : DecidableEq E3 := d
    (@boundaryComplex E3 _ _ d 1 G).space =
      ({({({v, w} : Finset E3).centroid ℝ id, s.1.centroid ℝ id} : Finset E3).centroid ℝ id,
        ({({v, z} : Finset E3).centroid ℝ id, s.1.centroid ℝ id} : Finset E3).centroid ℝ id} :
        Set E3)) (Subsingleton.elim (Classical.decEq E3) (inferInstance : DecidableEq E3))
  exact htransport.mp hb

end DifferentialGeometry.Topology.PiecewiseLinear
end CompactDualTriangleEndpoints

section CompactEdgeEndpoints

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
private theorem triple_centroid_mem_dualCell (K : Geometry.SimplicialComplex ℝ E)
    {e s t : Finset E} (he : e ∈ K.faces) (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hes : e ⊆ s) (hst : s ⊆ t) :
    {e.centroid ℝ id, s.centroid ℝ id, t.centroid ℝ id} ∈ (dualCell K e he).faces := by
  have hflag : IsFlag K {e, s, t} := by
    refine ⟨?_, ?_⟩
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    · intro r hr u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hu
      rcases hr with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl
      all_goals first | exact Or.inl subset_rfl | exact Or.inl hes | exact Or.inr hes |
        exact Or.inl hst | exact Or.inr hst | exact Or.inl (hes.trans hst) |
        exact Or.inr (hes.trans hst)
  have h := (mem_dualCell_faces_iff_of_flag he hflag (Finset.insert_nonempty _ _)).mpr
    (fun r hr => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl
      · exact subset_rfl
      · exact hes
      · exact hes.trans hst)
  simpa only [Finset.image_insert, Finset.image_singleton] using h

open Classical in
theorem pair_centroid_mem_boundaryComplex_dualCell_of_facet [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {e s t : Finset E}
    (he : e ∈ K.faces) (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hec : e.card = 2) (hsc : s.card = 3) (htc : t.card = 4)
    (hes : e ⊆ s) (hst : s ⊆ t) (hmax : ∀ r ∈ K.faces, r ⊆ t) :
    {e.centroid ℝ id, s.centroid ℝ id} ∈ (boundaryComplex 2 (dualCell K e he)).faces := by
  let A := dualCell K e he
  let P : Finset E := {e.centroid ℝ id, s.centroid ℝ id}
  let _ : Finite A.faces := (dualCell_faces_finite K he).to_subtype
  have hA : IsPLBall 2 A.space := hK.isPLBall_dualCell K he (k := 1) hec (by omega)
  have hcent : e.centroid ℝ id ≠ s.centroid ℝ id := by
    intro h
    have heq := injOn_faces_of_mem_openSimplex K
      (centroid_mem_openSimplex_of_mem_faces K) he hs h
    have hc := congrArg Finset.card heq
    rw [hec, hsc] at hc
    omega
  have hPc : P.card = 2 := Finset.card_pair hcent
  apply (hA.isCombinatorialManifoldWithBoundary.mem_boundaryComplex_iff_unique_coface A hPc).mpr
  refine ⟨t.centroid ℝ id, ?_⟩
  ext z
  change (z ∉ P ∧ insert z P ∈ A.faces) ↔ z = t.centroid ℝ id
  constructor
  · rintro ⟨hzP, hzA⟩
    obtain ⟨d, hd, hdne, hde, himage⟩ := (mem_dualCell_faces_iff K he).mp hzA
    have hzi : z ∈ d.image (fun r => r.centroid ℝ id) :=
      himage ▸ Finset.mem_insert_self _ _
    obtain ⟨r, hr, hctr⟩ := Finset.mem_image.mp hzi
    have hrK := hd.mem_faces hr
    have her := hde r hr
    have hrs : r ⊆ s ∨ s ⊆ r := subset_or_subset_of_centroid_mem_face K hrK hs
      (dualCell_faces_subset K he hzA) (by rw [hctr]; exact Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    have hre : r ≠ e := by
      intro h
      apply hzP
      rw [← hctr, h]
      exact Finset.mem_insert_self _ _
    have hrne : r ≠ s := by
      intro h
      apply hzP
      rw [← hctr, h]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hrt : r = t := by
      have hrt := hmax r hrK
      have hrc := Finset.card_le_card hrt
      have herc := Finset.card_le_card her
      rcases hrs with hrs | hsr
      · have hrsc := Finset.card_le_card hrs
        by_cases hc : r.card = 2
        · exact (hre (Finset.eq_of_subset_of_card_le her (by omega)).symm).elim
        · exact (hrne (Finset.eq_of_subset_of_card_le hrs (by omega))).elim
      · have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsr, hrne.symm⟩)
        exact Finset.eq_of_subset_of_card_le hrt (by omega)
    rw [← hctr, hrt]
  · rintro rfl
    constructor
    · intro hmem
      rcases Finset.mem_insert.mp hmem with h | h
      · have heq := injOn_faces_of_mem_openSimplex K
          (centroid_mem_openSimplex_of_mem_faces K) ht he h
        have hc := congrArg Finset.card heq
        rw [htc, hec] at hc
        omega
      · have heq := injOn_faces_of_mem_openSimplex K
          (centroid_mem_openSimplex_of_mem_faces K) ht hs (Finset.mem_singleton.mp h)
        have hc := congrArg Finset.card heq
        rw [htc, hsc] at hc
        omega
    · have h := triple_centroid_mem_dualCell K he hs ht hes hst
      have hperm : insert (t.centroid ℝ id) P =
          ({e.centroid ℝ id, s.centroid ℝ id, t.centroid ℝ id} : Finset E) := by
        ext z
        simp only [P, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hperm]
      exact h

open Classical in
theorem boundaryComplex_tetra_edge_trace_eq_pair [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) {e s f t : Finset E}
    (he : e ∈ K.faces) (hs : s ∈ K.faces) (hf : f ∈ K.faces) (ht : t ∈ K.faces)
    (hec : e.card = 2) (hsc : s.card = 3) (hfc : f.card = 3) (htc : t.card = 4)
    (hes : e ⊆ s) (hef : e ⊆ f) (hst : s ⊆ t) (hft : f ⊆ t) (hsf : s ≠ f)
    (hmax : ∀ r ∈ K.faces, r ⊆ t) :
    (boundaryComplex 1 (upperLink (dualCell K e he) {e.centroid ℝ id})).space =
      {({e.centroid ℝ id, s.centroid ℝ id} : Finset E).centroid ℝ id,
        ({e.centroid ℝ id, f.centroid ℝ id} : Finset E).centroid ℝ id} := by
  let A := dualCell K e he
  let G := upperLink A {e.centroid ℝ id}
  let _ : Finite A.faces := (dualCell_faces_finite K he).to_subtype
  let _ : Finite G.faces := (upperLink_faces_finite _ _).to_subtype
  have hA : IsPLBall 2 A.space := hK.isPLBall_dualCell K he (k := 1) hec (by omega)
  have hAs := pair_centroid_mem_boundaryComplex_dualCell_of_facet K hK he hs ht
    hec hsc htc hes hst hmax
  have hAf := pair_centroid_mem_boundaryComplex_dualCell_of_facet K hK he hf ht
    hec hfc htc hef hft hmax
  have hvB : {e.centroid ℝ id} ∈ (boundaryComplex 2 A).faces :=
    (boundaryComplex 2 A).down_closed hAs (by simp) (Finset.singleton_nonempty _)
  have hG : IsPLBall 1 G.space :=
    hA.isCombinatorialManifoldWithBoundary.isPLBall_upperLink_of_mem_boundaryComplex A hvB
      (k := 0) (Finset.card_singleton _)
  have hmark (u : Finset E) (hu : u ∈ K.faces) (huc : u.card = 3)
      (hAu : {e.centroid ℝ id, u.centroid ℝ id} ∈ (boundaryComplex 2 A).faces) :
      ({e.centroid ℝ id, u.centroid ℝ id} : Finset E).centroid ℝ id ∈
        (boundaryComplex 1 G).space := by
    let P : Finset E := {e.centroid ℝ id, u.centroid ℝ id}
    have hcent : e.centroid ℝ id ≠ u.centroid ℝ id := by
      intro h
      have heq := injOn_faces_of_mem_openSimplex K
        (centroid_mem_openSimplex_of_mem_faces K) he hu h
      have hc := congrArg Finset.card heq
      rw [hec, huc] at hc
      omega
    have hlt : ({e.centroid ℝ id} : Finset E) ⊂ P := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨by simp [P], ?_⟩
      intro hp
      have hm : u.centroid ℝ id ∈ ({e.centroid ℝ id} : Finset E) :=
        hp.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact hcent (Finset.mem_singleton.mp hm).symm
    change _ ∈ (boundaryComplex 1 (upperLink A {e.centroid ℝ id})).space
    rw [boundaryComplex_upperLink_singleton A hA.isCombinatorialManifoldWithBoundary hvB]
    apply (upperLink (boundaryComplex 2 A) {e.centroid ℝ id}).subset_space
      (s := {P.centroid ℝ id}) ?_ (Finset.mem_singleton_self _)
    refine ⟨{P}, ?_, Finset.singleton_nonempty _, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro r hr
        rw [Finset.mem_singleton.mp hr]
        exact hAu
      · intro r hr q hq
        rw [Finset.mem_singleton.mp hr, Finset.mem_singleton.mp hq]
        exact Or.inl subset_rfl
    · intro r hr
      rw [Finset.mem_singleton.mp hr]
      exact hlt
    · simp only [Finset.image_singleton]
  have hpq : ({e.centroid ℝ id, s.centroid ℝ id} : Finset E).centroid ℝ id ≠
      ({e.centroid ℝ id, f.centroid ℝ id} : Finset E).centroid ℝ id := by
    intro h
    have hpair := injOn_faces_of_mem_openSimplex (barycentricSubdivision K)
      (centroid_mem_openSimplex_of_mem_faces _)
      (pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K he hs (Or.inl hes))
      (pair_centroid_mem_barycentricSubdivision_of_subset_or_subset K he hf (Or.inl hef)) h
    have hm : s.centroid ℝ id ∈ ({e.centroid ℝ id, f.centroid ℝ id} : Finset E) :=
      hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hm with h | h
    · have heq := injOn_faces_of_mem_openSimplex K
        (centroid_mem_openSimplex_of_mem_faces K) hs he h
      have hc := congrArg Finset.card heq
      rw [hsc, hec] at hc
      omega
    · exact hsf (injOn_faces_of_mem_openSimplex K
        (centroid_mem_openSimplex_of_mem_faces K) hs hf (Finset.mem_singleton.mp h))
  exact boundaryComplex_interval_eq_pair_of_subset G hG hpq
    (hmark s hs hsc hAs) (hmark f hf hfc hAf)

end DifferentialGeometry.Topology.PiecewiseLinear
end CompactEdgeEndpoints

section CompactDualEdgeEndpoints

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem compactDualCutBoundary_edgeArc_eq_pair
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (i : CompactEdgeArcIndex K K)
    (s f : CompactSimplexIndex K 3)
    (hes : Incident i.1.2.1 s.1) (hef : Incident i.1.2.1 f.1)
    (hst : Incident s.1 i.1.1.1) (hft : Incident f.1 i.1.1.1)
    (hsf : s ≠ f) :
    compactDualCutBoundary M K hKM (.edgeArc i) =
      {({i.1.2.1.centroid ℝ id, s.1.centroid ℝ id} : Finset E3).centroid ℝ id,
        ({i.1.2.1.centroid ℝ id, f.1.centroid ℝ id} : Finset E3).centroid ℝ id} := by
  have hsub {a b : Finset E3} (ha : a ∈ K.faces) (hb : b ∈ K.faces)
      (hab : Incident a b) : a ⊆ b := by
    intro v hv
    have hvK := K.down_closed ha (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty _)
    exact (Geometry.SimplicialComplex.vertex_mem_convexHull_iff (K := K) hvK hb).mp (hab hv)
  let t := i.1.1
  let e := i.1.2
  let S := restrict M (convexHull ℝ (t.1 : Set E3))
  let _ : Finite S.faces := (restrict_faces_finite M _).to_subtype
  have htM := hKM t.2.1
  have hSM : S.faces ⊆ M.faces := restrict_faces_subset _ _
  have htS : t.1 ∈ S.faces := ⟨htM, subset_rfl⟩
  have hes' : e.1 ⊆ s.1 := hsub e.2.1 s.2.1 hes
  have hef' : e.1 ⊆ f.1 := hsub e.2.1 f.2.1 hef
  have hst' : s.1 ⊆ t.1 := hsub s.2.1 t.2.1 hst
  have hft' : f.1 ⊆ t.1 := hsub f.2.1 t.2.1 hft
  have heS : e.1 ∈ S.faces := (mem_restrict_convexHull_faces_iff M htM).mpr
    ⟨K.nonempty_of_mem_faces e.2.1, hes'.trans hst'⟩
  have hsS : s.1 ∈ S.faces := (mem_restrict_convexHull_faces_iff M htM).mpr
    ⟨K.nonempty_of_mem_faces s.2.1, hst'⟩
  have hfS : f.1 ∈ S.faces := (mem_restrict_convexHull_faces_iff M htM).mpr
    ⟨K.nonempty_of_mem_faces f.2.1, hft'⟩
  have hmax : ∀ r ∈ S.faces, r ⊆ t.1 :=
    fun r hr => ((mem_restrict_convexHull_faces_iff M htM).mp hr).2
  have hSball : IsPLBall 3 S.space := by
    rw [show S.space = convexHull ℝ (t.1 : Set E3) from restrict_convexHull_space htM]
    exact isPLBall_convexHull_of_affineIndependent t.1 (M.indep htM) t.2.2
  let G := @upperLink E3 _ _ (Classical.decEq E3) (dualCell S e.1 heS)
    {e.1.centroid ℝ id}
  let _ : Finite (dualCell S e.1 heS).faces := (dualCell_faces_finite S heS).to_subtype
  let _ : Finite G.faces :=
    (@upperLink_faces_finite E3 _ _ (Classical.decEq E3) _ _ _).to_subtype
  let R := (derivedNeighborhoodCell S t.1).space ∪
    ⋃ r ∈ t.1.powersetCard 3, (derivedNeighborhoodCell S r).space
  have hRS : R ⊆ S.space := union_subset (derivedNeighborhoodCell_space_subset S t.1)
    (iUnion₂_subset fun r _ => derivedNeighborhoodCell_space_subset S r)
  have htrace : compactDualCutCell M K hKM (.edgeArc i) = G.space := by
    change compactDualResidualCell M K t.1 ∩ (splittingDisk M e.1 (hKM e.2.1)).space = _
    rw [compactDualResidualCell_eq_derived_tetrahedron M K hKM t, inter_comm]
    change (splittingDisk M e.1 (hKM e.2.1)).space ∩ R = _
    calc
      _ = ((splittingDisk M e.1 (hKM e.2.1)).space ∩ S.space) ∩ R := by
        ext x
        exact ⟨fun h => ⟨⟨h.1, hRS h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      _ = (splittingDisk S e.1 heS).space ∩ R := by
        rw [splittingDisk_space_inter_subcomplex M S hSM heS]
      _ = _ := splittingDisk_inter_tetraResidual_eq_upperLink S heS htS e.2.2.1 t.2.2 hmax
  obtain ⟨B, -, hB, hball⟩ := exists_subcomplex_compactDualEdgeArc M K hKM i
  have hG : IsPLBall 1 G.space := (hB.trans htrace) ▸ hball
  obtain ⟨q, hq⟩ := hG
  have hlocal := isPLCellOn_id_of_isPLBall hq
  rw [hq.image_stdSimplexBoundary_eq_boundaryComplex G rfl] at hlocal
  have hglobal := isPLCellOn_compactDualEdgeArc M K hKM i
  rw [htrace] at hglobal
  rw [hglobal.boundary_eq hlocal]
  have hb := boundaryComplex_tetra_edge_trace_eq_pair S hSball.isCombinatorialManifoldWithBoundary
    heS hsS hfS htS e.2.2.1 s.2.2 f.2.2 t.2.2 hes' hef' hst' hft'
    (fun h => hsf (Subtype.ext h)) hmax
  have htransport := congrArg (fun d : DecidableEq E3 =>
    letI : DecidableEq E3 := d
    (@boundaryComplex E3 _ _ d 1 G).space =
      ({({e.1.centroid ℝ id, s.1.centroid ℝ id} : Finset E3).centroid ℝ id,
        ({e.1.centroid ℝ id, f.1.centroid ℝ id} : Finset E3).centroid ℝ id} : Set E3))
    (Subsingleton.elim (Classical.decEq E3) (inferInstance : DecidableEq E3))
  exact htransport.mp hb

end DifferentialGeometry.Topology.PiecewiseLinear
end CompactDualEdgeEndpoints

section CompactDualArcBoundary

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private theorem compact_subset_of_incident (K : Geometry.SimplicialComplex ℝ E3)
    {s t : Finset E3} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (h : Incident s t) : s ⊆ t := by
  intro v hv
  have hvK := K.down_closed hs (Finset.singleton_subset_iff.mpr hv)
    (Finset.singleton_nonempty v)
  exact (Geometry.SimplicialComplex.vertex_mem_convexHull_iff (K := K) hvK ht).mp (h hv)

open Classical in
private theorem compact_edge_other_vertex (e : Finset E3) (hc : e.card = 2)
    {v : E3} (hv : v ∈ e) : ∃ u, v ≠ u ∧ e = {v, u} := by
  obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (by omega : 1 < e.card) v
  have hsub : ({v, u} : Finset E3) ⊆ e :=
    Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr hu⟩
  have heq : ({v, u} : Finset E3) = e :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv.symm, hc])
  exact ⟨u, huv.symm, heq.symm⟩

open Classical in
private theorem compact_triangles_at_edge (K : Geometry.SimplicialComplex ℝ E3)
    (i : CompactEdgeArcIndex K K) :
    ∃ s f : CompactSimplexIndex K 3, s ≠ f ∧
      Incident i.1.2.1 s.1 ∧ Incident i.1.2.1 f.1 ∧
      Incident s.1 i.1.1.1 ∧ Incident f.1 i.1.1.1 ∧
      ∀ g : CompactSimplexIndex K 3,
        Incident i.1.2.1 g.1 → Incident g.1 i.1.1.1 → g = s ∨ g = f := by
  let t := i.1.1
  let e := i.1.2
  have het : e.1 ⊆ t.1 := compact_subset_of_incident K e.2.1 t.2.1 i.2
  have hc : (t.1 \ e.1).card = 2 := by
    rw [Finset.card_sdiff_of_subset het, t.2.2, e.2.2.1]
  obtain ⟨u, v, huv, hrest⟩ := Finset.card_eq_two.mp hc
  have hu : u ∈ t.1 \ e.1 := by rw [hrest]; simp
  have hv : v ∈ t.1 \ e.1 := by rw [hrest]; simp
  have hut := (Finset.mem_sdiff.mp hu).1
  have hue := (Finset.mem_sdiff.mp hu).2
  have hvt := (Finset.mem_sdiff.mp hv).1
  have hve := (Finset.mem_sdiff.mp hv).2
  have hsu : insert u e.1 ⊆ t.1 := Finset.insert_subset_iff.mpr ⟨hut, het⟩
  have hfv : insert v e.1 ⊆ t.1 := Finset.insert_subset_iff.mpr ⟨hvt, het⟩
  have hsc : (insert u e.1).card = 3 := by rw [Finset.card_insert_of_notMem hue, e.2.2.1]
  have hfc : (insert v e.1).card = 3 := by rw [Finset.card_insert_of_notMem hve, e.2.2.1]
  let s : CompactSimplexIndex K 3 :=
    ⟨insert u e.1, K.down_closed t.2.1 hsu (Finset.insert_nonempty _ _), hsc⟩
  let f : CompactSimplexIndex K 3 :=
    ⟨insert v e.1, K.down_closed t.2.1 hfv (Finset.insert_nonempty _ _), hfc⟩
  have hsf : s ≠ f := by
    intro h
    have hval : insert u e.1 = insert v e.1 := congrArg Subtype.val h
    have humem : u ∈ insert v e.1 := hval ▸ Finset.mem_insert_self u e.1
    rcases Finset.mem_insert.mp humem with huv' | hue'
    · exact huv huv'
    · exact hue hue'
  have hinc {a b : Finset E3} (hab : a ⊆ b) : Incident a b :=
    (Finset.coe_subset.mpr hab).trans (subset_convexHull ℝ _)
  refine ⟨s, f, hsf, hinc (Finset.subset_insert _ _), hinc (Finset.subset_insert _ _),
    hinc hsu, hinc hfv, ?_⟩
  intro g heg hgt
  have heg' : e.1 ⊆ g.1 := compact_subset_of_incident K e.2.1 g.2.1 heg
  have hgt' : g.1 ⊆ t.1 := compact_subset_of_incident K g.2.1 t.2.1 hgt
  have hgc : (g.1 \ e.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset heg', g.2.2, e.2.2.1]
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hgc
  have hzg : z ∈ g.1 \ e.1 := by rw [hz]; exact Finset.mem_singleton_self z
  have hzg' := (Finset.mem_sdiff.mp hzg).1
  have hze := (Finset.mem_sdiff.mp hzg).2
  have hzt : z ∈ t.1 \ e.1 := Finset.mem_sdiff.mpr ⟨hgt' hzg', hze⟩
  have hgeq : insert z e.1 = g.1 := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨hzg', heg'⟩)
    (by rw [Finset.card_insert_of_notMem hze, e.2.2.1, g.2.2])
  rw [hrest] at hzt
  rcases Finset.mem_insert.mp hzt with hzu | hzv
  · left
    apply Subtype.ext
    change g.1 = insert u e.1
    rw [← hgeq, hzu]
  · right
    apply Subtype.ext
    change g.1 = insert v e.1
    rw [← hgeq, Finset.mem_singleton.mp hzv]

open Classical in
theorem compactDualCutBoundary_faceArc_eq_iUnion_markedPoint
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (a : CompactArcIndex K K) :
    compactDualCutBoundary M K hKM (.faceArc a) =
      ⋃ (p : CompactMarkIndex K K)
        (_ : CompactCutStep (.markedPoint p) (.faceArc a)),
          compactDualCutCell M K hKM (.markedPoint p) := by
  obtain ⟨e, f, hef, hes, hfs, hwe, hwf, hall⟩ :=
    exists_compactEdgeIndex_pair_of_incident (IsSubdivision.refl K)
      ((Set.toFinite M.faces).subset hKM) a.1.1 a.1.2 a.2
  let v := a.1.2.1.centroid ℝ id
  have hvw : v ∈ a.1.2.1 := by
    rw [← singleton_centroid_eq_compactVertexIndex a.1.2]
    exact Finset.mem_singleton_self _
  obtain ⟨u, hvu, heu⟩ := compact_edge_other_vertex e.1 e.2.2.1 (hwe hvw)
  obtain ⟨z, hvz, hfz⟩ := compact_edge_other_vertex f.1 f.2.2.1 (hwf hvw)
  have hus : u ∈ a.1.1.1 :=
    compact_subset_of_incident K e.2.1 a.1.1.2.1 hes (by rw [heu]; simp)
  have hzs : z ∈ a.1.1.1 :=
    compact_subset_of_incident K f.2.1 a.1.1.2.1 hfs (by rw [hfz]; simp)
  have huz : u ≠ z := by
    intro h
    apply hef
    apply Subtype.ext
    rw [heu, hfz, h]
  let p : CompactMarkIndex K K := ⟨(a.1.1, e), hes⟩
  let q : CompactMarkIndex K K := ⟨(a.1.1, f), hfs⟩
  have hpstep : CompactCutStep (.markedPoint p) (.faceArc a) := ⟨rfl, hwe⟩
  have hqstep : CompactCutStep (.markedPoint q) (.faceArc a) := ⟨rfl, hwf⟩
  have hbd : compactDualCutBoundary M K hKM (.faceArc a) =
      compactDualCutCell M K hKM (.markedPoint p) ∪
        compactDualCutCell M K hKM (.markedPoint q) := by
    rw [compactDualCutBoundary_faceArc_eq_pair M K hKM a hus hzs hvu hvz huz,
      compactDualCutCell_markedPoint_eq_singleton M K hKM p,
      compactDualCutCell_markedPoint_eq_singleton M K hKM q]
    simp only [p, q, heu, hfz, v]
    ext x
    simp only [mem_insert_iff, mem_singleton_iff, mem_union]
  rw [hbd]
  apply Subset.antisymm
  · exact union_subset (subset_iUnion₂_of_subset p hpstep subset_rfl)
      (subset_iUnion₂_of_subset q hqstep subset_rfl)
  · refine iUnion₂_subset fun r hr => ?_
    change r.1.1 = a.1.1 ∧ a.1.2.1 ⊆ r.1.2.1 at hr
    have hin : Incident r.1.2.1 a.1.1.1 := by simpa only [hr.1] using r.2
    rcases hall r.1.2 hin hr.2 with he | hf
    · have hrp : r = p := Subtype.ext (Prod.ext hr.1 he)
      rw [hrp]
      exact subset_union_left
    · have hrq : r = q := Subtype.ext (Prod.ext hr.1 hf)
      rw [hrq]
      exact subset_union_right

open Classical in
theorem compactDualCutBoundary_edgeArc_eq_iUnion_markedPoint
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (i : CompactEdgeArcIndex K K) :
    compactDualCutBoundary M K hKM (.edgeArc i) =
      ⋃ (p : CompactMarkIndex K K)
        (_ : CompactCutStep (.markedPoint p) (.edgeArc i)),
          compactDualCutCell M K hKM (.markedPoint p) := by
  obtain ⟨s, f, hsf, hes, hef, hst, hft, hall⟩ := compact_triangles_at_edge K i
  let p : CompactMarkIndex K K := ⟨(s, i.1.2), hes⟩
  let q : CompactMarkIndex K K := ⟨(f, i.1.2), hef⟩
  have hpstep : CompactCutStep (.markedPoint p) (.edgeArc i) := ⟨rfl, hst⟩
  have hqstep : CompactCutStep (.markedPoint q) (.edgeArc i) := ⟨rfl, hft⟩
  have hbd : compactDualCutBoundary M K hKM (.edgeArc i) =
      compactDualCutCell M K hKM (.markedPoint p) ∪
        compactDualCutCell M K hKM (.markedPoint q) := by
    rw [compactDualCutBoundary_edgeArc_eq_pair M K hKM i s f hes hef hst hft hsf,
      compactDualCutCell_markedPoint_eq_singleton M K hKM p,
      compactDualCutCell_markedPoint_eq_singleton M K hKM q]
    ext x
    simp only [p, q, mem_insert_iff, mem_singleton_iff, mem_union]
  rw [hbd]
  apply Subset.antisymm
  · exact union_subset (subset_iUnion₂_of_subset p hpstep subset_rfl)
      (subset_iUnion₂_of_subset q hqstep subset_rfl)
  · refine iUnion₂_subset fun r hr => ?_
    change r.1.2 = i.1.2 ∧ Incident r.1.1.1 i.1.1.1 at hr
    have hin : Incident i.1.2.1 r.1.1.1 := by simpa only [hr.1] using r.2
    rcases hall r.1.1 hin hr.2 with hs | hf
    · have hrp : r = p := Subtype.ext (Prod.ext hs hr.1)
      rw [hrp]
      exact subset_union_left
    · have hrq : r = q := Subtype.ext (Prod.ext hf hr.1)
      rw [hrq]
      exact subset_union_right

end DifferentialGeometry.Topology.PiecewiseLinear
end CompactDualArcBoundary

section CompactDualFlagBoundary

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem compactDualCutBoundary_markedPoint_eq_empty
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (p : CompactMarkIndex K K) :
    compactDualCutBoundary M K hKM (.markedPoint p) = ∅ := by
  obtain ⟨P, r, u, -, -, -, hbd⟩ := isPLCellOn_compactDualMarkedPoint M K hKM p
  rw [hbd, stdSimplexBoundary_zero, image_empty, image_empty]

theorem compactDualCutBoundary_eq_iUnion_step
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hint : K.space ⊆ interior M.space)
    (l : CompactLabelOf K K) :
    compactDualCutBoundary M K hKM l =
      ⋃ (m : CompactLabelOf K K) (_ : CompactCutStep m l),
        compactDualCutCell M K hKM m := by
  rw [iUnion_boundedLabel]
  cases l with
  | vertexBall w =>
    simpa only [CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_vertexBall_eq_union M K hM hK hKM hint w
  | tetraBall t =>
    simpa only [CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_tetraBall_eq_union M K hKM hM t
  | splitDisk e =>
    simpa only [CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_splitDisk_eq_union M K hM hK hKM hint e
  | faceDisk s =>
    simpa only [CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_faceDisk_eq_iUnion_faceArc M K hKM s
  | patch x =>
    simpa only [CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_patch_eq_union M K hKM x
  | faceArc a =>
    simpa only [CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_faceArc_eq_iUnion_markedPoint M K hKM a
  | edgeArc i =>
    simpa only [CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_edgeArc_eq_iUnion_markedPoint M K hKM i
  | markedPoint p =>
    simpa only [CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_markedPoint_eq_empty M K hKM p
  | outerFace o =>
    simpa only [CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_outerFace_eq_union M K hM hK hKM hint o
  | outerArc q =>
    simpa only [CompactCutStep, iUnion_false, iUnion_empty, empty_union, union_empty]
      using compactDualCutBoundary_outerArc_eq_union M K hM hK hKM hint q

end DifferentialGeometry.Topology.PiecewiseLinear
end CompactDualFlagBoundary

section CompactDualCellRecognition

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isPLCellOn_compactDualCutCell
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hint : K.space ⊆ interior M.space)
    (l : CompactLabelOf K K) :
    IsPLCellOn (boundedDim l) (compactDualCutCell M K hKM l)
      (compactDualCutBoundary M K hKM l) := by
  cases l with
  | vertexBall w => exact isPLCellOn_compactDualVertexBall M K hKM hM w
  | tetraBall t => exact isPLCellOn_compactDualTetraBall M K hKM t
  | splitDisk e => exact isPLCellOn_compactDualSplitDisk M K hKM hM e
  | faceDisk s => exact isPLCellOn_compactDualFaceDisk M K hKM s
  | patch x =>
    exact isPLCellOn_of_isPLBall_restrict_space (secondDerived M)
      (isPLBall_compactDualCutCell_patch M K hKM x)
      (restrict_compactDualCutCell_space M K hKM (.patch x))
  | faceArc a => exact isPLCellOn_compactDualFaceArc M K hKM a
  | edgeArc i => exact isPLCellOn_compactDualEdgeArc M K hKM i
  | markedPoint p => exact isPLCellOn_compactDualMarkedPoint M K hKM p
  | outerFace o =>
    exact isPLCellOn_of_isPLBall_restrict_space (secondDerived M)
      (isPLBall_compactDualCutCell_outerFace M K hM hK hKM hint o)
      (restrict_compactDualCutCell_space M K hKM (.outerFace o))
  | outerArc q =>
    exact isPLCellOn_of_isPLBall_restrict_space (secondDerived M)
      (isPLBall_compactDualCutCell_outerArc M K hM hK hKM hint q)
      (restrict_compactDualCutCell_space M K hKM (.outerArc q))

end DifferentialGeometry.Topology.PiecewiseLinear
end CompactDualCellRecognition

section CellFaceOrderOfInteriors

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {Λ X : Type*} {step : Λ → Λ → Prop} {dim : Λ → ℕ} {tc tcBd : Λ → Set X}

theorem subset_iff_reflTransGen_of_disjoint_interiors
    (hdim : ∀ m l, step m l → dim m < dim l)
    (hstep : ∀ m l, step m l → tc m ⊆ tcBd l)
    (hbd : ∀ l, tcBd l ⊆ ⋃ m, ⋃ (_ : step m l), tc m)
    (hsub : ∀ l, tcBd l ⊆ tc l)
    (hne : ∀ l, (tc l \ tcBd l).Nonempty)
    (hmeet : ∀ k k', k ≠ k' → tc k ∩ tc k' ⊆ tcBd k ∪ tcBd k') {m l : Λ} :
    tc m ⊆ tc l ↔ Relation.ReflTransGen step m l := by
  constructor
  · intro hml
    obtain ⟨y, hym, hynm⟩ := hne m
    obtain ⟨k, hkl, hyk, hynk⟩ :=
      exists_reflTransGen_mem_sdiff_boundary hdim hbd l (hml hym)
    have hkm : k = m := by
      by_contra hkm
      rcases hmeet k m hkm ⟨hyk, hym⟩ with h | h
      · exact hynk h
      · exact hynm h
    exact hkm ▸ hkl
  · exact subset_of_reflTransGen_of_step hstep hsub

theorem boundary_inter_and_strict_of_disjoint_interiors
    (hdim : ∀ m l, step m l → dim m < dim l)
    (hstep : ∀ m l, step m l → tc m ⊆ tcBd l)
    (hbd : ∀ l, tcBd l ⊆ ⋃ m, ⋃ (_ : step m l), tc m)
    (hsub : ∀ l, tcBd l ⊆ tc l)
    (hne : ∀ l, (tc l \ tcBd l).Nonempty)
    (hmeet : ∀ k k', k ≠ k' → tc k ∩ tc k' ⊆ tcBd k ∪ tcBd k') :
    (∀ l, tcBd l = ⋃ m ∈ {m | tc m ⊆ tc l} \ {l}, tc m) ∧
      (∀ l m, tc l ∩ tc m = ⋃ k ∈ {k | tc k ⊆ tc l} ∩ {k | tc k ⊆ tc m}, tc k) ∧
      ∀ l m, tc m ⊆ tc l → m = l ∨ dim m < dim l := by
  have hF : ∀ l m, m ∈ {m | tc m ⊆ tc l} ↔ Relation.ReflTransGen step m l :=
    fun _ _ => subset_iff_reflTransGen_of_disjoint_interiors hdim hstep hbd hsub hne hmeet
  obtain ⟨hb, hi⟩ := boundary_eq_and_inter_eq_of_step hF hdim hstep hbd hsub hmeet
  exact ⟨hb, hi, fun l m hml =>
    eq_or_dim_lt_of_reflTransGen hdim ((hF l m).mp hml)⟩

end DifferentialGeometry.Topology.PiecewiseLinear
end CellFaceOrderOfInteriors

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem compactDualCutCell_flag_incidence
    (M K : Geometry.SimplicialComplex ℝ E3) [Finite M.faces]
    (hKM : K.faces ⊆ M.faces) (hM : IsCombinatorialManifoldWithBoundary 3 M)
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hint : K.space ⊆ interior M.space) :
    (∀ l, compactDualCutBoundary M K hKM l =
      ⋃ m ∈ faceCellsInCarrier (compactDualCutCell M K hKM) l \ {l},
        compactDualCutCell M K hKM m) ∧
    (∀ l m, compactDualCutCell M K hKM l ∩ compactDualCutCell M K hKM m =
      ⋃ k ∈ faceCellsInCarrier (compactDualCutCell M K hKM) l ∩
        faceCellsInCarrier (compactDualCutCell M K hKM) m, compactDualCutCell M K hKM k) ∧
    ∀ l m, compactDualCutCell M K hKM m ⊆ compactDualCutCell M K hKM l →
      m = l ∨ boundedDim m < boundedDim l := by
  have hbd := compactDualCutBoundary_eq_iUnion_step M K hKM hM hK hint
  have hcell := isPLCellOn_compactDualCutCell M K hKM hM hK hint
  have hstep (m l : CompactLabelOf K K) (h : CompactCutStep m l) :
      compactDualCutCell M K hKM m ⊆ compactDualCutBoundary M K hKM l := by
    rw [hbd l]
    exact subset_iUnion₂_of_subset m h subset_rfl
  exact boundary_inter_and_strict_of_disjoint_interiors compactCutStep_dim_lt hstep
    (fun l => (hbd l).subset) (fun l => (hcell l).boundary_subset)
    (fun l => (hcell l).sdiff_boundary_nonempty)
    (compactDualCutCell_inter_subset_boundaries M K hM hK hKM hint hstep)

end DifferentialGeometry.Topology.PiecewiseLinear
