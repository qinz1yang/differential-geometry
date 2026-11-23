/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.GraphCellBoundaries
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphCutFamily
public import DifferentialGeometry.Topology.PiecewiseLinear.ResidualFaceRestriction
public import DifferentialGeometry.Topology.PiecewiseLinear.ClosedStarCone
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphEdgeArcs
public import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldSubcomplexBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.SubcomplexNhdsWithin
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphBoundaryDisks
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphFaceArcs

@[expose] public section

section GraphCutIntersections
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

theorem graphSplitCell_subset_vertex_of_subset
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (w : VertexIndex 𝒦 𝒦') (e : EdgeIndex 𝒦 𝒦') (hwe : w.1 ⊆ e.1) :
    graphSplitCell 𝒦 𝒦' e ⊆ graphVertexCell 𝒦 𝒦' w := by
  classical
  obtain ⟨a, b, -, hab, heq⟩ := exists_graphSplitCell_endpoints hsub hmap e
  obtain ⟨p, hp⟩ := 𝒦'.complex.nonempty_of_mem_faces w.2.1
  have hpe : p ∈ (e.1 : Set Ea) := hwe hp
  rw [hab] at hpe
  have hequal (z : VertexIndex 𝒦 𝒦') (hpz : p ∈ z.1) : w = z := by
    apply Subtype.ext
    have hw : ({p} : Finset Ea) = w.1 := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hp) (by simp [w.2.2.1])
    have hz : ({p} : Finset Ea) = z.1 := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hpz) (by simp [z.2.2.1])
    exact hw.symm.trans hz
  rcases hpe with hpa | hpb
  · rw [hequal a hpa, heq]
    exact inter_subset_left
  · rw [hequal b hpb, heq]
    exact inter_subset_right

private noncomputable def graphFactor (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U) :
    Option (VertexIndex 𝒦 𝒦' ⊕ EdgeIndex 𝒦 𝒦') → Set M
  | none => univ
  | some (.inl w) => graphVertexCell 𝒦 𝒦' w
  | some (.inr e) => graphSplitCell 𝒦 𝒦' e

private theorem graphFactor_inter
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (a b : Option (VertexIndex 𝒦 𝒦' ⊕ EdgeIndex 𝒦 𝒦'))
    (hne : (graphFactor 𝒦 𝒦' a ∩ graphFactor 𝒦 𝒦' b).Nonempty) :
    ∃ c, graphFactor 𝒦 𝒦' a ∩ graphFactor 𝒦 𝒦' b = graphFactor 𝒦 𝒦' c ∧
      (c = none → a = none ∧ b = none) := by
  classical
  cases a with
  | none => exact ⟨b, univ_inter _, fun h => ⟨rfl, h⟩⟩
  | some a =>
    cases b with
    | none => exact ⟨some a, inter_univ _, fun h => (Option.some_ne_none _ h).elim⟩
    | some b =>
      cases a with
      | inl w =>
        cases b with
        | inl z =>
          by_cases hwz : w = z
          · subst z
            exact ⟨some (.inl w), inter_self _, fun h => (Option.some_ne_none _ h).elim⟩
          · obtain ⟨e, -, he⟩ :=
              exists_graphSplitCell_of_vertex_inter_nonempty hsub hmap w z hwz hne
            exact ⟨some (.inr e), he.symm, fun h => (Option.some_ne_none _ h).elim⟩
        | inr e =>
          have hwe := vertex_subset_edge_of_graphVertexCell_inter_splitCell_nonempty
            hsub hmap w e hne
          exact ⟨some (.inr e), inter_eq_right.mpr
            (graphSplitCell_subset_vertex_of_subset hsub hmap w e hwe),
            fun h => (Option.some_ne_none _ h).elim⟩
      | inr e =>
        cases b with
        | inl w =>
          have hwe := vertex_subset_edge_of_graphVertexCell_inter_splitCell_nonempty
            hsub hmap w e (inter_comm _ _ ▸ hne)
          exact ⟨some (.inr e), inter_eq_left.mpr
            (graphSplitCell_subset_vertex_of_subset hsub hmap w e hwe),
            fun h => (Option.some_ne_none _ h).elim⟩
        | inr f =>
          by_cases hef : e = f
          · subst f
            exact ⟨some (.inr e), inter_self _, fun h => (Option.some_ne_none _ h).elim⟩
          · exact (hne.ne_empty
              (disjoint_iff_inter_eq_empty.mp (pairwise_disjoint_graphSplitCell
                𝒦 𝒦' hef))).elim

private def residualSimplex : SimplexIndex 𝒦 3 ⊕ SimplexIndex 𝒦 4 →
    Finset Ea
  | .inl s => s.1
  | .inr t => t.1

private theorem residualSimplex_mem (r : SimplexIndex 𝒦 3 ⊕
    SimplexIndex 𝒦 4) : residualSimplex r ∈ 𝒦.complex.faces := by
  cases r with
  | inl s => exact s.2.1
  | inr t => exact t.2.1

private theorem residualSimplex_card_le (r : SimplexIndex 𝒦 3 ⊕
    SimplexIndex 𝒦 4) : (residualSimplex r).card ≤ 4 := by
  cases r with
  | inl s => exact s.2.2.le.trans (by decide)
  | inr t => exact t.2.2.le

private noncomputable def residualFactor (𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U) :
    Option (SimplexIndex 𝒦 3 ⊕ SimplexIndex 𝒦 4) → Set M
  | none => univ
  | some r => graphResidualCell 𝒦 𝒦' (residualSimplex r)

variable [T2Space M]

private theorem residualFactor_inter
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (a b : Option (SimplexIndex 𝒦 3 ⊕ SimplexIndex 𝒦 4))
    (hne : (residualFactor 𝒦 𝒦' a ∩ residualFactor 𝒦 𝒦' b).Nonempty) :
    ∃ c, residualFactor 𝒦 𝒦' a ∩ residualFactor 𝒦 𝒦' b = residualFactor 𝒦 𝒦' c ∧
      (c = none → a = none ∧ b = none) := by
  classical
  cases a with
  | none => exact ⟨b, univ_inter _, fun h => ⟨rfl, h⟩⟩
  | some a =>
    cases b with
    | none => exact ⟨some a, inter_univ _, fun h => (Option.some_ne_none _ h).elim⟩
    | some b =>
      let t := residualSimplex a ∩ residualSimplex b
      have heq : residualFactor 𝒦 𝒦' (some a) ∩ residualFactor 𝒦 𝒦' (some b) =
          graphResidualCell 𝒦 𝒦' t :=
        graphResidualCell_inter hsub hmap (residualSimplex_mem a) (residualSimplex_mem b)
      have htne : t.Nonempty := by
        by_contra ht
        rw [heq, Finset.not_nonempty_iff_eq_empty.mp ht] at hne
        simp [graphResidualCell, simplexBody] at hne
      have ht : t ∈ 𝒦.complex.faces :=
        𝒦.complex.down_closed (residualSimplex_mem a) Finset.inter_subset_left htne
      have hlo : 2 < t.card := by
        by_contra hcard
        rw [heq, graphResidualCell_eq_empty_of_card_le_two hsub hmap ht
          (Nat.le_of_not_gt hcard)] at hne
        exact hne.ne_empty rfl
      have hhi : t.card ≤ 4 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (residualSimplex_card_le a)
      have hcases : t.card = 3 ∨ t.card = 4 := by omega
      rcases hcases with hc | hc
      · exact ⟨some (.inl ⟨t, ht, hc⟩), heq, fun h => (Option.some_ne_none _ h).elim⟩
      · exact ⟨some (.inr ⟨t, ht, hc⟩), heq, fun h => (Option.some_ne_none _ h).elim⟩

private def graphTag : CutLabelOf 𝒦 𝒦' →
    Option (VertexIndex 𝒦 𝒦' ⊕ EdgeIndex 𝒦 𝒦')
  | .vertexBall w => some (.inl w)
  | .tetraBall _ => none
  | .splitDisk e => some (.inr e)
  | .faceDisk _ => none
  | .patch p => some (.inl p.1.2)
  | .faceArc a => some (.inl a.1.2)
  | .edgeArc i => some (.inr i.1.2)
  | .markedPoint p => some (.inr p.1.2)

private def residualTag : CutLabelOf 𝒦 𝒦' →
    Option (SimplexIndex 𝒦 3 ⊕ SimplexIndex 𝒦 4)
  | .vertexBall _ => none
  | .tetraBall t => some (.inr t)
  | .splitDisk _ => none
  | .faceDisk s => some (.inl s)
  | .patch p => some (.inr p.1.1)
  | .faceArc a => some (.inl a.1.1)
  | .edgeArc i => some (.inr i.1.1)
  | .markedPoint p => some (.inl p.1.1)

omit [T2Space M] in
private theorem cutFamily_eq_factors (l : CutLabelOf 𝒦 𝒦') :
    graphCutFamily 𝒦 𝒦' l =
      graphFactor 𝒦 𝒦' (graphTag l) ∩ residualFactor 𝒦 𝒦' (residualTag l) := by
  cases l <;> simp [graphCutFamily, graphTag, residualTag, graphFactor,
    residualFactor, residualSimplex, inter_comm]

omit [T2Space M] in
private theorem cutFamily_tags_ne_none (l : CutLabelOf 𝒦 𝒦') :
    ¬ (graphTag l = none ∧ residualTag l = none) := by
  cases l <;> simp [graphTag, residualTag]

private theorem exists_cutFamily_of_factors
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (a : Option (VertexIndex 𝒦 𝒦' ⊕ EdgeIndex 𝒦 𝒦'))
    (b : Option (SimplexIndex 𝒦 3 ⊕ SimplexIndex 𝒦 4))
    (hnot : ¬ (a = none ∧ b = none))
    (hne : (graphFactor 𝒦 𝒦' a ∩ residualFactor 𝒦 𝒦' b).Nonempty) :
    ∃ l, graphFactor 𝒦 𝒦' a ∩ residualFactor 𝒦 𝒦' b =
      graphCutFamily 𝒦 𝒦' l := by
  cases a with
  | none =>
    cases b with
    | none => exact (hnot ⟨rfl, rfl⟩).elim
    | some b =>
      cases b with
      | inl s => exact ⟨.faceDisk s, univ_inter _⟩
      | inr t => exact ⟨.tetraBall t, univ_inter _⟩
  | some a =>
    cases b with
    | none =>
      cases a with
      | inl w => exact ⟨.vertexBall w, inter_univ _⟩
      | inr e => exact ⟨.splitDisk e, inter_univ _⟩
    | some b =>
      cases a with
      | inl w =>
        cases b with
        | inl s =>
          have hws := (graphVertexCell_inter_simplexBody_nonempty_iff
            hsub hmap w s.2.1).mp (hne.mono (inter_subset_inter_right _
              (graphResidualCell_subset_simplexBody s.2.1)))
          exact ⟨.faceArc ⟨(s, w), hws⟩, rfl⟩
        | inr t =>
          have hwt := (graphVertexCell_inter_simplexBody_nonempty_iff
            hsub hmap w t.2.1).mp (hne.mono (inter_subset_inter_right _
              (graphResidualCell_subset_simplexBody t.2.1)))
          exact ⟨.patch ⟨(t, w), hwt⟩, inter_comm _ _⟩
      | inr e =>
        cases b with
        | inl s =>
          have hes := (graphSplitCell_inter_simplexBody_nonempty_iff
            hsub hmap e s.2.1).mp (hne.mono (inter_subset_inter_right _
              (graphResidualCell_subset_simplexBody s.2.1)))
          exact ⟨.markedPoint ⟨(s, e), hes⟩, rfl⟩
        | inr t =>
          have het := (graphSplitCell_inter_simplexBody_nonempty_iff
            hsub hmap e t.2.1).mp (hne.mono (inter_subset_inter_right _
              (graphResidualCell_subset_simplexBody t.2.1)))
          exact ⟨.edgeArc ⟨(t, e), het⟩, inter_comm _ _⟩

theorem exists_graphCutFamily_inter_eq_of_nonempty
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (l m : CutLabelOf 𝒦 𝒦')
    (hne : (graphCutFamily 𝒦 𝒦' l ∩ graphCutFamily 𝒦 𝒦' m).Nonempty) :
    ∃ k, graphCutFamily 𝒦 𝒦' l ∩ graphCutFamily 𝒦 𝒦' m =
      graphCutFamily 𝒦 𝒦' k := by
  have hne' := hne
  rw [cutFamily_eq_factors l, cutFamily_eq_factors m] at hne'
  obtain ⟨x, hx, hy⟩ := hne'
  obtain ⟨a, ha, haNone⟩ := graphFactor_inter hsub hmap (graphTag l) (graphTag m)
    ⟨x, hx.1, hy.1⟩
  obtain ⟨b, hb, hbNone⟩ := residualFactor_inter hsub hmap (residualTag l) (residualTag m)
    ⟨x, hx.2, hy.2⟩
  have heq : graphCutFamily 𝒦 𝒦' l ∩ graphCutFamily 𝒦 𝒦' m =
      graphFactor 𝒦 𝒦' a ∩ residualFactor 𝒦 𝒦' b := by
    rw [cutFamily_eq_factors l, cutFamily_eq_factors m, ← ha, ← hb]
    ext y
    simp only [mem_inter_iff]
    tauto
  have hnot : ¬ (a = none ∧ b = none) := fun h =>
    cutFamily_tags_ne_none l ⟨(haNone h.1).1, (hbNone h.2).1⟩
  obtain ⟨k, hk⟩ := exists_cutFamily_of_factors hsub hmap a b hnot (heq ▸ hne)
  exact ⟨k, heq.trans hk⟩

theorem graphCutFamily_inter_eq_iUnion_common_faces
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (l m : CutLabelOf 𝒦 𝒦') :
    graphCutFamily 𝒦 𝒦' l ∩ graphCutFamily 𝒦 𝒦' m =
      ⋃ k ∈ faceCellsInCarrier (graphCutFamily 𝒦 𝒦') l ∩
        faceCellsInCarrier (graphCutFamily 𝒦 𝒦') m, graphCutFamily 𝒦 𝒦' k := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨k, hk⟩ := exists_graphCutFamily_inter_eq_of_nonempty hsub hmap l m ⟨x, hx⟩
    exact mem_iUnion₂.mpr ⟨k, ⟨hk.symm.subset.trans inter_subset_left,
      hk.symm.subset.trans inter_subset_right⟩, hk.subset hx⟩
  · intro x hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
    exact ⟨hk.1 hxk, hk.2 hxk⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end GraphCutIntersections

section StarBoundary
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem geometricLink_subset_boundary_star_of_isPLBall
    {n : ℕ} (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary (n + 1) K) {v : E} (hv : {v} ∈ K.faces)
    (hlink : IsPLBall n (SimplicialComplex.geometricLink K {v}).space) :
    (SimplicialComplex.geometricLink K {v}).space ⊆
      (boundaryComplex (n + 1) (starComplex K v)).space := by
  classical
  let _ : Finite (starComplex K v).faces := (starComplex_faces_finite K v).to_subtype
  let _ : Finite (SimplicialComplex.geometricLink K {v}).faces :=
    ((Set.toFinite K.faces).subset (SimplicialComplex.geometricLink_le K {v})).to_subtype
  have hball : IsPLBall (n + 1) (starComplex K v).space := by
    rw [starComplex_space K v hv]
    exact hK.isPLBall_closedStar hv
  apply space_mono_of_faces_subset
  intro s hs
  obtain ⟨t, ht, hst, htcard⟩ := exists_face_superset_card_eq_of_isPLBall _ hlink hs
  obtain ⟨htne, hvt, hinst⟩ := (SimplicialComplex.mem_geometricLink_singleton K v t).mp ht
  have htB : t ∈ (boundaryComplex (n + 1) (starComplex K v)).faces := by
    refine (hball.isCombinatorialManifoldWithBoundary.mem_boundaryComplex_iff_unique_coface
      (starComplex K v) htcard).mpr ⟨v, ?_⟩
    ext w
    constructor
    · rintro ⟨hwt, hw⟩
      by_contra hwv
      have hle := hK.card_le K hw.2
      have hvw : v ∉ insert w t := by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => hwv (mem_singleton_iff.mpr h.symm), hvt⟩
      rw [Finset.card_insert_of_notMem hvw, Finset.card_insert_of_notMem hwt, htcard] at hle
      omega
    · intro hwv
      rw [mem_singleton_iff] at hwv
      subst w
      exact ⟨hvt, hinst, by rwa [Finset.insert_idem]⟩
  exact (boundaryComplex (n + 1) (starComplex K v)).down_closed htB hst
    ((SimplicialComplex.geometricLink K {v}).nonempty_of_mem_faces hs)

end DifferentialGeometry.Topology.PiecewiseLinear

end StarBoundary

section GraphEdgeDensity
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem splittingDisk_inter_residual_subset_closure_boundary_sdiff_boundary
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : L.faces ⊆ K.faces)
    {e : Finset E} (he : e ∈ L.faces) (heB : e ∈ (boundaryComplex 3 K).faces)
    (hcard : e.card = 2) (hmax : ∀ s ∈ L.faces, s.card ≤ e.card) :
    (splittingDisk K e (hL he)).space ∩ closure (K.space \ (derivedNeighborhood K L).space) ⊆
      closure ((boundaryComplex 2 (splittingDisk K e (hL he))).space \
        (boundaryComplex 3 K).space) := by
  classical
  let D := splittingDisk K e (hL he)
  let R := closure (K.space \ (derivedNeighborhood K L).space)
  let T := D.space ∩ R
  let B := boundaryComplex 3 K
  let G := restrict L B.space
  let X := barycentricSubdivision (dualCell K e (hL he))
  let c := e.centroid ℝ id
  let _ : Finite B.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  let _ : Finite (dualCell K e (hL he)).faces := (dualCell_faces_finite K (hL he)).to_subtype
  have hBS : B.faces ⊆ K.faces := boundaryComplex_faces_subset 3 K
  have hGB : G.faces ⊆ B.faces := fun f hf =>
    ((mem_restrict_faces_iff_of_faces_subset K L B hL hBS).mp hf).2
  have heG : e ∈ G.faces := ⟨he, B.convexHull_subset_space heB⟩
  have hmaxG : ∀ f ∈ G.faces, f.card ≤ e.card := fun f hf => hmax f hf.1
  have hlocal : B.space \ (derivedNeighborhood K L).space =
      B.space \ (derivedNeighborhood B G).space := by
    rw [show G = restrict L B.space from rfl,
      derivedNeighborhood_restrict_core_eq K B L hBS hL,
      ← derivedNeighborhood_space_inter_subcomplex K B L hBS]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have htrace : T ∩ B.space = (splittingDisk B e heB).space ∩
      closure (B.space \ (derivedNeighborhood B G).space) := by
    change (D.space ∩ R) ∩ B.space = _
    rw [show (D.space ∩ R) ∩ B.space = (D.space ∩ B.space) ∩ (R ∩ B.space) by
      ext x; simp only [mem_inter_iff]; tauto]
    rw [show D.space ∩ B.space = (splittingDisk B e heB).space from
      splittingDisk_space_inter_subcomplex K B hBS heB,
      show R ∩ B.space = closure (B.space \ (derivedNeighborhood K L).space) from
        closure_sdiff_derivedNeighborhood_inter_subcomplex_ambient K K B L (subset_refl _) hBS hL,
      hlocal]
  have hfinite : (T ∩ B.space).Finite := by
    rw [htrace]
    apply IsPLSphere.finite_of_zero
    rw [splittingDisk_inter_residual_eq_geometricLink B G hGB heG hmaxG]
    let _ : Finite (dualCell B e heB).faces := (dualCell_faces_finite B heB).to_subtype
    rw [isPLSphere_geometricLink_iff_of_isSubdivision
      (barycentricSubdivision_isSubdivision (dualCell B e heB))
      (singleton_centroid_mem_dualCell B heB), geometricLink_dualCell]
    exact (isCombinatorialManifold_boundaryComplex K hK).isPLSphere_upperLink B heB
      (k := 1) hcard (by omega)
  have hT : IsPLBall 1 T :=
    hK.isPLBall_splittingDisk_inter_residual K L hL he heB (k := 1) hcard hmax
  have hTlink : T = (SimplicialComplex.geometricLink X {c}).space :=
    splittingDisk_inter_residual_eq_geometricLink K L hL he hmax
  have hX : IsPLBall 2 X.space := by
    rw [show X.space = (dualCell K e (hL he)).space from
      (barycentricSubdivision_isSubdivision (dualCell K e (hL he))).space_eq]
    exact hK.isPLBall_dualCell K (hL he) (k := 1) hcard (by omega)
  have hTB : T ⊆ (boundaryComplex 2 D).space := by
    rw [hTlink]
    exact geometricLink_subset_boundary_star_of_isPLBall X hX.isCombinatorialManifoldWithBoundary
      ((barycentricSubdivision_isSubdivision (dualCell K e (hL he))).singleton_mem
        (singleton_centroid_mem_dualCell K (hL he))) (hTlink ▸ hT)
  have hdense : closure (T \ B.space) = T := by
    have heq : T \ (T ∩ B.space) = T \ B.space := by
      ext x
      simp only [mem_sdiff, mem_inter_iff]
      tauto
    rw [← heq]
    exact hT.closure_sdiff_of_finite hfinite
  exact hdense.symm.subset.trans (closure_mono (sdiff_subset_sdiff_left hTB))

end DifferentialGeometry.Topology.PiecewiseLinear

end GraphEdgeDensity

section ManifoldBoundary
open Set Filter Topology
open scoped Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

open Classical in
private theorem eq_of_isPLBall_of_boundary_subset
    {m : ℕ}
    (ih : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces],
      IsCombinatorialManifoldWithBoundary m K →
      IsCombinatorialManifoldWithBoundary m A → A.space ⊆ K.space →
      A.space ∩ closure (K.space \ A.space) =
        closure ((boundaryComplex m A).space \ (boundaryComplex m K).space))
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (LA LK : Geometry.SimplicialComplex ℝ E) [Finite LA.faces] [Finite LK.faces]
    (hLAball : IsPLBall m LA.space) (hLKball : IsPLBall m LK.space)
    (hLAK : LA.space ⊆ LK.space)
    (hbound : (boundaryComplex m LA).space ⊆ (boundaryComplex m LK).space) :
    LA.space = LK.space := by
  classical
  cases m with
  | zero =>
      obtain ⟨p, hp⟩ := isPLBall_zero_iff.mp hLAball
      obtain ⟨q, hq⟩ := isPLBall_zero_iff.mp hLKball
      rw [hp, hq] at hLAK ⊢
      have hpq : p = q := by simpa using hLAK (mem_singleton p)
      rw [hpq]
  | succ k =>
      have hLAman := hLAball.isCombinatorialManifoldWithBoundary
      have hLKman := hLKball.isCombinatorialManifoldWithBoundary
      have hM := ih (E := E) (K := LK) (A := LA) hLKman hLAman hLAK
      have hdiff : (boundaryComplex (k + 1) LA).space \
          (boundaryComplex (k + 1) LK).space = ∅ :=
        Set.sdiff_eq_empty.mpr hbound
      rw [hdiff, closure_empty] at hM
      by_contra hne
      have hU : ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space).Nonempty := by
        obtain ⟨x, hxK, hxA⟩ : ∃ x, x ∈ LK.space ∧ x ∉ LA.space := by
          by_contra h
          apply hne
          apply Subset.antisymm hLAK
          intro x hxK
          by_contra hxA
          exact h ⟨x, hxK, hxA⟩
        exact ⟨⟨x, hxK⟩, ⟨hxK, hxA⟩⟩
      have hU' : ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space) ≠ univ := by
        intro huniv
        obtain ⟨x, hx⟩ := hLAball.nonempty
        have hxU : (⟨x, hLAK hx⟩ : LK.space) ∈
            ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space) := by
          rw [huniv]
          exact mem_univ _
        exact hxU.2 hx
      have hconn : ConnectedSpace LK.space := Subtype.connectedSpace hLKball.isConnected
      obtain ⟨y, hy⟩ := (@nonempty_frontier_iff LK.space inferInstance
        hconn.toPreconnectedSpace ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space)).mpr
        ⟨hU, hU'⟩
      have hycl : (y : E) ∈ closure (LK.space \ LA.space) := by
        have himg : ((↑) : LK.space → E) '' ((↑) ⁻¹' (LK.space \ LA.space)) =
            LK.space \ LA.space := by
          ext z
          constructor
          · rintro ⟨w, hw, rfl⟩
            exact hw
          · intro hz
            exact ⟨⟨z, hz.1⟩, hz, rfl⟩
        rw [← himg]
        exact closure_subtype.mp hy.1
      have hcompl : ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space)ᶜ =
          (↑) ⁻¹' LA.space := by
        ext z
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff]
        constructor
        · intro hz
          by_contra h
          exact hz ⟨z.2, h⟩
        · intro hz h
          exact h.2 hz
      have hUeq : ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space) =
          ((↑) ⁻¹' LA.space)ᶜ := by
        rw [← hcompl, compl_compl]
      have hUopen : IsOpen ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space) := by
        rw [hUeq]
        exact (hLAball.isPolyhedron.isClosed.preimage continuous_subtype_val).isOpen_compl
      have hyU : y ∉ ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space) := by
        have h : y ∉ interior ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space) := hy.2
        rwa [hUopen.interior_eq] at h
      have hyLA : (y : E) ∈ LA.space := by
        have hyc : y ∈ ((↑) ⁻¹' (LK.space \ LA.space) : Set LK.space)ᶜ := hyU
        rwa [hcompl] at hyc
      have : (y : E) ∈ LA.space ∩ closure (LK.space \ LA.space) := ⟨hyLA, hycl⟩
      rw [hM] at this
      exact this


open Classical in
private theorem vertex_inter_residual_mem_closure_boundary_sdiff
    {m : ℕ}
    (ih : ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces],
      IsCombinatorialManifoldWithBoundary m K →
      IsCombinatorialManifoldWithBoundary m A → A.space ⊆ K.space →
      A.space ∩ closure (K.space \ A.space) =
        closure ((boundaryComplex m A).space \ (boundaryComplex m K).space))
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary (m + 1) K)
    (hA : IsCombinatorialManifoldWithBoundary (m + 1) A) (hAK : A.faces ⊆ K.faces)
    {x : E} (hxA : {x} ∈ A.faces)
    (hxR : {x} ∈ (subcomplexGeneratedBy K A.facesᶜ).faces) :
    x ∈ closure ((boundaryComplex (m + 1) A).space \ (boundaryComplex (m + 1) K).space) := by
  classical
  let B := boundaryComplex (m + 1) A
  let D := boundaryComplex (m + 1) K
  let I := restrict B D.space
  let LA := SimplicialComplex.geometricLink A {x}
  let LK := SimplicialComplex.geometricLink K {x}
  let _ : Finite B.faces := (boundaryComplex_faces_finite (m + 1) A).to_subtype
  let _ : Finite D.faces := (boundaryComplex_faces_finite (m + 1) K).to_subtype
  let _ : Finite LA.faces :=
    ((Set.toFinite A.faces).subset (geometricLink_faces_subset A {x})).to_subtype
  let _ : Finite LK.faces :=
    ((Set.toFinite K.faces).subset (geometricLink_faces_subset K {x})).to_subtype
  have hBA : B.faces ⊆ A.faces := boundaryComplex_faces_subset (m + 1) A
  have hBK : B.faces ⊆ K.faces := hBA.trans hAK
  have hDK : D.faces ⊆ K.faces := boundaryComplex_faces_subset (m + 1) K
  have hLAK : LA.space ⊆ LK.space := space_mono_of_faces_subset
    (fun _ ht => ⟨ht.1, ht.2.1, hAK ht.2.2⟩)
  have hnot := not_geometricLink_space_subset_of_mem_subcomplexGeneratedBy_compl K A hAK
    hxA hxR
  have hxspace : x ∈ A.space := A.subset_space hxA (Finset.mem_singleton_self x)
  have hxres : x ∈ closure (K.space \ A.space) := by
    rw [closure_space_sdiff_space_eq_subcomplexGeneratedBy K K A Subset.rfl hAK]
    exact (subcomplexGeneratedBy K A.facesᶜ).subset_space hxR (Finset.mem_singleton_self x)
  have hxB : x ∈ B.space := inter_closure_sdiff_space_subset_boundaryComplex K A hK hA hAK
    ⟨hxspace, hxres⟩
  by_contra hxcl
  have hDnear : D.space ∈ 𝓝[B.space] x := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hxcl)]
      with y hyB hycl
    by_contra hyD
    exact hycl (subset_closure ⟨hyB, hyD⟩)
  have hxD : x ∈ D.space := mem_of_mem_nhdsWithin hxB hDnear
  have hIspace : I.space = B.space ∩ D.space :=
    restrict_space_eq_inter_of_faces_subset K B D hBK hDK
  have hInear : I.space ∈ 𝓝[B.space] x := by
    rw [hIspace]
    exact Filter.inter_mem self_mem_nhdsWithin hDnear
  have hlink := geometricLink_eq_of_space_mem_nhdsWithin (restrict_faces_subset B D.space)
    hInear
  have hID : I.faces ⊆ D.faces := fun _ hs =>
    ((mem_restrict_faces_iff_of_faces_subset K B D hBK hDK).mp hs).2
  have hbound : (boundaryComplex m LA).space ⊆ (boundaryComplex m LK).space := by
    rw [← geometricLink_boundaryComplex, ← geometricLink_boundaryComplex, ← hlink]
    exact space_mono_of_faces_subset fun _ hs => ⟨hs.1, hs.2.1, hID hs.2.2⟩
  have hAball : IsPLBall m LA.space :=
    (isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision A A hA
      (IsSubdivision.refl _) hxA).mpr hxB
  have hKball : IsPLBall m LK.space :=
    (isPLBall_geometricLink_iff_mem_boundaryComplex_of_isSubdivision K K hK
      (IsSubdivision.refl _) (hAK hxA)).mpr hxD
  have heq := eq_of_isPLBall_of_boundary_subset (ih := ih) LA LK hAball hKball hLAK hbound
  exact hnot heq.symm.subset



open Classical in
private theorem inter_closure_aux_zero
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary 0 K)
    (hA : IsCombinatorialManifoldWithBoundary 0 A) :
    A.space ∩ closure (K.space \ A.space) =
      closure ((boundaryComplex 0 A).space \ (boundaryComplex 0 K).space) := by
  classical
  have hzero : ∀ L : Geometry.SimplicialComplex ℝ E, [Finite L.faces] →
      IsCombinatorialManifoldWithBoundary 0 L → (boundaryComplex 0 L).space = ∅ := by
    intro L _ hL
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨s, ⟨-, t, ht, -, hcard, -⟩, -⟩ := (boundaryComplex 0 L).mem_space_iff.mp hx
    have := Finset.card_pos.mpr (L.nonempty_of_mem_faces ht)
    omega
  have hzeroK := hzero K hK
  have hzeroA := hzero A hA
  rw [hzeroK, hzeroA, sdiff_empty, closure_empty]
  have hfaces_fin : K.faces.Finite := Set.toFinite _
  have hconv : ∀ s ∈ K.faces, (convexHull ℝ (s : Set E)).Finite := by
    intro s hs
    have hcard : s.card ≤ 1 := hK.card_le_one hs
    rcases Nat.eq_zero_or_pos s.card with h0 | hpos
    · have hs0 : s = ∅ := Finset.card_eq_zero.mp h0
      rw [hs0]
      simp
    · have h1 : s.card = 1 := by omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      simp
  have hfin : K.space.Finite := by
    rw [show K.space = ⋃ s ∈ K.faces, convexHull ℝ (s : Set E) by
      ext x
      simp only [mem_iUnion, exists_prop, Geometry.SimplicialComplex.mem_space_iff]]
    exact hfaces_fin.biUnion hconv
  have hcl : closure (K.space \ A.space) = K.space \ A.space :=
    (hfin.subset sdiff_subset).isClosed.closure_eq
  rw [hcl]
  exact eq_empty_iff_forall_notMem.mpr fun x hx => hx.2.2 hx.1



open Classical in
private theorem inter_closure_aux :
    ∀ (n : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces],
      IsCombinatorialManifoldWithBoundary n K →
      IsCombinatorialManifoldWithBoundary n A → A.space ⊆ K.space →
      A.space ∩ closure (K.space \ A.space) =
        closure ((boundaryComplex n A).space \ (boundaryComplex n K).space) := by
  intro n
  induction n with
  | zero =>
      intro E _ _ _ K A _ _ hK hA _hAK
      exact inter_closure_aux_zero K A hK hA
  | succ m ih =>
      intro E _ _ _ K A _ _ hK hA hAK
      classical
      apply Subset.antisymm
      · rintro x ⟨hxA, hxR⟩
        obtain ⟨R, hR, hRfin, hxRvertex⟩ := exists_isSubdivision_singleton_mem K (hAK hxA)
        let _ : Finite R.faces := hRfin.to_subtype
        obtain ⟨T, hT, hTfin, hTA⟩ := exists_isSubdivision_restrict_isSubdivision R A
          (hR.space_eq.symm ▸ hAK)
        let _ : Finite T.faces := hTfin.to_subtype
        let B := restrict T A.space
        let C := subcomplexGeneratedBy T B.facesᶜ
        let _ : Finite B.faces := (restrict_faces_finite T A.space).to_subtype
        have hBT := restrict_faces_subset T A.space
        have hxT : {x} ∈ T.faces := hT.singleton_mem hxRvertex
        have hxB : {x} ∈ B.faces := ⟨hxT, by simpa using hxA⟩
        have hCspace : C.space = closure (K.space \ A.space) := by
          rw [show C = subcomplexGeneratedBy T B.facesᶜ from rfl,
            ← closure_space_sdiff_space_eq_subcomplexGeneratedBy T T B Subset.rfl hBT,
            hTA.space_eq, hT.space_eq, hR.space_eq]
        have hxC : {x} ∈ C.faces := mem_faces_of_mem_openSimplex_of_mem_space
          (subcomplexGeneratedBy_faces_subset T B.facesᶜ) hxT (mem_openSimplex_singleton x)
          (hCspace.symm ▸ hxR)
        have hx := vertex_inter_residual_mem_closure_boundary_sdiff (ih := ih) T B
          (hK.of_isSubdivision (hT.trans hR)) (hA.of_isSubdivision hTA) hBT hxB hxC
        rwa [boundaryComplex_space_of_isSubdivision K T hK (hT.trans hR),
          boundaryComplex_space_of_isSubdivision A B hA hTA] at hx
      · let _ : Finite (boundaryComplex (m + 1) A).faces :=
          (boundaryComplex_faces_finite (m + 1) A).to_subtype
        apply closure_minimal _ ((isPolyhedron_space A).isClosed.inter isClosed_closure)
        rintro x ⟨hxB, hxKbd⟩
        refine ⟨boundaryComplex_space_subset (m + 1) A hxB, ?_⟩
        by_contra hxcl
        have hnear : A.space ∈ 𝓝[K.space] x := by
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hxcl)]
            with y hyK hycl
          by_contra hyA
          exact hycl (subset_closure ⟨hyK, hyA⟩)
        exact hxKbd ((mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K A hK hA hAK
          (boundaryComplex_space_subset (m + 1) A hxB) hnear).mp hxB)



open Classical in
theorem inter_closure_sdiff_eq_closure_boundaryComplex_sdiff {n : ℕ}
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary n K)
    (hA : IsCombinatorialManifoldWithBoundary n A) (hAK : A.space ⊆ K.space) :
    A.space ∩ closure (K.space \ A.space) =
      closure ((boundaryComplex n A).space \ (boundaryComplex n K).space) :=
  inter_closure_aux n K A hK hA hAK

end DifferentialGeometry.Topology.PiecewiseLinear

end ManifoldBoundary

section GraphPatchTraces
open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open Classical in
theorem inter_closure_sdiff_eq_closure_boundary_sdiff_three
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hA : IsCombinatorialManifoldWithBoundary 3 A) (hAK : A.space ⊆ K.space) :
    A.space ∩ closure (K.space \ A.space) =
      closure ((boundaryComplex 3 A).space \ (boundaryComplex 3 K).space) := by
  exact inter_closure_sdiff_eq_closure_boundaryComplex_sdiff K A hK hA hAK

open Classical in
private theorem closure_disk_boundary_sdiff_subset_complement_family
    (S : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) {ι : Type*} [Finite ι]
    (D : ι → Geometry.SimplicialComplex ℝ E) (hDfin : ∀ i, (D i).faces.Finite)
    (hD : ∀ i, IsPLBall 2 (D i).space) (hDS : ∀ i, (D i).space ⊆ S.space)
    (hdis : Pairwise fun i j => Disjoint (D i).space (D j).space)
    {A : Set E} (hA : IsClosed A) (i : ι) :
    closure ((boundaryComplex 2 (D i)).space \ A) ⊆
      closure (S.space \ (A ∪ ⋃ j, (D j).space)) := by
  classical
  let _ : Finite (D i).faces := (hDfin i).to_subtype
  obtain ⟨r, hr⟩ := hD i
  have hbd := hS.inter_closure_sdiff_eq_image_stdSimplexBoundary S hr (hDS i)
  rw [hr.image_stdSimplexBoundary_eq_boundaryComplex (D i) rfl] at hbd
  let O := ⋃ j : {j : ι // j ≠ i}, (D j.1).space
  have hO : IsClosed O := isClosed_iUnion_of_finite fun j => by
    let _ : Finite (D j.1).faces := (hDfin j.1).to_subtype
    exact (isPolyhedron_space (D j.1)).isClosed
  apply closure_minimal _ isClosed_closure
  rintro x ⟨hxB, hxA⟩
  have hxD := boundaryComplex_space_subset 2 (D i) hxB
  have hxO : x ∉ O := by
    intro hx
    obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (hdis j.2.symm) hxD hxj
  have hxcl : x ∈ closure (S.space \ (D i).space) := (hbd.symm ▸ hxB).2
  have hxlocal := (hA.isOpen_compl.inter hO.isOpen_compl).inter_closure
    ⟨⟨hxA, hxO⟩, hxcl⟩
  apply closure_mono (fun y hy => ?_) hxlocal
  refine ⟨hy.2.1, ?_⟩
  rintro (hyA | hyD)
  · exact hy.1.1 hyA
  · obtain ⟨j, hyj⟩ := mem_iUnion.mp hyD
    by_cases hji : j = i
    · exact hy.2.2 (hji ▸ hyj)
    · exact hy.1.2 (mem_iUnion.mpr ⟨⟨j, hji⟩, hyj⟩)

open Classical in
theorem graphDualCell_free_boundary_subset_residual
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : L.faces ⊆ K.faces)
    (hcard : ∀ s ∈ L.faces, s.card ≤ 2) {v : E} (hv : {v} ∈ L.faces) :
    closure ((boundaryComplex 3 (graphDualCell K L v)).space \
      (((graphDualCell K L v).space ∩ (boundaryComplex 3 K).space) ∪
        ⋃ e : {e : Finset E // e ∈ L.faces ∧ e.card = 2 ∧ v ∈ e},
          (splittingDisk K e.1 (hL e.2.1)).space)) ⊆
      (graphDualCell K L v).space ∩ closure (K.space \ (derivedNeighborhood K L).space) := by
  classical
  let C := graphDualCell K L v
  let N := derivedNeighborhood K L
  let _ : Finite C.faces := (graphDualCell_faces_finite K L v).to_subtype
  let _ : Finite L.faces := ((Set.toFinite K.faces).subset hL).to_subtype
  let V := {w : E // {w} ∈ L.faces ∧ w ≠ v}
  have hVfin : {w : E | {w} ∈ L.faces ∧ w ≠ v}.Finite :=
    (SimplicialComplex.finite_vertices L).subset fun _ hw => hw.1
  let _ : Finite V := hVfin.to_subtype
  let O := ⋃ w : V, (graphDualCell K L w.1).space
  have hOc : IsClosed O := isClosed_iUnion_of_finite fun w => by
    let _ : Finite (graphDualCell K L w.1).faces :=
      (graphDualCell_faces_finite K L w.1).to_subtype
    exact (isPolyhedron_space _).isClosed
  have hC : IsPLBall 3 C.space := hK.isPLBall_graphDualCell K L hL hcard hv
  have hCK : C.space ⊆ K.space :=
    (graphDualCell_space_subset K L v).trans (derivedNeighborhood_space_subset K L)
  have hcover : N.space ⊆ C.space ∪ O := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp ((iUnion_graphDualCell_space K L hL).symm ▸ hx)
    by_cases hwv : w = v
    · exact Or.inl (show x ∈ (graphDualCell K L v).space from hwv ▸ hxw)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨w, hw, hwv⟩, hxw⟩)
  apply closure_minimal _ ((isPolyhedron_space C).isClosed.inter isClosed_closure)
  rintro x ⟨hxB, hxD⟩
  have hxC := boundaryComplex_space_subset 3 C hxB
  have hxKbd : x ∉ (boundaryComplex 3 K).space := fun hx => hxD (Or.inl ⟨hxC, hx⟩)
  have hxO : x ∉ O := by
    intro hx
    obtain ⟨w, hxw⟩ := mem_iUnion.mp hx
    have hvw : v ≠ w.1 := Ne.symm w.2.2
    have he : {v, w.1} ∈ L.faces := by
      by_contra he
      have hem := graphDualCell_space_inter_eq_empty K L hL hcard hv w.2.1 hvw he
      have hi : x ∈ (graphDualCell K L v).space ∩ (graphDualCell K L w.1).space :=
        ⟨hxC, hxw⟩
      rw [hem] at hi
      exact hi
    have hxE := (graphDualCell_space_inter K L hL hcard hvw he).subset ⟨hxC, hxw⟩
    exact hxD (Or.inr (mem_iUnion.mpr
      ⟨⟨{v, w.1}, he, Finset.card_pair hvw, Finset.mem_insert_self _ _⟩, hxE⟩))
  refine ⟨hxC, ?_⟩
  by_contra hxR
  have hNnear : N.space ∈ 𝓝[K.space] x := by
    have hO := isClosed_closure.isOpen_compl.mem_nhds hxR
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hO] with y hyK hyO
    by_contra hyN
    exact hyO (subset_closure ⟨hyK, hyN⟩)
  have hCnear : C.space ∈ 𝓝[K.space] x := by
    filter_upwards [hNnear, mem_nhdsWithin_of_mem_nhds (hOc.isOpen_compl.mem_nhds hxO)]
      with y hyN hyO
    exact (hcover hyN).resolve_right hyO
  exact hxKbd ((mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K C hK
    hC.isCombinatorialManifoldWithBoundary hCK hxC hCnear).mp hxB)

open Classical in
theorem graphDualCell_inter_residual_subset_boundary
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : L.faces ⊆ K.faces)
    (hcard : ∀ s ∈ L.faces, s.card ≤ 2) {v : E} (hv : {v} ∈ L.faces) :
    (graphDualCell K L v).space ∩ closure (K.space \ (derivedNeighborhood K L).space) ⊆
      (boundaryComplex 3 (graphDualCell K L v)).space := by
  let C := graphDualCell K L v
  let _ : Finite C.faces := (graphDualCell_faces_finite K L v).to_subtype
  have hC := hK.isPLBall_graphDualCell K L hL hcard hv
  have hCN := graphDualCell_space_subset K L v
  exact (inter_subset_inter_right C.space (closure_mono (sdiff_subset_sdiff_right hCN))).trans
    (inter_closure_sdiff_subset_boundaryComplex K C hK hC.isCombinatorialManifoldWithBoundary
      (hCN.trans (derivedNeighborhood_space_subset K L)))

open Classical in
private theorem graphDualCell_inter_residual_eq_free_boundary_of_split_density
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hL : L.faces ⊆ K.faces)
    (hcard : ∀ s ∈ L.faces, s.card ≤ 2) {v : E} (hv : {v} ∈ L.faces)
    (hden : ∀ e : {e : Finset E // e ∈ L.faces ∧ e.card = 2 ∧ v ∈ e},
      (splittingDisk K e.1 (hL e.2.1)).space ∩
          closure (K.space \ (derivedNeighborhood K L).space) ⊆
        closure ((boundaryComplex 2 (splittingDisk K e.1 (hL e.2.1))).space \
          (boundaryComplex 3 K).space)) :
    (graphDualCell K L v).space ∩ closure (K.space \ (derivedNeighborhood K L).space) =
      closure ((boundaryComplex 3 (graphDualCell K L v)).space \
        (((graphDualCell K L v).space ∩ (boundaryComplex 3 K).space) ∪
          ⋃ e : {e : Finset E // e ∈ L.faces ∧ e.card = 2 ∧ v ∈ e},
            (splittingDisk K e.1 (hL e.2.1)).space)) := by
  classical
  let C := graphDualCell K L v
  let S := boundaryComplex 3 C
  let I := {e : Finset E // e ∈ L.faces ∧ e.card = 2 ∧ v ∈ e}
  let D : I → Geometry.SimplicialComplex ℝ E := fun e => splittingDisk K e.1 (hL e.2.1)
  let _ : Finite C.faces := (graphDualCell_faces_finite K L v).to_subtype
  let _ : Finite S.faces := (boundaryComplex_faces_finite 3 C).to_subtype
  let _ : Finite (boundaryComplex 3 K).faces :=
    (boundaryComplex_faces_finite 3 K).to_subtype
  have hIfin : {e : Finset E | e ∈ L.faces ∧ e.card = 2 ∧ v ∈ e}.Finite :=
    (Set.toFinite K.faces).subset fun _ he => hL he.1
  let _ : Finite I := hIfin.to_subtype
  have hDfin (e : I) : (D e).faces.Finite := splittingDisk_faces_finite K (hL e.2.1)
  have hC : IsPLBall 3 C.space := hK.isPLBall_graphDualCell K L hL hcard hv
  have hS : IsCombinatorialManifold 2 S :=
    isCombinatorialManifold_boundaryComplex C hC.isCombinatorialManifoldWithBoundary
  have hD (e : I) : IsPLBall 2 (D e).space :=
    hK.isPLBall_splittingDisk K (hL e.2.1) e.2.2.1 (by omega)
  have hDS (e : I) : (D e).space ⊆ S.space :=
    hK.splittingDisk_subset_boundary_graphDualCell K L hL hcard e.2.1 e.2.2.1 e.2.2.2
  have hdis : Pairwise fun e f : I => Disjoint (D e).space (D f).space := by
    intro e f hef
    exact disjoint_splittingDisk_space K (hL e.2.1) (hL f.2.1)
      (fun heq => hef (Subtype.ext heq)) (e.2.2.1.trans f.2.2.1.symm)
  have hfree : S.space \ ((boundaryComplex 3 K).space ∪ ⋃ e : I, (D e).space) =
      S.space \ ((C.space ∩ (boundaryComplex 3 K).space) ∪ ⋃ e : I, (D e).space) := by
    ext x
    constructor
    · exact fun hx => ⟨hx.1, fun hx' => hx.2 (hx'.imp And.right id)⟩
    · rintro ⟨hxS, hx⟩
      exact ⟨hxS, fun hx' => hx (hx'.imp
        (fun hxB => ⟨boundaryComplex_space_subset 3 C hxS, hxB⟩) id)⟩
  apply Subset.antisymm _ (graphDualCell_free_boundary_subset_residual K L hK hL hcard hv)
  rintro x ⟨hxC, hxR⟩
  change x ∈ closure (S.space \ ((C.space ∩ (boundaryComplex 3 K).space) ∪
    ⋃ e : I, (D e).space))
  rw [← hfree]
  by_cases hxD : x ∈ ⋃ e : I, (D e).space
  · obtain ⟨e, hxe⟩ := mem_iUnion.mp hxD
    exact closure_disk_boundary_sdiff_subset_complement_family S hS D hDfin hD hDS hdis
      (isPolyhedron_space (boundaryComplex 3 K)).isClosed e (hden e ⟨hxe, hxR⟩)
  · have hxcl : x ∈ closure (S.space \ (boundaryComplex 3 K).space) := by
      rw [← inter_closure_sdiff_eq_closure_boundary_sdiff_three K C hK
        hC.isCombinatorialManifoldWithBoundary
          ((graphDualCell_space_subset K L v).trans (derivedNeighborhood_space_subset K L))]
      exact ⟨hxC, closure_mono
        (sdiff_subset_sdiff_right (graphDualCell_space_subset K L v)) hxR⟩
    have hclosed : IsClosed (⋃ e : I, (D e).space) := isClosed_iUnion_of_finite fun e => by
      let _ : Finite (D e).faces := (hDfin e).to_subtype
      exact (isPolyhedron_space (D e)).isClosed
    have hxlocal := hclosed.isOpen_compl.inter_closure ⟨hxD, hxcl⟩
    apply closure_mono (fun y hy => ?_) hxlocal
    exact ⟨hy.2.1, fun h => h.elim hy.2.2 hy.1⟩

open Classical in
theorem graphDualCell_inter_residual_eq_free_boundary
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hL : L.faces ⊆ (boundaryComplex 3 K).faces)
    (hcard : ∀ s ∈ L.faces, s.card ≤ 2) {v : E} (hv : {v} ∈ L.faces) :
    (graphDualCell K L v).space ∩ closure (K.space \ (derivedNeighborhood K L).space) =
      closure ((boundaryComplex 3 (graphDualCell K L v)).space \
        (((graphDualCell K L v).space ∩ (boundaryComplex 3 K).space) ∪
          ⋃ e : {e : Finset E // e ∈ L.faces ∧ e.card = 2 ∧ v ∈ e},
            (splittingDisk K e.1 (boundaryComplex_faces_subset 3 K (hL e.2.1))).space)) := by
  have hLK := hL.trans (boundaryComplex_faces_subset 3 K)
  apply graphDualCell_inter_residual_eq_free_boundary_of_split_density K L hK hLK hcard hv
  intro e
  exact splittingDisk_inter_residual_subset_closure_boundary_sdiff_boundary K L hK hLK
    e.2.1 (hL e.2.1) e.2.2.1 (fun s hs => e.2.2.1.symm ▸ hcard s hs)

open Classical in
theorem IsCombinatorialManifoldWithBoundary.isPLBall_graphDualCell_inter_residual
    (K L : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hL : L.faces ⊆ (boundaryComplex 3 K).faces)
    (hcard : ∀ s ∈ L.faces, s.card ≤ 2) {v : E} (hv : {v} ∈ L.faces) :
    IsPLBall 2 ((graphDualCell K L v).space ∩
      closure (K.space \ (PiecewiseLinear.derivedNeighborhood K L).space)) := by
  classical
  let I := {e : Finset E // e ∈ L.faces ∧ e.card = 2 ∧ v ∈ e}
  have hIfin : {e : Finset E | e ∈ L.faces ∧ e.card = 2 ∧ v ∈ e}.Finite :=
    (Set.toFinite K.faces).subset fun _ he => boundaryComplex_faces_subset 3 K (hL he.1)
  let _ : Finite I := hIfin.to_subtype
  let _ : Fintype I := Fintype.ofFinite I
  rw [graphDualCell_inter_residual_eq_free_boundary K L hK hL hcard hv]
  simpa only [Finset.mem_univ, iUnion_true] using
    hK.isPLBall_graphDualCell_free_boundary K L hL hcard hv (Finset.univ : Finset I)

end DifferentialGeometry.Topology.PiecewiseLinear

end GraphPatchTraces

section PLCellOnDimensionOrder
open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem IsPLBall.dim_le_of_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n m : ℕ} {P Q : Set E} (hP : IsPLBall n P) (hQ : IsPLBall m Q) (hPQ : P ⊆ Q) :
    n ≤ m := by
  classical
  obtain ⟨K, hKfin, hKQ⟩ := hQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  obtain ⟨R, hRK, hRfin, hPcov⟩ := exists_isSubdivision_subcomplexes K
    (fun _ : Unit => P) (fun _ => hP.isPolyhedron) (fun _ => hPQ.trans hKQ.symm.subset)
  let _ : Finite R.faces := hRfin.to_subtype
  let S := restrict R P
  let _ : Finite S.faces := ((Set.toFinite R.faces).subset (restrict_faces_subset R P)).to_subtype
  have hSP : S.space = P := restrict_space_of_eq_biUnion R P (hPcov ())
  have hS : IsPLBall n S.space := hSP.symm ▸ hP
  have hR : IsPLBall m R.space := (hRK.space_eq.trans hKQ).symm ▸ hQ
  obtain ⟨x, hx⟩ := hS.nonempty
  obtain ⟨s, hs, -⟩ := S.mem_space_iff.mp hx
  obtain ⟨t, ht, -, hcard⟩ := exists_face_superset_card_eq_of_isPLBall S hS hs
  have hle := card_le_of_isPLBall R hR ((restrict_faces_subset R P) ht)
  omega

theorem IsPLCellOn.dim_le_of_subset
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {n m : ℕ} {S SB T TB : Set M} (hS : IsPLCellOn n S SB) (hT : IsPLCellOn m T TB)
    (hST : S ⊆ T) : n ≤ m := by
  obtain ⟨P, r, u, hr, hu, rfl, -⟩ := hS
  obtain ⟨Q, s, v, hs, hv, rfl, -⟩ := hT
  have hP : IsPLBall n P := ⟨r, hr⟩
  have hQ : IsPLBall m Q := ⟨s, hs⟩
  have hf := hu.isPLHomeomorphOn_invFunOn_comp hP.isPolyhedron hv hST
  apply (hP.of_isPLHomeomorphOn hf).dim_le_of_subset hQ
  rintro _ ⟨x, hx, rfl⟩
  exact hv.injOn.bijOn_image.surjOn.mapsTo_invFunOn (hST ⟨x, hx, rfl⟩)

end DifferentialGeometry.Topology.PiecewiseLinear

end PLCellOnDimensionOrder

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

open Classical in
theorem exists_isPLCellOn_graphVertexCell_inter_residualTetrahedron
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (t : SimplexIndex 𝒦 4) (w : VertexIndex 𝒦 𝒦')
    (hwt : Incident w.1 t.1) :
    ∃ B, IsPLCellOn 2 (graphVertexCell 𝒦 𝒦' w ∩
      graphResidualCell 𝒦 𝒦' t.1) B := by
  classical
  let S₀ := simplexComplex t.1 (𝒦.complex.indep t.2.1)
  let B₀ := simplexBoundary t.1 (𝒦.complex.indep t.2.1)
  let S := restrict 𝒦'.complex (convexHull ℝ (t.1 : Set Ea))
  let L := restrict 𝒦'.complex (𝒦'.map ⁻¹' graphSkeletonSpace 𝒦)
  let L₀ := restrict 𝒦.complex (𝒦.map ⁻¹' graphSkeletonSpace 𝒦)
  let G := restrict L S.space
  have hS₀space : S₀.space = convexHull ℝ (t.1 : Set Ea) :=
    simplexComplex_space _ _ (𝒦.complex.nonempty_of_mem_faces t.2.1)
  have hS₀K : S₀.faces ⊆ 𝒦.complex.faces :=
    fun _ ht => 𝒦.complex.down_closed t.2.1 ht.2 ht.1
  have hSsub : IsSubdivision S S₀ := by
    simpa only [hS₀space] using hsub.restrict S₀ hS₀K
  have hSspace : S.space = convexHull ℝ (t.1 : Set Ea) := hSsub.space_eq.trans hS₀space
  have hS₀ : IsPLBall 3 S₀.space := hS₀space.symm ▸
    isPLBall_convexHull_of_affineIndependent t.1 (𝒦.complex.indep t.2.1) t.2.2
  have hS : IsPLBall 3 S.space := hSsub.space_eq.symm ▸ hS₀
  let _ : Finite S₀.faces := (simplexComplex_faces_finite _ _).to_subtype
  let _ : Finite S.faces := (𝒦'.restrict_faces_finite_of_isCompact
    (t.1.finite_toSet.isCompact_convexHull ℝ)
      ((𝒦.complex.convexHull_subset_space t.2.1).trans hsub.space_eq.symm.subset)).to_subtype
  have hSbd : (boundaryComplex 3 S).space = B₀.space := by
    rw [boundaryComplex_space_of_isSubdivision S₀ S hS₀.isCombinatorialManifoldWithBoundary
      hSsub, show boundaryComplex 3 S₀ = B₀ from
        boundaryComplex_simplexComplex (𝒦.complex.indep t.2.1) t.2.2]
  have hcore := isSubdivision_restrict_preimage_graphSkeletonSpace hsub hmap
  have hGS : G.faces ⊆ S.faces := fun f hf =>
    ((mem_restrict_faces_iff_of_faces_subset 𝒦'.complex L S
      (restrict_faces_subset _ _) (restrict_faces_subset _ _)).mp hf).2
  have hGB : G.faces ⊆ (boundaryComplex 3 S).faces := by
    intro f hf
    have hfS := hGS hf
    have hcen : f.centroid ℝ id ∈ convexHull ℝ (f : Set Ea) :=
      f.centroid_mem_convexHull (S.nonempty_of_mem_faces hfS)
    have hxL : f.centroid ℝ id ∈ L₀.space := hcore.space_eq ▸
      L.convexHull_subset_space hf.1 hcen
    obtain ⟨q, hq, hxq⟩ := L₀.mem_space_iff.mp hxL
    obtain ⟨hqK, hqcard⟩ := (mem_restrict_preimage_graphSkeletonSpace_iff 𝒦).mp hq
    have hxqt : f.centroid ℝ id ∈ convexHull ℝ ((q ∩ t.1 : Finset Ea) : Set Ea) := by
      rw [Finset.coe_inter, ← 𝒦.complex.convexHull_inter_convexHull hqK t.2.1]
      exact ⟨hxq, hfS.2 hcen⟩
    have hqne : (q ∩ t.1).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h] at hxqt
      simp only [Finset.coe_empty, convexHull_empty, mem_empty_iff_false] at hxqt
    have hqB : q ∩ t.1 ∈ B₀.faces := by
      refine ⟨Finset.inter_subset_right, hqne, ?_⟩
      intro heq
      have hle := Finset.card_le_card (Finset.inter_subset_left : q ∩ t.1 ⊆ q)
      rw [heq, t.2.2] at hle
      omega
    apply mem_faces_of_mem_openSimplex_of_mem_space (boundaryComplex_faces_subset 3 S) hfS
      (centroid_mem_openSimplex (S.nonempty_of_mem_faces hfS))
    rw [hSbd]
    exact B₀.convexHull_subset_space hqB hxqt
  have hcard : ∀ f ∈ G.faces, f.card ≤ 2 := fun f hf =>
    hcore.card_le (fun q hq => ((mem_restrict_preimage_graphSkeletonSpace_iff 𝒦).mp hq).2)
      hf.1
  let v := w.1.centroid ℝ id
  have hvS : {v} ∈ S.faces := by
    rw [show ({v} : Finset Ea) = w.1 from (vertexIndex_eq_singleton_centroid w).symm]
    exact ⟨w.2.1, convexHull_min hwt (convex_convexHull ℝ (t.1 : Set Ea))⟩
  have hvG : {v} ∈ G.faces :=
    ⟨singleton_centroid_mem_graphCore w, hSspace.symm ▸ hvS.2⟩
  have hball := hS.isCombinatorialManifoldWithBoundary.isPLBall_graphDualCell_inter_residual
    S G hGB hcard hvG
  have hres : closure (convexHull ℝ (t.1 : Set Ea) \
      (derivedNeighborhood 𝒦'.complex L).space) =
      closure (S.space \ (derivedNeighborhood S G).space) := by
    congr 1
    rw [show G = restrict L S.space from rfl,
      derivedNeighborhood_restrict_core_eq 𝒦'.complex S L
        (restrict_faces_subset _ _) (restrict_faces_subset _ _),
      ← derivedNeighborhood_space_inter_subcomplex 𝒦'.complex S L (restrict_faces_subset _ _),
      hSspace]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  let C := closure (convexHull ℝ (t.1 : Set Ea) \
    (derivedNeighborhood 𝒦'.complex L).space)
  have hCS : C ⊆ S.space := hSspace.symm ▸
    closure_minimal sdiff_subset (t.1.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hCK : C ⊆ 𝒦'.complex.space :=
    hCS.trans (space_mono_of_faces_subset (restrict_faces_subset _ _))
  have hvertex : (graphDualCell 𝒦'.complex L v).space ⊆ 𝒦'.complex.space :=
    (graphDualCell_space_subset _ _ _).trans (derivedNeighborhood_space_subset _ _)
  have hraw : IsPLBall 2 ((graphDualCell 𝒦'.complex L v).space ∩ C) := by
    rw [← inter_eq_right.mpr hCS, ← inter_assoc,
      graphDualCell_space_inter_subcomplex 𝒦'.complex S L (restrict_faces_subset _ _) hvS]
    have hg : graphDualCell S G v = graphDualCell S L v :=
      graphDualCell_restrict_core_eq 𝒦'.complex S L
        (restrict_faces_subset _ _) (restrict_faces_subset _ _) v
    rw [hg] at hball
    simpa only [C, hres] using hball
  obtain ⟨Bd, hBd⟩ := 𝒦'.exists_isPLCellOn_image (inter_subset_left.trans hvertex) (by omega)
    hraw
  rw [𝒦'.bijOn.injOn.image_inter hvertex hCK,
    image_closure_sdiff_derivedNeighborhood_eq_graphResidualCell hsub hmap t.2.1] at hBd
  exact ⟨Bd, hBd⟩

open Classical in
theorem graphCutFamily_subset_strict_on_patches
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (p : PatchIndex 𝒦 𝒦') (l : CutLabelOf 𝒦 𝒦')
    (h : graphCutFamily 𝒦 𝒦' (.patch p) ⊆ graphCutFamily 𝒦 𝒦' l) :
    (.patch p : CutLabelOf 𝒦 𝒦') = l ∨ 2 < dim l := by
  classical
  let P := graphCutFamily 𝒦 𝒦' (.patch p)
  let C := graphVertexCell 𝒦 𝒦'
  let R := graphResidualCell 𝒦 𝒦'
  let E := graphSplitCell 𝒦 𝒦'
  obtain ⟨Bd, hP⟩ := exists_isPLCellOn_graphVertexCell_inter_residualTetrahedron
    hsub hmap p.1.1 p.1.2 p.2
  have hcell : IsPLCellOn 2 P Bd := by
    simpa only [P, graphCutFamily, inter_comm] using hP
  have hPC : P ⊆ C p.1.2 := inter_subset_right
  have hPR : P ⊆ R p.1.1.1 := inter_subset_left
  have hPE : ∀ e, ¬ P ⊆ E e := by
    intro e hPE
    have het : Incident e.1 p.1.1.1 := by
      by_contra hnot
      obtain ⟨x, hx⟩ := hcell.nonempty
      have hx' : x ∈ R p.1.1.1 ∩ E e := ⟨hPR hx, hPE hx⟩
      rw [graphResidualCell_inter_split_eq_empty_of_not_incident
        hsub hmap p.1.1.2.1 e hnot] at hx'
      exact hx'
    obtain ⟨B, hB⟩ := exists_isPLCellOn_graphSplitCell_inter_residualTetrahedron
      hsub hmap p.1.1 e het
    have hdim := hcell.dim_le_of_subset hB (subset_inter hPE hPR)
    omega
  have hPF : ∀ s : SimplexIndex 𝒦 3, ¬ P ⊆ R s.1 := by
    intro s hPF
    have hws : Incident p.1.2.1 s.1 := by
      by_contra hnot
      obtain ⟨x, hx⟩ := hcell.nonempty
      have hx' : x ∈ R s.1 ∩ C p.1.2 := ⟨hPF hx, hPC hx⟩
      rw [graphResidualCell_inter_vertex_eq_empty_of_not_incident
        hsub hmap s.2.1 p.1.2 hnot] at hx'
      exact hx'
    obtain ⟨B, hB⟩ := exists_isPLCellOn_graphVertexCell_inter_residualTriangle
      hsub hmap s p.1.2 hws
    have hdim := hcell.dim_le_of_subset hB (subset_inter hPC hPF)
    omega
  have hPV : ∀ w, P ⊆ C w → p.1.2 = w := by
    intro w hPw
    by_contra hne
    obtain ⟨x, hx⟩ := hcell.nonempty
    obtain ⟨e, -, he⟩ := exists_graphSplitCell_of_vertex_inter_nonempty
      hsub hmap p.1.2 w hne ⟨x, hPC hx, hPw hx⟩
    apply hPE e
    change P ⊆ graphSplitCell 𝒦 𝒦' e
    rw [he]
    exact subset_inter hPC hPw
  have hPT : ∀ t : SimplexIndex 𝒦 4, P ⊆ R t.1 → p.1.1 = t := by
    intro t hPt
    by_contra hne
    let q := p.1.1.1 ∩ t.1
    have hPq : P ⊆ R q :=
      (subset_inter hPR hPt).trans (graphResidualCell_inter hsub hmap
        p.1.1.2.1 t.2.1).subset
    have hqneq : q ≠ p.1.1.1 := by
      intro heq
      have hst : p.1.1.1 ⊆ t.1 := heq ▸ Finset.inter_subset_right
      exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hst
        (by rw [p.1.1.2.2, t.2.2])))
    have hqcard : q.card ≤ 3 := by
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, hqneq⟩)
      change q.card < p.1.1.1.card at hlt
      rw [p.1.1.2.2] at hlt
      omega
    rcases q.eq_empty_or_nonempty with hq | hq
    · obtain ⟨x, hx⟩ := hcell.nonempty
      have hx' := hPq hx
      simp only [hq, R, graphResidualCell, simplexBody, Finset.coe_empty,
        convexHull_empty, image_empty, empty_sdiff, closure_empty, mem_empty_iff_false] at hx'
    · have hqK : q ∈ 𝒦.complex.faces :=
        𝒦.complex.down_closed p.1.1.2.1 Finset.inter_subset_left hq
      by_cases hqsmall : q.card ≤ 2
      · obtain ⟨x, hx⟩ := hcell.nonempty
        have hx' := hPq hx
        change x ∈ graphResidualCell 𝒦 𝒦' q at hx'
        rw [graphResidualCell_eq_empty_of_card_le_two hsub hmap hqK hqsmall] at hx'
        exact hx'
      · exact hPF ⟨q, hqK, by omega⟩ hPq
  cases l with
  | vertexBall w => exact Or.inr (by simp only [dim]; omega)
  | tetraBall t => exact Or.inr (by simp only [dim]; omega)
  | splitDisk e => exact (hPE e h).elim
  | faceDisk s => exact (hPF s h).elim
  | patch q =>
      have ht := hPT q.1.1 (h.trans inter_subset_left)
      have hw := hPV q.1.2 (h.trans inter_subset_right)
      exact Or.inl (congrArg Label.patch (Subtype.ext (Prod.ext ht hw)))
  | faceArc a => exact (hPF a.1.1 (h.trans inter_subset_right)).elim
  | edgeArc a => exact (hPE a.1.2 (h.trans inter_subset_right)).elim
  | markedPoint a => exact (hPE a.1.2 (h.trans inter_subset_left)).elim

end DifferentialGeometry.Topology.PiecewiseLinear
