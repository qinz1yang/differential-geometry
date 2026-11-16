/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.GraphCutFamily
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphMarkedPoints
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellInterior
public import DifferentialGeometry.Topology.PiecewiseLinear.ResidualFaceRestriction
public import DifferentialGeometry.Topology.PiecewiseLinear.TargetRecognitionOfTiling

@[expose] public section

open Set Function Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

theorem IsPLCellOn.not_subset_of_lower_dimension
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {A AB B BB : Set M} {d : ℕ} (hA : IsPLCellOn 3 A AB) (hB : IsPLCellOn d B BB)
    (hd : d < 3) : ¬ A ⊆ B := by
  intro hAB
  have hi : interior A = ∅ := subset_empty_iff.mp
    ((interior_mono hAB).trans (hB.interior_eq_empty_of_lt hd).subset)
  have hAcl : A ⊆ closure (interior A) := hA.subset_closure_interior
  rw [hi, closure_empty] at hAcl
  exact hA.nonempty.ne_empty (subset_empty_iff.mp hAcl)

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

theorem graphVertexCell_subset_iff
    (w z : VertexIndex 𝒦 𝒦') :
    graphVertexCell 𝒦 𝒦' w ⊆ graphVertexCell 𝒦 𝒦' z ↔ w = z := by
  classical
  constructor
  · intro hsub
    let L := restrict 𝒦'.complex (𝒦'.map ⁻¹' graphSkeletonSpace 𝒦)
    let v := w.1.centroid ℝ id
    let u := z.1.centroid ℝ id
    have hv : {v} ∈ L.faces := singleton_centroid_mem_graphCore w
    have hu : {u} ∈ L.faces := singleton_centroid_mem_graphCore z
    have hx := hsub (mem_image_of_mem 𝒦'.map
      (mem_graphDualCell_space_of_singleton_mem 𝒦'.complex L (restrict_faces_subset _ _) hv))
    obtain ⟨p, hp, hpv⟩ := hx
    have hpK := derivedNeighborhood_space_subset 𝒦'.complex L
      (graphDualCell_space_subset 𝒦'.complex L u hp)
    have hvK : v ∈ 𝒦'.complex.space :=
      𝒦'.complex.convexHull_subset_space hv.1 (by simp)
    have hpv' : p = v := 𝒦'.bijOn.injOn hpK hvK hpv
    have hvu := (mem_graphDualCell_space_iff_of_singleton_mem 𝒦'.complex L
      (restrict_faces_subset _ _) hu hv).mp (hpv' ▸ hp)
    apply Subtype.ext
    rw [vertexIndex_eq_singleton_centroid w,
      vertexIndex_eq_singleton_centroid z]
    exact congrArg (fun p => ({p} : Finset Ea)) hvu
  · rintro rfl
    exact subset_rfl

theorem graphSplitCell_subset_iff (e d : EdgeIndex 𝒦 𝒦') :
    graphSplitCell 𝒦 𝒦' e ⊆ graphSplitCell 𝒦 𝒦' d ↔ e = d := by
  classical
  constructor
  · intro hsub
    by_contra hne
    have hp : 𝒦'.map (e.1.centroid ℝ id) ∈ graphSplitCell 𝒦 𝒦' e :=
      mem_image_of_mem _ (centroid_mem_splittingDisk_space 𝒦'.complex e.2.1)
    exact disjoint_left.mp (pairwise_disjoint_graphSplitCell 𝒦 𝒦' hne) hp (hsub hp)
  · rintro rfl
    exact subset_rfl

theorem disjoint_graphResidualCell_graphSkeletonSpace
    (hU : IsOpen U) (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (t : Finset Ea) :
    Disjoint (graphResidualCell 𝒦 𝒦' t) (graphSkeletonSpace 𝒦) := by
  let N := ⋃ w : VertexIndex 𝒦 𝒦', graphVertexCell 𝒦 𝒦' w
  have hres : graphResidualCell 𝒦 𝒦' t ⊆ (interior N)ᶜ :=
    closure_minimal (fun x hx hxi => hx.2 (interior_subset hxi)) isOpen_interior.isClosed_compl
  have hΓ : graphSkeletonSpace 𝒦 ⊆ interior N := subset_interior_iff_mem_nhdsSet.mpr
    (iUnion_graphVertexCell_mem_nhdsSet hU hsub hmap)
  exact disjoint_left.mpr fun _ hxR hxΓ => hres hxR (hΓ hxΓ)

variable [T2Space M]

theorem graphResidualTriangle_subset_iff [FiniteDimensional ℝ Ea]
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (s t : SimplexIndex 𝒦 3) :
    graphResidualCell 𝒦 𝒦' s.1 ⊆ graphResidualCell 𝒦 𝒦' t.1 ↔ s = t := by
  constructor
  · intro hst
    by_contra hne
    obtain ⟨B, hB⟩ := exists_isPLCellOn_graphResidualTriangle hsub hmap s
    obtain ⟨x, hx⟩ := hB.nonempty
    exact disjoint_left.mp (pairwiseDisjoint_graphResidualTriangle hsub hmap hne)
      hx (hst hx)
  · rintro rfl
    exact subset_rfl

theorem pairwise_disjoint_graphMarkedPoint
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map) :
    Pairwise (Disjoint on fun p : MarkIndex 𝒦 𝒦' =>
      graphCutFamily 𝒦 𝒦' (.markedPoint p)) := by
  intro p q hpq
  apply disjoint_left.mpr
  intro y hyp hyq
  have hs : p.1.1 = q.1.1 := by
    by_contra hs
    exact disjoint_left.mp (pairwiseDisjoint_graphResidualTriangle hsub hmap hs)
      hyp.2 hyq.2
  have he : p.1.2 = q.1.2 := by
    by_contra he
    exact disjoint_left.mp (pairwise_disjoint_graphSplitCell 𝒦 𝒦' he) hyp.1 hyq.1
  exact hpq (Subtype.ext (Prod.ext hs he))

theorem graphMarkedPoint_subset_iff [FiniteDimensional ℝ Ea]
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (p q : MarkIndex 𝒦 𝒦') :
    graphCutFamily 𝒦 𝒦' (.markedPoint p) ⊆
      graphCutFamily 𝒦 𝒦' (.markedPoint q) ↔ p = q := by
  constructor
  · intro hpq
    by_contra hne
    obtain ⟨x, hx⟩ := exists_singleton_graphSplitCell_inter_residualTriangle
      hsub hmap p.1.1 p.1.2 p.2
    have hxp : x ∈ graphCutFamily 𝒦 𝒦' (.markedPoint p) :=
      show x ∈ graphSplitCell 𝒦 𝒦' p.1.2 ∩
        graphResidualCell 𝒦 𝒦' p.1.1.1 from hx.symm ▸ mem_singleton x
    exact disjoint_left.mp (pairwise_disjoint_graphMarkedPoint hsub hmap hne)
      hxp (hpq hxp)
  · rintro rfl
    exact subset_rfl

theorem graphCutFamily_subset_strict_on_recognized_sources [FiniteDimensional ℝ Ea]
    (hU : IsOpen U) (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (hK : IsCombinatorialManifold 3 𝒦'.complex) :
    let src := graphCutFamily 𝒦 𝒦'
    (∀ w l, src (.vertexBall w) ⊆ src l →
      (.vertexBall w : CutLabelOf 𝒦 𝒦') = l ∨ 3 < dim l) ∧
    (∀ e l, src (.splitDisk e) ⊆ src l →
      (.splitDisk e : CutLabelOf 𝒦 𝒦') = l ∨ 2 < dim l) ∧
    (∀ s l, src (.faceDisk s) ⊆ src l →
      (.faceDisk s : CutLabelOf 𝒦 𝒦') = l ∨ 2 < dim l) ∧
    ∀ p l, src (.markedPoint p) ⊆ src l →
      (.markedPoint p : CutLabelOf 𝒦 𝒦') = l ∨ 0 < dim l := by
  classical
  let C := graphVertexCell 𝒦 𝒦'
  let E := graphSplitCell 𝒦 𝒦'
  let R := graphResidualCell 𝒦 𝒦'
  let N := ⋃ w, C w
  have hVΓ : ∀ w, (C w ∩ graphSkeletonSpace 𝒦).Nonempty := by
    intro w
    have hp := w.1.centroid_mem_convexHull (R := ℝ)
      (𝒦'.complex.nonempty_of_mem_faces w.2.1)
    have hpb : 𝒦'.map (w.1.centroid ℝ id) ∈ simplexBody 𝒦' w.1 :=
      mem_image_of_mem _ hp
    exact ⟨_, simplexBody_subset_graphVertexCell w hpb, w.2.2.2 hpb⟩
  have hEΓ : ∀ e, (E e ∩ graphSkeletonSpace 𝒦).Nonempty := by
    intro e
    exact ⟨_, mem_image_of_mem _ (centroid_mem_splittingDisk_space 𝒦'.complex e.2.1),
      e.2.2.2 (mem_image_of_mem _ (e.1.centroid_mem_convexHull
        (𝒦'.complex.nonempty_of_mem_faces e.2.1)))⟩
  have hVR : ∀ w t, ¬ C w ⊆ R t := by
    intro w t h
    obtain ⟨x, hxC, hxΓ⟩ := hVΓ w
    exact disjoint_left.mp (disjoint_graphResidualCell_graphSkeletonSpace hU hsub hmap t)
      (h hxC) hxΓ
  have hER : ∀ e t, ¬ E e ⊆ R t := by
    intro e t h
    obtain ⟨x, hxE, hxΓ⟩ := hEΓ e
    exact disjoint_left.mp (disjoint_graphResidualCell_graphSkeletonSpace hU hsub hmap t)
      (h hxE) hxΓ
  have hRN : ∀ s : SimplexIndex 𝒦 3, ¬ R s.1 ⊆ N := by
    intro s h
    obtain ⟨B, hB⟩ := exists_isPLCellOn_graphResidualTriangle hsub hmap s
    obtain ⟨x, hx⟩ := closure_nonempty_iff.mp hB.nonempty
    exact hx.2 (h (subset_closure hx))
  have hEN : ∀ e, E e ⊆ N := by
    intro e
    obtain ⟨w, w', -, -, heq⟩ := exists_graphSplitCell_endpoints hsub hmap e
    exact (heq.subset.trans inter_subset_left).trans (subset_iUnion C w)
  have hCV : ∀ w, IsPLCellOn 3 (C w) (graphVertexBoundary 𝒦 𝒦' w) :=
    isPLCellOn_graphVertexCell hsub hmap hK.isCombinatorialManifoldWithBoundary
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w l h
    cases l with
    | vertexBall z => exact Or.inl (congrArg Label.vertexBall
        ((graphVertexCell_subset_iff w z).mp h))
    | tetraBall t => exact (hVR w t.1 h).elim
    | splitDisk e => exact ((hCV w).not_subset_of_lower_dimension
        (isPLCellOn_graphSplitCell hK e) (by omega) h).elim
    | faceDisk s => exact (hVR w s.1 h).elim
    | patch x => exact (hVR w x.1.1.1 (h.trans inter_subset_left)).elim
    | faceArc a => exact (hVR w a.1.1.1 (h.trans inter_subset_right)).elim
    | edgeArc i => exact (hVR w i.1.1.1 (h.trans inter_subset_left)).elim
    | markedPoint p => exact (hVR w p.1.1.1 (h.trans inter_subset_right)).elim
  · intro e l h
    cases l with
    | vertexBall w => exact Or.inr (by simp only [dim]; omega)
    | tetraBall t => exact Or.inr (by simp only [dim]; omega)
    | splitDisk d => exact Or.inl (congrArg Label.splitDisk
        ((graphSplitCell_subset_iff e d).mp h))
    | faceDisk s => exact (hER e s.1 h).elim
    | patch x => exact (hER e x.1.1.1 (h.trans inter_subset_left)).elim
    | faceArc a => exact (hER e a.1.1.1 (h.trans inter_subset_right)).elim
    | edgeArc i => exact (hER e i.1.1.1 (h.trans inter_subset_left)).elim
    | markedPoint p => exact (hER e p.1.1.1 (h.trans inter_subset_right)).elim
  · intro s l h
    cases l with
    | vertexBall w => exact Or.inr (by simp only [dim]; omega)
    | tetraBall t => exact Or.inr (by simp only [dim]; omega)
    | splitDisk e => exact (hRN s (h.trans (hEN e))).elim
    | faceDisk t => exact Or.inl (congrArg Label.faceDisk
        ((graphResidualTriangle_subset_iff hsub hmap s t).mp h))
    | patch x => exact (hRN s ((h.trans inter_subset_right).trans
        (subset_iUnion C x.1.2))).elim
    | faceArc a => exact (hRN s ((h.trans inter_subset_left).trans
        (subset_iUnion C a.1.2))).elim
    | edgeArc i => exact (hRN s ((h.trans inter_subset_right).trans (hEN i.1.2))).elim
    | markedPoint p => exact (hRN s ((h.trans inter_subset_left).trans (hEN p.1.2))).elim
  · intro p l h
    cases l with
    | markedPoint q => exact Or.inl (congrArg Label.markedPoint
        ((graphMarkedPoint_subset_iff hsub hmap p q).mp h))
    | _ => exact Or.inr (by simp only [dim]; omega)

end DifferentialGeometry.Topology.PiecewiseLinear
