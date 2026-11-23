module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CycleUnionPiece
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RimProduct

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance ballChartsC : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance ballSmoothC : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

local instance diskChartsC : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothC : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

namespace DecompositionCertificate

namespace CyclePartition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} {D : DecompositionCertificate W E}
  (P : D.CyclePartition)

def toBallHandleCycle (j : Fin P.cnt) : BallHandleCycle W where
  len := P.len j
  len_pos := P.len_pos j
  ball := P.ballPiece j
  ballModel := P.ballModel j
  handle := P.cycleHandle j
  start_face k := P.cycleHandle_endDisk_subset j k false
  end_face k := P.cycleHandle_endDisk_subset j k true
  handle_ball_inter := cycle_handle_ball_inter D (P.len j) (P.ball j) (P.ball_injective j)
    (P.ballPiece j) (P.ballModel j) (P.vertex_ball j) (P.handle j) (P.orientation j)
    (P.handleEnd_handle j)
  ball_disjoint := cycle_ball_disjoint_of_hends D (P.len j) (P.ball j) (P.ball_injective j)
    (P.ballPiece j) (P.ballModel j) (P.vertex_ball j) (P.handle j) (P.orientation j)
    (P.handleEnd_handle j)
  handle_disjoint := cycle_handle_disjoint D (P.len j) (P.handle j) (P.handle_injective j)
    (P.orientation j)
  rimChart := P.cycleRimChart j
  rim_source k b := D.rim_source _ _
  rim_ball k b {p} hp := by
    have h := D.rim_vertex (P.handle j k) (xor b (P.orientation j k)) hp
    rwa [P.handleEnd_handle, ← P.range_ballPiece] at h
  rim_handle k b {p} hp := by
    rw [P.range_cycleHandle]
    exact D.rim_handle _ _ hp
  rim_quadrant k b p hp hx hy := by
    have h := D.rim_quadrant (P.ball j) (P.handle j) (P.handle j k) (xor b (P.orientation j k)) p
      hp hx hy
    have hR : (⋃ k', range (D.vertex (P.ball j k')).piece.map) = ⋃ k', range (P.ballPiece j k').map :=
      iUnion_congr fun k' => by rw [← Vertex.image_eq_range_piece, ← P.range_ballPiece]
    have hH : (⋃ k', range (P.cycleHandle j k').map) = ⋃ k', range (D.handle (P.handle j k')).map :=
      iUnion_congr fun k' => P.range_cycleHandle j k'
    change _ ∉ (⋃ k', range (P.ballPiece j k').map) ∪ ⋃ k', range (P.cycleHandle j k').map
    rw [hH, ← hR]
    exact h
  rim_label k b := by
    change D.rimChart _ _ '' _ = _
    rw [D.rim_label]
    congr 1
    funext x
    exact (EdgeHandle.orient_map_iccEnd (P.orientation j k) (D.handle (P.handle j k)) x b).symm
  rim_disjoint k b k' b' hne := by
    apply D.rim_disjoint
    intro heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have hk := P.handle_injective j h1
    subst hk
    apply hne
    have : b = b' := by
      have h3 := congrArg (fun c => xor c (P.orientation j k)) h2
      simpa only [← Bool.bne_eq_xor, Bool.bne_self_right] using h3
    rw [this]
  roundingFn x := -D.circ.roundedFunction x
  rimScale k b := D.circ.cornerScale (D.handleCorner (P.handle j k) (xor b (P.orientation j k)))
  rimScale_pos k b := D.circ.cornerScale_pos _
  rim_pullback k b p hp := by
    change -D.circ.roundedFunction (D.rimChart _ _ p) = _
    rw [D.roundedFunction_rimChart _ _ hp, neg_neg]
  union := P.roundedUnion j
  union_rim k b {p} hp := by
    rw [P.range_roundedUnion]
    exact P.mem_unionSet_rim_iff j k b hp
  union_away := by
    rw [P.range_roundedUnion]
    exact P.unionSet_diff_rimTargets j

theorem toBallHandleCycle_len (j : Fin P.cnt) : (P.toBallHandleCycle j).len = P.len j := rfl

theorem toBallHandleCycle_ball (j : Fin P.cnt) : (P.toBallHandleCycle j).ball = P.ballPiece j := rfl

theorem toBallHandleCycle_handle (j : Fin P.cnt) :
    (P.toBallHandleCycle j).handle = P.cycleHandle j := rfl

theorem toBallHandleCycle_rimChart (j : Fin P.cnt) :
    (P.toBallHandleCycle j).rimChart = P.cycleRimChart j := rfl

theorem toBallHandleCycle_roundingFn (j : Fin P.cnt) :
    (P.toBallHandleCycle j).roundingFn = fun x => -D.circ.roundedFunction x := rfl

theorem toBallHandleCycle_union (j : Fin P.cnt) :
    (P.toBallHandleCycle j).union = P.roundedUnion j := rfl

theorem range_toBallHandleCycle_union (j : Fin P.cnt) :
    range (P.toBallHandleCycle j).union.map = P.unionSet j :=
  P.range_roundedUnion j

theorem unionSet_subset_coreSet_union_rimTargets (j : Fin P.cnt) :
    P.unionSet j ⊆ P.coreSet j ∪ P.rimTargets j := by
  rintro x (hx | hx)
  · exact Or.inl hx
  · exact Or.inr (P.fillet_subset_rimTargets j hx)

theorem disjoint_coreSet (j j' : Fin P.cnt) (hjj : j ≠ j') :
    Disjoint (P.coreSet j) (P.coreSet j') := by
  have hball : ∀ k k', P.ball j k ≠ P.ball j' k' := fun k k' h =>
    hjj (congrArg Sigma.fst (P.ball_eq_ball_iff.mp h))
  have hhandle : ∀ k k', P.handle j k ≠ P.handle j' k' := fun k k' h =>
    hjj (congrArg Sigma.fst (P.handle_eq_handle_iff.mp h))
  have hHB : ∀ (j₁ j₂ : Fin P.cnt), j₁ ≠ j₂ → ∀ k₁ k₂,
      Disjoint (range (D.handle (P.handle j₁ k₁)).map) (D.vertex (P.ball j₂ k₂)).image := by
    intro j₁ j₂ hj k₁ k₂
    rw [Set.disjoint_iff]
    intro x hx
    have hmem := (D.handle_inter_vertex_image (P.handle j₁ k₁) (P.ball j₂ k₂)).subset hx
    obtain ⟨b, hb⟩ := mem_iUnion.mp hmem
    obtain ⟨hbv, -⟩ := mem_iUnion.mp hb
    rw [P.handleEnd_handle_eq] at hbv
    exact hj (congrArg Sigma.fst (P.ball_eq_ball_iff.mp hbv))
  rw [Set.disjoint_left]
  rintro x (hx | hx) (hx' | hx')
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨k', hk'⟩ := mem_iUnion.mp hx'
    exact Set.disjoint_left.mp (D.ball_image_disjoint_vertex_image (P.ball_isBall j k)
      (P.exists_partitioned_face j k) (hball k k')) (P.ball_mem_vertex_image hk)
      (P.ball_mem_vertex_image hk')
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨k', hk'⟩ := mem_iUnion.mp hx'
    rw [P.range_cycleHandle] at hk'
    exact Set.disjoint_left.mp (hHB j' j (Ne.symm hjj) k' k) hk' (P.ball_mem_vertex_image hk)
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨k', hk'⟩ := mem_iUnion.mp hx'
    rw [P.range_cycleHandle] at hk
    exact Set.disjoint_left.mp (hHB j j' hjj k k') hk (P.ball_mem_vertex_image hk')
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨k', hk'⟩ := mem_iUnion.mp hx'
    rw [P.range_cycleHandle] at hk hk'
    exact Set.disjoint_left.mp (D.handle_images_disjoint (hhandle k k')) hk hk'

theorem disjoint_rimTargets_coreSet (j j' : Fin P.cnt) (hjj : j ≠ j') :
    Disjoint (P.rimTargets j) (P.coreSet j') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨k, b, hxT⟩ := mem_iUnion₂.mp hx
  rcases hx' with hB | hH
  · obtain ⟨k', hk'⟩ := mem_iUnion.mp hB
    have hne : P.ball j' k' ≠ D.handleEnd (P.handle j k) (xor b (P.orientation j k)) := by
      rw [P.handleEnd_handle]
      intro h
      exact hjj (congrArg Sigma.fst (P.ball_eq_ball_iff.mp h)).symm
    exact Set.disjoint_left.mp (D.disjoint_vertex_rimChart_target _ _ _ hne)
      (P.ball_mem_vertex_image hk') hxT
  · obtain ⟨k', hk'⟩ := mem_iUnion.mp hH
    rw [P.range_cycleHandle] at hk'
    have hne : P.handle j' k' ≠ P.handle j k := fun h =>
      hjj (congrArg Sigma.fst (P.handle_eq_handle_iff.mp h)).symm
    exact Set.disjoint_left.mp (D.disjoint_handle_rimChart_target _ _ _ hne) hk' hxT

theorem disjoint_rimTargets (j j' : Fin P.cnt) (hjj : j ≠ j') :
    Disjoint (P.rimTargets j) (P.rimTargets j') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨k, b, hxT⟩ := mem_iUnion₂.mp hx
  obtain ⟨k', b', hxT'⟩ := mem_iUnion₂.mp hx'
  have hne : (P.handle j k, xor b (P.orientation j k)) ≠
      (P.handle j' k', xor b' (P.orientation j' k')) := fun h =>
    hjj (congrArg Sigma.fst (P.handle_eq_handle_iff.mp (congrArg Prod.fst h)))
  exact Set.disjoint_left.mp (D.rim_disjoint _ _ _ _ hne) hxT hxT'

theorem pairwise_disjoint_unionSet : Pairwise fun j j' => Disjoint (P.unionSet j) (P.unionSet j') := by
  intro j j' hjj
  refine Disjoint.mono (P.unionSet_subset_coreSet_union_rimTargets j)
    (P.unionSet_subset_coreSet_union_rimTargets j') ?_
  refine Disjoint.union_left (Disjoint.union_right (P.disjoint_coreSet j j' hjj) ?_)
    (Disjoint.union_right (P.disjoint_rimTargets_coreSet j j' hjj) (P.disjoint_rimTargets j j' hjj))
  exact (P.disjoint_rimTargets_coreSet j' j (Ne.symm hjj)).symm

theorem vertex_image_subset_unionSet (k : Fin D.vertexCount) (hk : (D.vertex k).IsBall) :
    (D.vertex k).image ⊆ P.unionSet (P.ballIdx.symm ⟨k, hk⟩).1 := by
  have h : P.ball (P.ballIdx.symm ⟨k, hk⟩).1 (P.ballIdx.symm ⟨k, hk⟩).2 = k := by
    change (P.ballIdx ⟨(P.ballIdx.symm ⟨k, hk⟩).1, (P.ballIdx.symm ⟨k, hk⟩).2⟩).1 = k
    rw [Sigma.eta, Equiv.apply_symm_apply]
  intro x hx
  apply P.coreSet_subset_unionSet
  apply P.ball_subset_coreSet _ (P.ballIdx.symm ⟨k, hk⟩).2
  rw [h]
  exact hx

theorem handle_range_subset_unionSet (h : Fin D.handleCount) :
    range (D.handle h).map ⊆ P.unionSet (P.handleIdx.symm h).1 := by
  have h1 := P.handle_handleIdx_symm h
  intro x hx
  apply P.coreSet_subset_unionSet
  apply P.handle_subset_coreSet _ (P.handleIdx.symm h).2
  rw [h1]
  exact hx

theorem rimProduct_toBallHandleCycle (hprodD : D.RimProduct) (j : Fin P.cnt) :
    (P.toBallHandleCycle j).RimProduct := by
  intro k b
  change RimProductAt (D.rimChart (P.handle j k) (xor b (P.orientation j k)))
    ((D.handle (P.handle j k)).orient (P.orientation j k)) b
  refine RimProductAt.of_orient (P.orientation j k) b (fun h => by rw [h]; rfl)
    (fun h w t t' ht => ?_) (hprodD _ _)
  rw [h]
  change (D.handle (P.handle j k)).reverse.map (w, t) = _
  rw [EdgeHandle.reverse_map]
  congr 2
  ext
  rw [iccReflect_val, ht]

theorem toBallHandleCycle_ball_subset_interior (j : Fin P.cnt) (k : Fin (P.toBallHandleCycle j).len) :
    range ((P.toBallHandleCycle j).ball k).map ⊆ (W.interior : Set W.Carrier) := fun _ hx =>
  P.unionSet_subset_interior j (P.coreSet_subset_unionSet j (Or.inl (mem_iUnion.mpr ⟨k, hx⟩)))

end CyclePartition

end DecompositionCertificate

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
