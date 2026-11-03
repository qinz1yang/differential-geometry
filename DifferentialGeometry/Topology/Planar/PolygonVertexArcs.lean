module

public import Mathlib.Analysis.Convex.Segment
public import DifferentialGeometry.Topology.Compactness.FiniteReplacement
public import DifferentialGeometry.Topology.Planar.PolygonVertexCharts

@[expose] public section

open Set

namespace Schoenflies.PrePolygon

variable {m : ℕ}

noncomputable def vertexArc (P : PrePolygon m) (i : ZMod (m + 3)) : Set Plane :=
  segment ℝ (midpoint ℝ (P.vertex (i - 1)) (P.vertex i)) (P.vertex i) ∪
    segment ℝ (P.vertex i) (midpoint ℝ (P.vertex i) (P.vertex (i + 1)))

theorem isCompact_vertexArc (P : PrePolygon m) (i : ZMod (m + 3)) :
    IsCompact (P.vertexArc i) :=
  (isCompact_segment _ _).union (isCompact_segment _ _)

theorem vertex_mem_vertexArc (P : PrePolygon m) (i : ZMod (m + 3)) :
    P.vertex i ∈ P.vertexArc i := Or.inl (right_mem_segment ℝ _ _)

theorem vertexArc_subset_incident_edges (P : PrePolygon m) (i : ZMod (m + 3)) :
    P.vertexArc i ⊆ P.edge (i - 1) ∪ P.edge i := by
  apply union_subset_union
  · simpa only [edge, sub_add_cancel] using
      (convex_segment (P.vertex (i - 1)) (P.vertex i)).segment_subset
        (midpoint_mem_segment _ _) (right_mem_segment ℝ _ _)
  · exact (convex_segment (P.vertex i) (P.vertex (i + 1))).segment_subset
      (left_mem_segment ℝ _ _) (midpoint_mem_segment _ _)

theorem vertexArc_subset_carrier (P : PrePolygon m) (i : ZMod (m + 3)) :
    P.vertexArc i ⊆ P.carrier :=
  (P.vertexArc_subset_incident_edges i).trans
    (union_subset (P.edge_subset_carrier _) (P.edge_subset_carrier _))

theorem vertex_mem_vertexArc_iff (P : PrePolygon m) (i j : ZMod (m + 3)) :
    P.vertex j ∈ P.vertexArc i ↔ j = i := by
  refine ⟨?_, fun h => h ▸ P.vertex_mem_vertexArc i⟩
  intro hj
  rcases hj with hj | hj
  · have hseg : P.vertex j ∈ P.edge (i - 1) := by
      simpa only [edge, sub_add_cancel] using
        (convex_segment (P.vertex (i - 1)) (P.vertex i)).segment_subset
          (midpoint_mem_segment _ _) (right_mem_segment ℝ _ _) hj
    rcases vertex_mem_edge_elim hseg with he | he
    · have hne : P.vertex (i - 1) ≠ P.vertex i := by
        simpa only [sub_add_cancel] using P.vertex_ne_succ (i - 1)
      exact False.elim (left_notMem_right_half hne (midpoint_mem_openSegment _ _) (he ▸ hj))
    · exact P.vertex_inj (by simpa only [sub_add_cancel, mem_singleton_iff] using he)
  · have hseg : P.vertex j ∈ P.edge i :=
      (convex_segment (P.vertex i) (P.vertex (i + 1))).segment_subset
        (left_mem_segment ℝ _ _) (midpoint_mem_segment _ _) hj
    rcases vertex_mem_edge_elim hseg with he | he
    · exact P.vertex_inj he
    · exact False.elim (right_notMem_left_half (P.vertex_ne_succ i)
        (midpoint_mem_openSegment _ _) (he ▸ hj))

theorem iUnion_vertexArc (P : PrePolygon m) : (⋃ i, P.vertexArc i) = P.carrier := by
  apply Subset.antisymm
  · exact iUnion_subset (P.vertexArc_subset_carrier)
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    change p ∈ segment ℝ (P.vertex i) (P.vertex (i + 1)) at hi
    rw [segment_split (midpoint_mem_segment _ _)] at hi
    rcases hi with hi | hi
    · exact mem_iUnion.mpr ⟨i, Or.inr hi⟩
    · exact mem_iUnion.mpr ⟨i + 1, Or.inl (by simpa only [add_sub_cancel_right] using hi)⟩

theorem affine_image_vertexArc (P : PrePolygon m) (i : ZMod (m + 3))
    (e : Plane ≃ᵃ[ℝ] Plane) {r d : ℝ} (hr : 0 < r)
    (ha : e (P.vertex (i - 1)) = Plane.mk (-1) 0)
    (hp : e (P.vertex i) = 0)
    (hb : e (P.vertex (i + 1)) = Plane.mk r (d * r)) :
    e '' P.vertexArc i = {q : Plane | q 0 ∈ Icc (-(1 / 2 : ℝ)) (r / 2) ∧
      q 1 = d * max (q 0) 0} := by
  have heleft : e (midpoint ℝ (P.vertex (i - 1)) (P.vertex i)) =
      Plane.mk (-(1 / 2 : ℝ)) 0 := by
    rw [e.map_midpoint, ha, hp]
    ext j
    fin_cases j <;> norm_num [midpoint, AffineMap.lineMap_apply_module, Plane.mk, PiLp.add_apply]
  have heright : e (midpoint ℝ (P.vertex i) (P.vertex (i + 1))) =
      Plane.mk (r / 2) (d * (r / 2)) := by
    rw [e.map_midpoint, hp, hb]
    ext j
    fin_cases j <;> simp [midpoint, AffineMap.lineMap_apply_module, Plane.mk] <;> ring
  rw [vertexArc, image_union]
  change e.toAffineMap '' _ ∪ e.toAffineMap '' _ = _
  rw [image_segment ℝ e.toAffineMap, image_segment ℝ e.toAffineMap]
  change segment ℝ (e (midpoint ℝ (P.vertex (i - 1)) (P.vertex i))) (e (P.vertex i)) ∪
    segment ℝ (e (P.vertex i)) (e (midpoint ℝ (P.vertex i) (P.vertex (i + 1)))) = _
  rw [heleft, heright, hp]
  ext q
  have hzero : Plane.mk 0 0 = 0 := by ext j; fin_cases j <;> rfl
  simpa only [hzero, mem_ofPred_eq] using
    (mem_union_segments_iff_max (a := (1 / 2 : ℝ)) (r := r / 2) (d := d) (p := q)
      (by norm_num) (half_pos hr))

theorem exists_disjoint_open_vertexArc_neighborhoods (P : PrePolygon m)
    (O : ZMod (m + 3) → Set Plane) (hO : ∀ i, IsOpen (O i))
    (hiO : ∀ i, P.vertex i ∈ O i) :
    ∃ U : ZMod (m + 3) → Set Plane,
      (∀ i, IsOpen (U i) ∧ P.vertex i ∈ U i ∧ U i ⊆ O i) ∧
      (Pairwise fun i j => Disjoint (U i) (U j)) ∧
      ∀ i j, i ≠ j → Disjoint (U i) (P.vertexArc j) := by
  obtain ⟨U, hU, hdisj, hUK⟩ :=
    Set.exists_pairwise_disjoint_open_neighborhoods_avoiding_compacts
      P.vertex P.vertex_inj P.vertexArc O (fun i => P.isCompact_vertexArc i)
      (fun i j hij h => hij ((P.vertex_mem_vertexArc_iff j i).mp h)) hO hiO
  exact ⟨U, fun i => ⟨(hU i).1, (hU i).2.1, (hU i).2.2⟩, hdisj, hUK⟩

end Schoenflies.PrePolygon
