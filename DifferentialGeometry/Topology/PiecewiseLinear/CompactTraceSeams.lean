/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CompactTargetCells

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : CompactLabelOf K K' → Set E3} {f₁ : E3 → E3}

theorem CompactCutFrame.splitDiskImage_faceTorus_boundary
    (hcut : CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (compactCutNeighborhood src)
      (f₁ '' compactCutNeighborhood src)) (s : CompactSimplexIndex K 3)
    (e : CompactEdgeIndex K K') (he : Incident e.1 s.1) :
    compactSplitDiskImage src f₁ e ⊆
        compactFaceTorus (compactVertexBallImage src f₁) s ∧
      frontier (compactFaceTorus (compactVertexBallImage src f₁) s) ∩
        compactSplitDiskImage src f₁ e = compactSplitDiskImage srcBd f₁ e ∧
      compactSplitDiskImage src f₁ e \ compactSplitDiskImage srcBd f₁ e ⊆
        interior (compactFaceTorus (compactVertexBallImage src f₁) s) := by
  have := finite_compactGraphIndex hcut.2.2.1 (compactGraphSkeleton K) 1
  obtain ⟨w, w', -, hew, hD⟩ := hcut.splitDiskImage_eq_inter hf₁ e
  have hwe : Incident w.1 s.1 := by
    apply Subset.trans ?_ he
    rw [hew]
    exact subset_union_left
  have hw'e : Incident w'.1 s.1 := by
    apply Subset.trans ?_ he
    rw [hew]
    exact subset_union_right
  let T := compactFaceTorus (compactVertexBallImage src f₁) s
  have hVT : ∀ v, Incident v.1 s.1 → compactVertexBallImage src f₁ v ⊆ T :=
    fun v hv x hx => mem_iUnion₂.mpr ⟨⟨(s, v), hv⟩, rfl, hx⟩
  have hpairT : compactVertexBallImage src f₁ w ∪
      compactVertexBallImage src f₁ w' ⊆ T :=
    union_subset (hVT w hwe) (hVT w' hw'e)
  have hDT : compactSplitDiskImage src f₁ e ⊆ T :=
    hD.subset.trans (inter_subset_left.trans (hVT w hwe))
  have hcell := hcut.isPLCellOn_splitDiskImage hf₁ e
  obtain ⟨q, hq, hqb⟩ := hcell.exists_isPLHomeomorphOn_stdSimplex
  have hDb : IsPLBall 2 (compactSplitDiskImage src f₁ e) := ⟨q, hq⟩
  have hV : ∀ v, IsPLBall 3 (compactVertexBallImage src f₁ v) :=
    fun v => (hcut.isPLCellOn_vertexBallImage hf₁ v).isPLBall_three
  have hDw : compactSplitDiskImage src f₁ e ⊆
      frontier (compactVertexBallImage src f₁ w) := by
    rw [hD]
    exact (hV w').inter_subset_frontier_of_isPLBall (hD ▸ hDb) (by norm_num)
  have hDw' : compactSplitDiskImage src f₁ e ⊆
      frontier (compactVertexBallImage src f₁ w') := by
    rw [hD, inter_comm]
    exact (hV w).inter_subset_frontier_of_isPLBall ((hD.trans (inter_comm _ _)) ▸ hDb)
      (by norm_num)
  have hDint : compactSplitDiskImage src f₁ e \
      compactSplitDiskImage srcBd f₁ e ⊆ interior T := by
    have hi := sdiff_subset_interior_union_of_inter_eq (hV w) (hV w') hq hD.symm hDw hDw'
    rw [← hqb] at hi
    exact hi.trans (interior_mono hpairT)
  have hfrpair := boundary_subset_frontier_union_of_inter_eq (hV w) (hV w') hcell hD.symm hDw
  let O := (⋃ (u : CompactVertexIndex K K') (_ : u ≠ w ∧ u ≠ w'),
    compactVertexBallImage src f₁ u)ᶜ
  have hO : IsOpen O :=
    (isClosed_iUnion_of_finite fun u => isClosed_iUnion_of_finite fun _ =>
      (hV u).isPolyhedron.isClosed).isOpen_compl
  have hDO : compactSplitDiskImage src f₁ e ⊆ O := by
    intro x hx hbad
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hbad
    rcases eq_or_eq_of_compactVertexIndex_subset e hew
        (hcut.subset_of_mem_splitDiskImage hf₁ hx hxu) with h | h
    · exact hu.1 h
    · exact hu.2 h
  have hTO : T ∩ O = (compactVertexBallImage src f₁ w ∪
      compactVertexBallImage src f₁ w') ∩ O := by
    ext x
    constructor
    · rintro ⟨hxT, hxO⟩
      obtain ⟨a, -, hxa⟩ := mem_iUnion₂.mp hxT
      refine ⟨?_, hxO⟩
      by_cases ha : a.1.2 = w
      · exact Or.inl (ha ▸ hxa)
      by_cases ha' : a.1.2 = w'
      · exact Or.inr (ha' ▸ hxa)
      exact (hxO (mem_iUnion₂.mpr ⟨a.1.2, ⟨ha, ha'⟩, hxa⟩)).elim
    · rintro ⟨hx, hxO⟩
      exact ⟨hpairT hx, hxO⟩
  have hBdT : compactSplitDiskImage srcBd f₁ e ⊆ frontier T := by
    intro x hx
    have hloc : x ∈ frontier (compactVertexBallImage src f₁ w ∪
        compactVertexBallImage src f₁ w') ∩ O :=
      ⟨hfrpair hx, hDO (hcell.boundary_subset hx)⟩
    rw [← frontier_inter_open_inter hO, ← hTO, frontier_inter_open_inter hO] at hloc
    exact hloc.1
  refine ⟨hDT, ?_, hDint⟩
  apply Subset.antisymm
  · rintro x ⟨hxfr, hxD⟩
    by_contra hxBd
    exact Set.disjoint_left.mp disjoint_interior_frontier (hDint ⟨hxD, hxBd⟩) hxfr
  · intro x hx
    exact ⟨hBdT hx, hcell.boundary_subset hx⟩

end DifferentialGeometry.Topology.PiecewiseLinear
