/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.CompactSeparatingOperations
import DifferentialGeometry.Topology.Connected.FiniteUnion

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : CompactSimplexIndex K 3 → Set E3}

theorem CompactFaceBallInvariants.trace_circle_mem_components
    (hinv : CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : CompactCutFrame C K K' src srcBd)
    (hf₁ : IsPLHomeomorphOn f₁ (section34CompactCutNeighborhood src)
      (f₁ '' section34CompactCutNeighborhood src))
    (s : CompactSimplexIndex K 3) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w)) :
    J ∈ section34CompactTraceComponents (section34CompactVertexBallImage src f₁) fblBd s := by
  obtain ⟨ι, hι, F, hF, hdis, htrace, -⟩ :=
    exists_finite_trace_circles_of_crossings hcut hf₁ hinv s
  have : Finite ι := hι
  have hpair : (range F).PairwiseDisjoint id := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hdis (fun hij => hne (congrArg F hij))
  have hJrange : J ∈ range F :=
    (setOf_isPLSphere_one_subset_sUnion_eq (finite_range F)
      (by rintro _ ⟨i, rfl⟩; exact hF i) hpair).subset
        ⟨hJ, by simpa only [sUnion_range] using hJT.trans htrace.subset⟩
  obtain ⟨x, hx⟩ := hJ.nonempty
  have hxT := hJT hx
  have hxcomp := isConnected_connectedComponentIn_iff.mpr hxT
  have hcover : connectedComponentIn
      (fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w)) x ⊆
        ⋃₀ range F := by
    simpa only [sUnion_range, ← htrace] using connectedComponentIn_subset
      (fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w)) x
  let _ : Finite {T : Set E3 // T ∈ range F} := (finite_range F).to_subtype
  have hcover' : connectedComponentIn
      (fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w)) x ⊆
        ⋃ T : {T : Set E3 // T ∈ range F}, (T : Set E3) := by
    intro y hy
    obtain ⟨T, hT, hyT⟩ := mem_sUnion.mp (hcover hy)
    exact mem_iUnion.mpr ⟨⟨T, hT⟩, hyT⟩
  obtain ⟨T, hsub, -⟩ := exists_subset_of_isPreconnected_subset_iUnion_of_pairwiseDisjoint
    (F := fun T : {T : Set E3 // T ∈ range F} => (T : Set E3))
    (fun T => by
      obtain ⟨i, hi⟩ := T.2
      rw [← hi]
      exact (hF i).isPolyhedron.isClosed)
    hxcomp.isPreconnected hxcomp.nonempty hcover'
    (fun T U hTU => Set.disjoint_left.mpr fun y _ hy =>
      Set.disjoint_left.mp (hpair T.2 U.2 (fun h => hTU (Subtype.ext h)))
        hy.1 hy.2)
  have hTJ : T.1 = J := by
    by_contra hne
    exact Set.disjoint_left.mp (hpair T.2 hJrange hne)
      (hsub (mem_connectedComponentIn hxT)) hx
  refine ⟨x, hxT, Subset.antisymm ?_ ?_⟩
  · rwa [hTJ] at hsub
  · exact hJ.isConnected.isPreconnected.subset_connectedComponentIn hx hJT

theorem CompactFaceBallInvariants.trace_circle_nonseparating_of_subset_of_no_operation
    (hinv : CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : CompactCutFrame C K K' src srcBd)
    (hgraph : CompactGraphFrame V h ε K K' src H f₁)
    (hnc : ∀ t, ¬ CompactCompression K K'
      (section34CompactVertexBallImage srcBd f₁)
      (section34CompactSplitDiskImage src f₁) fbl fblBd t)
    (hnb : ∀ t, ¬ CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
      (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fblBd t)
    (s : CompactSimplexIndex K 3) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w)) :
    IsPreconnected
      (frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) \ J) := by
  exact hinv.trace_circle_nonseparating_of_no_operation hcut hgraph hnc hnb s hJ
    (hinv.trace_circle_mem_components hcut hgraph.2.1 s hJ hJT)

theorem CompactFaceBallInvariants.trace_circle_homologyMap_ne_zero_of_no_operation
    (hinv : CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : CompactCutFrame C K K' src srcBd)
    (hgraph : CompactGraphFrame V h ε K K' src H f₁)
    (hnc : ∀ t, ¬ CompactCompression K K'
      (section34CompactVertexBallImage srcBd f₁)
      (section34CompactSplitDiskImage src f₁) fbl fblBd t)
    (hnb : ∀ t, ¬ CompactBigonSlide K K' (section34CompactVertexBallImage src f₁)
      (section34CompactVertexBallImage srcBd f₁) (section34CompactSplitDiskImage src f₁)
      (section34CompactSplitDiskImage srcBd f₁) fblBd t)
    (s : CompactSimplexIndex K 3) {J : Set E3} (hJ : IsPLSphere 1 J)
    (hJT : J ⊆ fblBd s ∩ frontier (⋃ w, section34CompactVertexBallImage src f₁ w))
    (hsub : J ⊆ section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) :
    integralSingularHomologyMap 1
      (⟨inclusion hsub, continuous_inclusion hsub⟩ :
        C(J, section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s)) ≠ 0 := by
  have hnonsep :=
    hinv.trace_circle_nonseparating_of_subset_of_no_operation hcut hgraph hnc hnb s hJ hJT
  obtain ⟨n, F, -, hF, hdis, hFN, hFΘ, hcarry, -⟩ :=
    exists_positive_finite_compact_trace_circles hcut hgraph hinv s
  have hpair : (range F).PairwiseDisjoint id := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hdis (fun hij => hne (congrArg F hij))
  have hJrange : J ∈ range F :=
    (setOf_isPLSphere_one_subset_sUnion_eq (finite_range F)
      (by rintro _ ⟨i, rfl⟩; exact hF i) hpair).subset
        ⟨hJ, by simpa only [sUnion_range] using hJT.trans hFN.subset⟩
  obtain ⟨i, rfl⟩ := hJrange
  obtain ⟨-, -, -, -, -, -, -, -, hnest, -⟩ := id hgraph
  obtain ⟨-, -, -, -, hT, -⟩ := hnest s
  have hFsub : ∀ k, F k ⊆
      frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) := by
    intro k x hx
    exact (hFΘ.symm.subset (mem_iUnion.mpr ⟨k, hx⟩)).2
  intro hzero
  exact trace_circle_separates_of_zero_homology_image hT hF hFsub hdis hcarry i hsub hzero
    hnonsep

end DifferentialGeometry.Topology.PiecewiseLinear
