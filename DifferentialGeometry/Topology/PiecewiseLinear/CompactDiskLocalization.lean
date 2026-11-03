/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CompactMeridianSystem
public import DifferentialGeometry.Topology.PiecewiseLinear.CompactSeparatingTrace
public import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceDiskSeparation
public import DifferentialGeometry.Topology.PiecewiseLinear.DualCutCells.SolidTorusDiskLocalization

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {C V : Set E3} {K K' : Geometry.SimplicialComplex ℝ E3}
  {src srcBd : CompactLabelOf K K' → Set E3} {h f₁ : E3 → E3} {ε : ℝ}
  {H : Finset E3 → Set E3} {fbl fblBd : CompactSimplexIndex K 3 → Set E3}

theorem CompactCutFrame.disk_subset_vertexBall_of_boundary_subset
    (hcut : CompactCutFrame C K K' src srcBd)
    (hgraph : CompactGraphFrame V h ε K K' src H f₁)
    (s : CompactSimplexIndex K 3) (w : CompactVertexIndex K K')
    (hw : Incident w.1 s.1) {D : Set E3} {q : (Fin 3 → ℝ) → E3}
    (hq : IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D)
    (hDT : D ⊆ frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s))
    (hJV : q '' stdSimplexBoundary 2 ⊆ section34CompactVertexBallImage src f₁ w)
    (hJdisj : ∀ e : CompactEdgeIndex K K', Incident e.1 s.1 →
      Disjoint (q '' stdSimplexBoundary 2) (section34CompactSplitDiskImage srcBd f₁ e)) :
    D ⊆ section34CompactVertexBallImage srcBd f₁ w ∧
      ∀ e : CompactEdgeIndex K K', Incident e.1 s.1 →
        Disjoint D (section34CompactSplitDiskImage src f₁ e) := by
  obtain ⟨-, hf₁, -, -, -, -, -, -, hnest, -⟩ := id hgraph
  obtain ⟨-, -, -, -, hT, -⟩ := hnest s
  have hDE : ∀ e : CompactEdgeIndex K K', Incident e.1 s.1 →
      Disjoint D (section34CompactSplitDiskImage src f₁ e) := by
    intro e he
    have hcell := hcut.isPLCellOn_splitDiskImage hf₁ e
    have hmeet := (hcut.splitDiskImage_faceTorus_boundary hf₁ s e he).2.1
    have hBdT : section34CompactSplitDiskImage srcBd f₁ e ⊆
        frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) s) :=
      fun x hx => (hmeet.symm.subset hx).1
    have hdis := hT.isPLTorus_frontier.disjoint_disk_of_essential_circle hq hDT
      hcell.isPLSphere_one_of_two hBdT (hJdisj e he).symm
      (hcut.splitDiskBoundary_is_essential hf₁ s e he).2
    exact Set.disjoint_left.mpr fun x hxD hxE =>
      Set.disjoint_left.mp hdis hxD (hmeet.subset ⟨hDT hxD, hxE⟩)
  classical
  obtain ⟨n, v, -, hv, hadj, hnext, -, -, hU⟩ :=
    exists_cycle_order_compact_face_vertex_balls hcut hf₁ s
  obtain ⟨i₀, hi₀⟩ := (hv w).mp hw
  have hJne : (q '' stdSimplexBoundary 2).Nonempty :=
    hq.isPLSphere_image_stdSimplexBoundary.nonempty
  have hJdisj' : ∀ i : Fin (n + 3), i ≠ i₀ → Disjoint D
      (section34CompactVertexBallImage src f₁ (v i₀) ∩
        section34CompactVertexBallImage src f₁ (v i)) := by
    intro i hi
    by_cases hadjii : (SimpleGraph.cycleGraph (n + 3)).Adj i₀ i
    · obtain ⟨e, he, heq⟩ := hnext i₀ i hadjii
      rw [← heq]
      exact hDE e he
    · have hnon : ¬(section34CompactVertexBallImage src f₁ (v i₀) ∩
          section34CompactVertexBallImage src f₁ (v i)).Nonempty := by
        intro hne
        exact hadjii ((hadj i₀ i hi.symm).mpr hne)
      exact Set.disjoint_left.mpr fun x _ hx => hnon ⟨x, hx⟩
  have hfront : D ⊆ frontier (section34CompactVertexBallImage src f₁ (v i₀)) :=
    disk_subset_ball_boundary_of_boundary_subset
      (fun i => section34CompactVertexBallImage src f₁ (v i)) i₀
      (fun i => (hcut.isPLCellOn_vertexBallImage hf₁ (v i)).isPLBall_three)
      hU (D := D) (J := q '' stdSimplexBoundary 2) ⟨q, hq⟩ hDT
      (fun x hx => by
        obtain ⟨a, ha, rfl⟩ := hx
        exact hq.bijOn.mapsTo ha.1)
      hJne (by simpa only [hi₀] using hJV) hJdisj'
  refine ⟨?_, hDE⟩
  rw [(hcut.isPLCellOn_vertexBallImage hf₁ w).boundary_eq_frontier]
  simpa only [hi₀] using hfront

theorem exists_vertex_disk_avoiding_other_face_seams
    (hinv : CompactFaceBallInvariants K K' h H
      (section34CompactVertexBallImage src f₁) (section34CompactSplitDiskImage srcBd f₁)
      fbl fblBd)
    (hcut : CompactCutFrame C K K' src srcBd)
    (hgraph : CompactGraphFrame V h ε K K' src H f₁)
    {s t : CompactSimplexIndex K 3} (hst : s ≠ t)
    (w : CompactVertexIndex K K') (hwt : Incident w.1 t.1)
    {J : Set E3} (hJ : IsPLSphere 1 J) (hJP : J ⊆ fblBd s)
    (hJV : J ⊆ section34CompactVertexBallImage src f₁ w)
    (hJN : J ⊆ frontier (⋃ v, section34CompactVertexBallImage src f₁ v))
    (hJdisj : ∀ e : CompactEdgeIndex K K', Incident e.1 t.1 →
      Disjoint J (section34CompactSplitDiskImage srcBd f₁ e)) :
    ∃ (D : Set E3) (q : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) D ∧ q '' stdSimplexBoundary 2 = J ∧
        D ⊆ section34CompactVertexBallImage srcBd f₁ w ∧
        ∀ e : CompactEdgeIndex K K', Incident e.1 t.1 →
          Disjoint D (section34CompactSplitDiskImage src f₁ e) := by
  have hsep := hinv.trace_circle_separates_other_face_torus hcut hgraph hst w hwt hJ hJP hJV hJN
  have hVT : section34CompactVertexBallImage src f₁ w ⊆
      section34CompactFaceTorus (section34CompactVertexBallImage src f₁) t :=
    fun x hx => mem_iUnion₂.mpr ⟨⟨(t, w), hwt⟩, rfl, hx⟩
  have hTN : section34CompactFaceTorus (section34CompactVertexBallImage src f₁) t ⊆
      ⋃ v, section34CompactVertexBallImage src f₁ v := by
    intro x hx
    obtain ⟨a, -, hxa⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion.mpr ⟨a.1.2, hxa⟩
  have hJΘ : J ⊆
      frontier (section34CompactFaceTorus (section34CompactVertexBallImage src f₁) t) :=
    fun x hx => ⟨subset_closure (hVT (hJV hx)), fun hi => (hJN hx).2 (interior_mono hTN hi)⟩
  obtain ⟨-, -, -, -, -, -, -, -, hnest, -⟩ := id hgraph
  obtain ⟨-, -, -, -, hT, -⟩ := hnest t
  obtain ⟨D, q, hq, hDT, hJq⟩ :=
    hT.isPLTorus_frontier.exists_isPLHomeomorphOn_disk_of_not_isPreconnected_sdiff hJ hJΘ hsep
  obtain ⟨hDV, hDE⟩ := hcut.disk_subset_vertexBall_of_boundary_subset hgraph t w hwt hq hDT
    (by rwa [← hJq]) (by simpa only [← hJq] using hJdisj)
  exact ⟨D, q, hq, hJq.symm, hDV, hDE⟩

end DifferentialGeometry.Topology.PiecewiseLinear
