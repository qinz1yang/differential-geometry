/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.Collar.Bicollar.BicollarLocalSide
public import DifferentialGeometry.Topology.PiecewiseLinear.BicollarEmbedding
public import DifferentialGeometry.Topology.PiecewiseLinear.ChartImagePLCell
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnClosure
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellBoundaryLocal
public import DifferentialGeometry.Topology.PiecewiseLinear.IncidentEdges
public import DifferentialGeometry.Topology.PiecewiseLinear.TetraCarriers

public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace E3 M₁]
  [MetricSpace M₂] [ChartedSpace E3 M₂]
  {U : Set M₁} {h : M₁ → M₂} {η : M₁ → ℝ}
  {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : CutLabelOf 𝒦 𝒦' → Set M₁}
  {H : Finset Ea → Set M₂} {cr : VertexIndex 𝒦 𝒦' → Finset Ea} {f₁ : M₁ → M₂}
  {fbl fblBd tgtD tgtDBd : SimplexIndex 𝒦 3 → Set M₂}
  {tgtA tgtABd : ArcIndex 𝒦 𝒦' → Set M₂}
  {tgtP : MarkIndex 𝒦 𝒦' → Set M₂}

omit [FiniteDimensional ℝ Ea] [MetricSpace M₂] [ChartedSpace E3 M₂] in
theorem CutFrame.vertexBallImage_inter_inter_eq_empty
    (hcut : CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : InjOn f₁ (cutNeighborhood src))
    {w₁ w₂ w₃ : VertexIndex 𝒦 𝒦'} (h₁₂ : w₁ ≠ w₂) (h₁₃ : w₁ ≠ w₃)
    (h₂₃ : w₂ ≠ w₃) :
    vertexBallImage src f₁ w₁ ∩ vertexBallImage src f₁ w₂ ∩
      vertexBallImage src f₁ w₃ = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  obtain ⟨⟨hx₁, hx₂⟩, hx₃⟩ := hx
  obtain ⟨e, hxe⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁ h₁₂ hx₁ hx₂
  obtain ⟨a, b, -, habe, -⟩ := hcut.splitDiskImage_eq_inter hf₁ e
  have hw : ∀ w : VertexIndex 𝒦 𝒦',
      x ∈ vertexBallImage src f₁ w → w = a ∨ w = b := fun w hxw =>
    eq_or_eq_of_vertexIndex_subset e habe
      (hcut.subset_of_mem_splitDiskImage hf₁ hxe hxw)
  rcases hw w₁ hx₁ with h1 | h1 <;> rcases hw w₂ hx₂ with h2 | h2 <;>
    rcases hw w₃ hx₃ with h3 | h3
  all_goals first
    | exact h₁₂ (h1.trans h2.symm)
    | exact h₁₃ (h1.trans h3.symm)
    | exact h₂₃ (h2.trans h3.symm)

omit [FiniteDimensional ℝ Ea] in
theorem NormalPlus.exists_mem_nhds_frontier_subset_residual
    (hdata : NormalPlus U h η 𝒦 𝒦' src srcBd H cr f₁
      (vertexBallImage src f₁) (vertexBallImage srcBd f₁)
      (splitDiskImage src f₁) (splitDiskImage srcBd f₁) fbl fblBd)
    {t : SimplexIndex 𝒦 4} {R W : Set M₂} (hR : IsPLCellOn 3 R (frontier R))
    (hfr : frontier R ⊆ (⋃ (w : VertexIndex 𝒦 𝒦') (_ : Incident w.1 t.1),
        vertexBallImage src f₁ w) ∪
      ⋃ (s : SimplexIndex 𝒦 3) (_ : Incident s.1 t.1), tgtD s)
    (hint : Disjoint (interior R) (⋃ (w : VertexIndex 𝒦 𝒦')
      (_ : Incident w.1 t.1), vertexBallImage src f₁ w))
    (hDc : ∀ s, IsClosed (tgtD s)) (hW : IsPLCellOn 3 W (frontier W))
    (hWt : W ⊆ ⋃ (w : VertexIndex 𝒦 𝒦') (_ : Incident w.1 t.1),
      vertexBallImage src f₁ w)
    {y : M₂} (hyR : y ∈ R) (hyW : y ∈ frontier W)
    (hyV : ∀ w : VertexIndex 𝒦 𝒦', Incident w.1 t.1 →
      y ∈ vertexBallImage src f₁ w → vertexBallImage src f₁ w ⊆ W)
    (hyD : ∀ s : SimplexIndex 𝒦 3, Incident s.1 t.1 → y ∉ tgtD s) :
    ∃ U ∈ 𝓝 y, U ∩ frontier W ⊆ R ∧ U \ W ⊆ interior R := by
  have hcut := hdata.1
  have hf₁ := hdata.2.2.1.2.2.1
  have hVfin := finite_setOf_incident_graphIndex hcut.2.1 (graphSkeletonSpace 𝒦)
    1 t.2.1
  have hVc : ∀ u, IsClosed (vertexBallImage src f₁ u) := fun u =>
    (hcut.isPLCellOn_vertexBallImage hf₁ u).isCompact.isClosed
  have hfin : {u : VertexIndex 𝒦 𝒦' |
      Incident u.1 t.1 ∧ y ∉ vertexBallImage src f₁ u}.Finite :=
    hVfin.subset fun u hu => hu.1
  let F := (⋃ u ∈ {u : VertexIndex 𝒦 𝒦' |
      Incident u.1 t.1 ∧ y ∉ vertexBallImage src f₁ u},
        vertexBallImage src f₁ u) ∪
      ⋃ s ∈ {s : SimplexIndex 𝒦 3 | Incident s.1 t.1}, tgtD s
  have hFc : IsClosed F :=
    (hfin.isClosed_biUnion fun u _ => hVc u).union
      ((finite_setOf_incident t).isClosed_biUnion fun s _ => hDc s)
  obtain ⟨chart, hchart, -, hVchart, -⟩ := hdata.exists_chart_tetrahedron t
  have hWsrc : W ⊆ chart.source := hWt.trans (iUnion₂_subset fun w hw => hVchart w hw)
  refine hW.exists_mem_nhds_of_inter_frontier_subset_in_chart hR hchart hWsrc
    hFc.isOpen_compl ?_ (hint.mono_right (interior_subset.trans hWt)) ?_ hyR hyW
  · rintro z ⟨hzF, hzR⟩
    rcases hfr hzR with hz | hz
    · obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp hz
      by_cases hyu : y ∈ vertexBallImage src f₁ u
      · exact hyV u hu hyu hzu
      · exact (hzF (Or.inl (mem_iUnion₂.mpr ⟨u, ⟨hu, hyu⟩, hzu⟩))).elim
    · exact (hzF (Or.inr hz)).elim
  · rintro (hy | hy)
    · obtain ⟨u, ⟨-, hu⟩, hyu⟩ := mem_iUnion₂.mp hy
      exact hu hyu
    · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.mp hy
      exact hyD s hs hys

end DifferentialGeometry.Topology.PiecewiseLinear
