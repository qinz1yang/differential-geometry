/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.LocallyFinite.LocallyFiniteFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.BallUnionFrontier
public import DifferentialGeometry.Topology.PiecewiseLinear.ExistsAnnularSplitBall
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBallTopology
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellPullback
public import DifferentialGeometry.Topology.PiecewiseLinear.PLCellBoundaryLocal
public import DifferentialGeometry.Topology.PiecewiseLinear.ImageLocalFiniteness
public import DifferentialGeometry.Topology.PiecewiseLinear.IncidentEdges
public import DifferentialGeometry.Topology.PiecewiseLinear.TargetCells
public import DifferentialGeometry.Topology.PiecewiseLinear.VertexPairModel

public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M₁ M₂ : Type u} [TopologicalSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
  [MetricSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₂]
  {U : Set M₁} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M₁ U}
  {src srcBd : CutLabelOf 𝒦 𝒦' → Set M₁} {f₁ : M₁ → M₂}

omit [FiniteDimensional ℝ Ea] in
theorem CutFrame.frontier_eventually_eq_vertex_pair
    (hcut : CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (cutNeighborhood src))
    (a b : VertexIndex 𝒦 𝒦') {x : M₂}
    (hx : x ∈ ⋃ w, vertexBallImage src f₁ w)
    (hother : ∀ w, w ≠ a → w ≠ b → x ∉ vertexBallImage src f₁ w) :
    ∀ᶠ y in 𝓝 x, y ∈ frontier (⋃ w, vertexBallImage src f₁ w) ↔
      y ∈ frontier (vertexBallImage src f₁ a ∪
        vertexBallImage src f₁ b) := by
  have hximage : x ∈ f₁ '' cutNeighborhood src := by
    change x ∈ f₁ '' (⋃ w, src (.vertexBall w))
    rw [image_iUnion]
    exact hx
  obtain ⟨O, hO, hxO, hfin⟩ :=
    exists_vertexBallImage_finite_neighborhood hcut hf₁ hximage
  exact eventually_mem_frontier_iUnion_iff_pair_of_finite_neighborhood
    (fun w => (hcut.isPLCellOn_vertexBallImage hf₁ w).isCompact.isClosed)
    hO hxO hfin a b hother

omit [FiniteDimensional ℝ Ea] in
theorem CutFrame.frontier_eventually_eq_vertexBallBoundary
    (hcut : CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (cutNeighborhood src))
    (w : VertexIndex 𝒦 𝒦') {x : M₂}
    (hxw : x ∈ vertexBallImage src f₁ w)
    (hxE : ∀ e : EdgeIndex 𝒦 𝒦', x ∉ splitDiskImage src f₁ e) :
    ∀ᶠ y in 𝓝 x, y ∈ frontier (⋃ v, vertexBallImage src f₁ v) ↔
      y ∈ vertexBallImage srcBd f₁ w := by
  have hlocal := hcut.frontier_eventually_eq_vertex_pair hf₁ w w
    (mem_iUnion.mpr ⟨w, hxw⟩) (by
      intro v hvw _ hxv
      obtain ⟨e, hxe⟩ := hcut.exists_mem_splitDiskImage_of_ne hf₁.injOn hvw hxv hxw
      exact hxE e hxe)
  simpa only [union_self, ← (hcut.isPLCellOn_vertexBallImage hf₁ w).boundary_eq_frontier]
    using hlocal

theorem CutFrame.splitDiskBoundary_subset_frontier_vertexBallImages
    (hcut : CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (cutNeighborhood src))
    (e : EdgeIndex 𝒦 𝒦') :
    splitDiskImage srcBd f₁ e ⊆ frontier (⋃ w, vertexBallImage src f₁ w) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hends, -, -⟩ :=
    id hcut
  obtain ⟨a, b, -, heab, heq⟩ := hends e
  obtain ⟨Bd, hpair⟩ := hcut.exists_vertex_pair_cell hf₁ a b e heq.symm
  have hN (w : VertexIndex 𝒦 𝒦') :
      src (.vertexBall w) ⊆ cutNeighborhood src :=
    subset_iUnion (fun w => src (.vertexBall w)) w
  have hinter : vertexBallImage src f₁ a ∩ vertexBallImage src f₁ b =
      splitDiskImage src f₁ e := by
    change f₁ '' src (.vertexBall a) ∩ f₁ '' src (.vertexBall b) = f₁ '' src (.splitDisk e)
    rw [← hf₁.injOn.image_inter (hN a) (hN b), ← heq]
  have hD := hcut.isPLCellOn_splitDiskImage hf₁ e
  have hD' := hD
  rw [← hinter] at hD'
  have hfr := (hcut.isPLCellOn_vertexBallImage hf₁ a).boundary_subset_frontier_union_of_model
    (hcut.isPLCellOn_vertexBallImage hf₁ b) hD' hpair
  intro x hx
  have hxE := hD.boundary_subset hx
  have hxN : x ∈ ⋃ w, vertexBallImage src f₁ w :=
    mem_iUnion.mpr ⟨a, (hinter.symm.subset hxE).1⟩
  have hlocal := hcut.frontier_eventually_eq_vertex_pair hf₁ a b hxN (by
    intro w hwa hwb hxw
    rcases eq_or_eq_of_vertexIndex_subset e heab
        (hcut.subset_of_mem_splitDiskImage hf₁.injOn hxE hxw) with hw | hw
    · exact hwa hw
    · exact hwb hw)
  exact hlocal.self_of_nhds.mpr (hfr hx)

theorem CutFrame.splitDiskImage_sdiff_subset_interior_vertexBallImages
    (hcut : CutFrame U 𝒦 𝒦' src srcBd)
    (hf₁ : IsPLHomeomorphInto 3 f₁ (cutNeighborhood src))
    (e : EdgeIndex 𝒦 𝒦') :
    splitDiskImage src f₁ e \ splitDiskImage srcBd f₁ e ⊆
      interior (⋃ w, vertexBallImage src f₁ w) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hends, -, -⟩ :=
    id hcut
  obtain ⟨a, b, -, -, heq⟩ := hends e
  obtain ⟨Bd, hpair⟩ := hcut.exists_vertex_pair_cell hf₁ a b e heq.symm
  have hN (w : VertexIndex 𝒦 𝒦') :
      src (.vertexBall w) ⊆ cutNeighborhood src :=
    subset_iUnion (fun w => src (.vertexBall w)) w
  have hinter : vertexBallImage src f₁ a ∩ vertexBallImage src f₁ b =
      splitDiskImage src f₁ e := by
    change f₁ '' src (.vertexBall a) ∩ f₁ '' src (.vertexBall b) = f₁ '' src (.splitDisk e)
    rw [← hf₁.injOn.image_inter (hN a) (hN b), ← heq]
  have hD := hcut.isPLCellOn_splitDiskImage hf₁ e
  rw [← hinter] at hD
  have hkey := (hcut.isPLCellOn_vertexBallImage hf₁ a).sdiff_subset_interior_union_of_model
    (hcut.isPLCellOn_vertexBallImage hf₁ b) hD hpair
  rw [hinter] at hkey
  exact hkey.trans (interior_mono (union_subset (subset_iUnion _ a) (subset_iUnion _ b)))

end DifferentialGeometry.Topology.PiecewiseLinear
