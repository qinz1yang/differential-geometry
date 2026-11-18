module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Topology.Connected.Basic
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.Manifold

universe u v

theorem isPreconnected_frontier_image_of_injective {P : Type (max u v)}
    [TopologicalSpace P] [ChartedSpace ThreeSpace P] [T2Space P]
    {N : Type v} [TopologicalSpace N] [ChartedSpace ThreeSpace N] [T2Space N]
    {f : N → P}
    (hf : IsLocalDiffeomorph ThreeSpaceModel ThreeSpaceModel ∞ f) (hinj : Function.Injective f) {D : Set N}
    (hD : IsCompact D) (h : IsPreconnected (frontier D)) : IsPreconnected (frontier (f '' D)) := by
  have he : Topology.IsOpenEmbedding f :=
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hf.contMDiff.continuous hinj
      hf.isOpenMap
  have hc : IsClosed (f '' D) := (hD.image he.continuous).isClosed
  rcases isEmpty_or_nonempty N with hN | hN
  · rw [Set.eq_empty_of_isEmpty D, image_empty, frontier_empty]
    exact isPreconnected_empty
  have himg := (he.toOpenPartialHomeomorph f).image_frontier_of_subset_source (s := D)
    (by simp) hD.isClosed (by simpa using hc)
  simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply] at himg
  rw [← himg]
  exact h.image _ he.continuous.continuousOn

end DifferentialGeometry.Topology
