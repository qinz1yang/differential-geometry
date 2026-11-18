module

public import DifferentialGeometry.Geometry.Neck.SpatialCapFrontier
public import DifferentialGeometry.Topology.ThreeManifold.SphereFilling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapSlabCapture
public import DifferentialGeometry.Geometry.Neck.SpatialLevelEmbedding
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.CapFilling

@[expose] public section
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.Manifold

noncomputable section

open Set _root_.Metric Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M]
  {D : RealTimeInterval} {S : SolutionOn (I := ThreeSpaceModel) (M := M) D}
  {eps epsc t : ℝ} {p y : M} {U : Set M}


theorem _root_.DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_cap_filling_or_containment
    (nk : SpatialNeck (S.base.metric t) eps p) (heps : eps ≤ 1 / 8646)
    (q : Sphere 2) {level : ℝ} (hlevel : |level| ≤ 4) (hy : nk.map (q, level) = y)
    (cap : LocalCap S epsc y t U)
    (hdepth : ∀ z ∈ cap.tube,
      10000 / Real.sqrt (S.scalar t y) ≤ metricDistance (S.base.metric t) y z)
    {W R : Set M} (hW : closure (interior W) = W)
    (hconn : IsPreconnected (interior W)) (hR : IsClosed R)
    (hfront : frontier W = range (fun z : Sphere 2 => nk.map (z, level)) ∪ R)
    (hdis : Disjoint (range (fun z : Sphere 2 => nk.map (z, level))) R) :
    ∃ K : Set M, IsCompact K ∧ closure (interior K) = K ∧
      frontier K = range (fun z : Sphere 2 => nk.map (z, level)) ∧
      K ⊆ interior cap.core.carrier ∧
      (W ⊆ K ∨ K ∩ W = range (fun z : Sphere 2 => nk.map (z, level)) ∧
        closure (interior (W ∪ K)) = W ∪ K ∧ frontier (W ∪ K) = R ∧
        range (fun z : Sphere 2 => nk.map (z, level)) ⊆ interior (W ∪ K)) := by
  have hcapture := (DifferentialGeometry.Geometry.Neck.SpatialNeck.image_slab_subset_cap_core_of_center_in_slab nk) heps q hlevel hy cap hdepth
  exact (DifferentialGeometry.Geometry.Neck.SpatialNeck.exists_cap_filling_or_containment_of_sphere_subset nk) hlevel cap.coreModel
    (by
      rintro z ⟨v, rfl⟩
      exact hcapture ⟨(v, level), ⟨mem_univ _, abs_le.mp hlevel⟩, rfl⟩)
    hW hconn hR hfront hdis

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
