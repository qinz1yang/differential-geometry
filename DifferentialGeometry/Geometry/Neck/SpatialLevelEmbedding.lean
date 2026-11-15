module

public import DifferentialGeometry.Geometry.Neck.Spatial
public import DifferentialGeometry.Topology.Manifold.SliceEmbedding

@[expose] public section

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold Topology.Manifold.ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric Topology.Manifold.ThreeSpaceModel M} {eps : ℝ} {p : M}

theorem SpatialNeck.isSmoothEmbedding_level
    (nk : SpatialNeck g eps p) {level : ℝ} (hlevel : |level| < eps⁻¹) :
    IsSmoothEmbedding SphereModel Topology.Manifold.ThreeSpaceModel ∞ (fun q : Sphere 2 => nk.map (q, level)) := by
  have h := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.isSmoothEmbedding_slice
    (I := SphereModel) (J := Topology.Manifold.ThreeSpaceModel) (B := Sphere 2) (M := M) nk.map level
    (fun q => nk.domain ⟨mem_univ q, (abs_lt.mp hlevel).1, (abs_lt.mp hlevel).2⟩)
  exact (fun (_ : T2Space M) => h) inferInstance

end DifferentialGeometry.Geometry.Neck
