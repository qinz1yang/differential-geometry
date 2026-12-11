module

public import DifferentialGeometry.Geometry.Neck.Spatial
public import DifferentialGeometry.Topology.Manifold.SliceEmbedding

public section

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Topology.Homotopy.LoopModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {eps : ℝ} {p : M}

theorem SpatialNeck.isSmoothEmbedding_level
    (nk : SpatialNeck g eps p) {level : ℝ} (hlevel : |level| < eps⁻¹) :
    IsSmoothEmbedding SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ (fun q : Sphere 2 => nk.map (q, level)) := by
  have h := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.isSmoothEmbedding_slice
    (I := SphereModel) (J := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (B := Sphere 2) (M := M) nk.map level
    (fun q => nk.domain ⟨mem_univ q, (abs_lt.mp hlevel).1, (abs_lt.mp hlevel).2⟩)
  exact (fun (_ : T2Space M) => h) inferInstance

end DifferentialGeometry.Geometry.Neck
