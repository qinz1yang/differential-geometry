import DifferentialGeometry.Geometry.Neck.Spatial
import DifferentialGeometry.Topology.Manifold.ImmersionCriterion
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.SliceEmbedding

noncomputable section

open Set Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.RicciFlow.Surgery.Topology

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric ThreeSpaceModel M} {eps : ℝ} {p : M}

theorem SpatialNeck.isSmoothEmbedding_level
    (nk : SpatialNeck g eps p) {level : ℝ} (hlevel : |level| < eps⁻¹) :
    IsSmoothEmbedding SphereModel ThreeSpaceModel ∞ (fun q : Sphere 2 => nk.map (q, level)) := by
  have h := DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.isSmoothEmbedding_slice
    (I := SphereModel) (J := ThreeSpaceModel) (B := Sphere 2) (M := M) nk.map level
    (fun q => nk.domain ⟨mem_univ q, (abs_lt.mp hlevel).1, (abs_lt.mp hlevel).2⟩)
  exact (fun (_ : T2Space M) => h) inferInstance

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
