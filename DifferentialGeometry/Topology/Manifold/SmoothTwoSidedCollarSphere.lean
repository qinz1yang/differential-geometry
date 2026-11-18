module

public import DifferentialGeometry.Topology.Manifold.SmoothTwoSidedCollar
public import DifferentialGeometry.Topology.Manifold.SmoothBicollar
public import DifferentialGeometry.Topology.Embedding.Sphere

@[expose] public section

noncomputable section

open Set Topology Manifold
open scoped Manifold ContDiff Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.Topology

theorem nonempty_smoothTwoSidedCollar_roundSphere :
    Nonempty (SmoothTwoSidedCollar (𝓡 2) (𝓡 3)
      (Subtype.val : SphereTwo → EuclideanSpace ℝ (Fin 3))) :=
  exists_smoothTwoSidedCollar_of_smoothSphereEmbedding
    (Subtype.val : SphereTwo → EuclideanSpace ℝ (Fin 3))
    (isSmoothEmbedding_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2))

end DifferentialGeometry.Topology
