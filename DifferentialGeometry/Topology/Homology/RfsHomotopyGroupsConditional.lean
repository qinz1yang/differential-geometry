module

public import DifferentialGeometry.Topology.Manifold.Background
public import DifferentialGeometry.Topology.Homology.LowDegreeHurewicz

public section

noncomputable section

universe u

open DifferentialGeometry.Topology.Manifold.Background
namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology (integralSingularHomology)

open scoped ContDiff

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M]

theorem rfs_homotopy_groups_of_canonical_inputs (o : TangentOrientationSection M) (q : M)
    (hH₂ : Subsingleton (integralSingularHomology 2 M))
    (hgen : DifferentialGeometry.Topology.IsSphereHomologyGenerator.{u} 2
      DifferentialGeometry.Topology.cubeSphereFundamentalClass)
    (hcanonTwo : DifferentialGeometry.Topology.SphereHurewiczTwoCanonical M)
    (hcanonThree : DifferentialGeometry.Topology.SphereHurewiczThreeCanonical M) :
    Subsingleton (HomotopyGroup (Fin 2) M q) ∧ Function.Bijective (hurewiczThree q) := by
  let _ := o
  exact DifferentialGeometry.Topology.rfs_homotopy_groups_of_sphereHurewiczCanonical
    q hH₂ hgen hcanonTwo hcanonThree

end DifferentialGeometry.Topology
