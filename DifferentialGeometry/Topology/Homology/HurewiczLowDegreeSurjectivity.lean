module

public import DifferentialGeometry.Topology.Homology.Hurewicz

@[expose] public section

noncomputable section

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X]

theorem surjective_sphereHurewicz_two [SimplyConnectedSpace X] (x : X)
    (c : integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
    (hc : IsSphereHomologyGenerator 1 c) :
    Function.Surjective (sphereHurewicz 1 x c) :=
  (IsSphereHurewiczIsomorphism.of_isSphereHomologyGenerator 1 x hc
    (isSphereHurewiczIsomorphism_one x)).1.2

theorem surjective_sphereHurewicz_three [SimplyConnectedSpace X]
    (x : X) [Subsingleton (HomotopyGroup (Fin 2) X x)]
    (c : integralSingularHomology 3 (liftedHomotopySphere.{u} 2))
    (hc : IsSphereHomologyGenerator 2 c) :
    Function.Surjective (sphereHurewicz 2 x c) :=
  (IsSphereHurewiczIsomorphism.of_isSphereHomologyGenerator 2 x hc
    (isSphereHurewiczIsomorphism_two x)).1.2

end DifferentialGeometry.Topology
