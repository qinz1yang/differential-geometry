import DifferentialGeometry.Topology.Homology.HurewiczThree
import DifferentialGeometry.Topology.Homology.HurewiczTwo
import DifferentialGeometry.Topology.Homology.Hurewicz

noncomputable section

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

theorem hurewicz_two_isomorphism (x : X)
    (c : integralSingularHomology 2 (liftedHomotopySphere.{u} 1))
    (hc : IsSphereHomologyGenerator 1 c) :
    Function.Bijective (sphereHurewicz 1 x c) ∧
      ∀ a b : HomotopyGroup (Fin 2) X x,
        sphereHurewicz 1 x c (a * b) = sphereHurewicz 1 x c a + sphereHurewicz 1 x c b :=
  IsSphereHurewiczIsomorphism.of_isSphereHomologyGenerator 1 x hc
    (isSphereHurewiczIsomorphism_one x)

theorem hurewicz_three_isomorphism (x : X)
    (hπ₂ : Subsingleton (HomotopyGroup (Fin 2) X x))
    (c : integralSingularHomology 3 (liftedHomotopySphere.{u} 2))
    (hc : IsSphereHomologyGenerator 2 c) :
    Function.Bijective (sphereHurewicz 2 x c) ∧
      ∀ a b : HomotopyGroup (Fin 3) X x,
        sphereHurewicz 2 x c (a * b) = sphereHurewicz 2 x c a + sphereHurewicz 2 x c b := by
  let _ := hπ₂
  exact IsSphereHurewiczIsomorphism.of_isSphereHomologyGenerator 2 x hc
    (isSphereHurewiczIsomorphism_two x)

theorem bijective_sphereHurewicz_iff_bijective_freeSphereHomologyImage (n : ℕ) (x : X)
    (c : integralSingularHomology (n + 1) (liftedHomotopySphere.{u} n)) :
    Function.Bijective (sphereHurewicz n x c) ↔
      Function.Bijective (freeSphereHomologyImage (X := X) n c) :=
  Equiv.bijective_comp (homotopyGroupFreeSphereEquiv n x)
    (freeSphereHomologyImage (X := X) n c)

end DifferentialGeometry.Topology
