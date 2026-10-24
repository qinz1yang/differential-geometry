import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
import DifferentialGeometry.Topology.ThreeManifold.Poincare
import DifferentialGeometry.Topology.VanKampen.Pi1FiniteConnectedSumSimplyConnected
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphereExample

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold
universe u

theorem isPrime_of_simplyConnected (P : ConnectedClosedOrientedManifold.{u} 3)
    [SimplyConnectedSpace P.Carrier] : IsPrime P := by
  intro A B hd
  obtain ⟨d⟩ := hd
  have : SimplyConnectedSpace (finiteConnectedSum [A, B]).Carrier :=
    d.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  have : SimplyConnectedSpace A.Carrier :=
    simplyConnectedSpace_of_mem_finiteConnectedSum [A, B] A (by simp)
  obtain ⟨f⟩ := DifferentialGeometry.Topology.smooth_poincare_conjecture A.Carrier
  exact Or.inl ⟨f.trans standardThreeSphereLiftDiffeomorph⟩

def sphereCertificate : GeometrizationCertificate standardThreeSphereLift.{u} := by
  let : SimplyConnectedSpace standardThreeSphere.Carrier :=
    inferInstanceAs (SimplyConnectedSpace SphereThree)
  let : SimplyConnectedSpace standardThreeSphereLift.{u}.Carrier :=
    Homeomorph.ulift.toHomotopyEquiv.simplyConnectedSpace
  refine {
    primeData := {
      factors := [standardThreeSphereLift]
      factors_nonempty := by simp
      prime := ?_
      reconstruction := ClosedOrientedManifold.OrientedDiffeomorph.refl _ }
    geometricFactors := ?_ }
  · intro F hF
    have h : F = standardThreeSphereLift := List.mem_singleton.mp hF
    subst F
    exact isPrime_of_simplyConnected _
  · intro i
    simpa using NoCuts.geometricDecomposition standardThreeSphereLift sphereLiftStructure

theorem standardThreeSphereLift_geometrizes : Geometrizes standardThreeSphereLift.{u} :=
  ⟨sphereCertificate⟩

end DifferentialGeometry.Topology.ThreeManifold
