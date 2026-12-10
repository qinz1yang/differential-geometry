module

public import DifferentialGeometry.Topology.Algebra.Group.FreeProduct.Commutative
public import DifferentialGeometry.Topology.ThreeManifold.Poincare
import all DifferentialGeometry.Topology.ThreeManifold.StandardFactors

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
universe u v w

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization

theorem isPrime_of_freelyIndecomposable (P : ConnectedClosedOrientedManifold.{u} 3)
    (p : P.Carrier) (hp : DifferentialGeometry.Topology.Algebra.Group.FreeProduct.FreelyIndecomposable (FundamentalGroup P.Carrier p)) :
    ThreeManifold.IsPrime P := by
  intro A B hd
  obtain ⟨d⟩ := hd
  let e := (fundamentalGroupMulEquivOfHomotopyEquiv d.toHomeomorph.toHomotopyEquiv
    p (d p) rfl).trans
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
      (d p) (chosenPoint (connectedSum A B))).trans
        (connectedSumBasedFreeProduct_of_orientedBallCharts A B).some)
  rcases hp _ _ ⟨e⟩ with hA | hB
  · let : SimplyConnectedSpace A.Carrier :=
      (VanKampen.simplyConnectedSpace_iff_fundamentalGroup_subsingleton
        A.Carrier (chosenPoint A)).mpr hA
    obtain ⟨f⟩ := DifferentialGeometry.Topology.smooth_poincare_conjecture A.Carrier
    exact Or.inl ⟨f.trans standardThreeSphereLiftDiffeomorph⟩
  · let : SimplyConnectedSpace B.Carrier :=
      (VanKampen.simplyConnectedSpace_iff_fundamentalGroup_subsingleton
        B.Carrier (chosenPoint B)).mpr hB
    obtain ⟨f⟩ := DifferentialGeometry.Topology.smooth_poincare_conjecture B.Carrier
    exact Or.inr ⟨f.trans standardThreeSphereLiftDiffeomorph⟩

theorem isPrime_of_finite_fundamentalGroup (P : ConnectedClosedOrientedManifold.{u} 3)
    (p : P.Carrier) [Finite (FundamentalGroup P.Carrier p)] : ThreeManifold.IsPrime P :=
  isPrime_of_freelyIndecomposable P p (DifferentialGeometry.Topology.Algebra.Group.FreeProduct.finite_freelyIndecomposable _)

theorem isPrime_of_commutative_fundamentalGroup (P : ConnectedClosedOrientedManifold.{u} 3)
    (p : P.Carrier) (hc : ∀ a b : FundamentalGroup P.Carrier p, a * b = b * a) :
    ThreeManifold.IsPrime P :=
  isPrime_of_freelyIndecomposable P p (DifferentialGeometry.Topology.Algebra.Group.FreeProduct.commutative_freelyIndecomposable _ hc)

theorem isPrime_of_isStandardFactor (P : ConnectedClosedOrientedManifold.{u} 3)
    (h : isStandardFactor P) : ThreeManifold.IsPrime P := by
  let p := chosenPoint P
  rcases h with ⟨G, ⟨f⟩⟩ | ⟨f, _hf⟩
  · let e := (fundamentalGroupMulEquivOfHomotopyEquiv f.val.toHomeomorph.toHomotopyEquiv
      p (f.val p) rfl).trans (G.fundamentalGroupManifoldEquiv (f.val p))
    let : Finite (FundamentalGroup P.Carrier p) := Finite.of_equiv G.group e.symm.toEquiv
    exact isPrime_of_finite_fundamentalGroup P p
  · let e := (fundamentalGroupMulEquivOfHomotopyEquiv f.toHomeomorph.toHomotopyEquiv
      p (f p) rfl).trans (exists_fundamentalGroupMulEquivInt_sphereTwoTimesCircle (f p)).some
    apply isPrime_of_commutative_fundamentalGroup P p
    intro a b
    apply e.injective
    simpa only [map_mul] using mul_comm (e a) (e b)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization
