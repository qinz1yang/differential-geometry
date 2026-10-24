import DifferentialGeometry.Topology.ThreeManifold.Geometrization.StandardPrimes
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Gluing
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.Peripheral
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Sphere
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TwoSolidTori

set_option autoImplicit false

noncomputable section
open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.VanKampen
open scoped Manifold ContDiff Topology unitInterval

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert

section Algebra
variable {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Monoid (G i)] [Monoid H]
  {φ : ∀ i, H →* G i}

end Algebra

section FundamentalGroup
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

end FundamentalGroup

namespace ProductFibredPiece
variable {W : CompactCarrier.{u}} {T : TorusPresentation.{u} W} {i : Fin T.components.count}

end ProductFibredPiece

namespace TorusPresentation
variable {W : CompactCarrier.{u}} (G : TorusPresentation W) (j : Fin G.pairing.count)

section Separation

end Separation

section Collar

end Collar

section Pieces

end Pieces

section Region

end Region

end TorusPresentation

theorem isPrime_of_twoSolidTori {P : ConnectedClosedOrientedManifold.{u} 3}
    (G : TorusPresentation (NoCuts.carrier P)) (hc : G.pairing.count = 1)
    (S : ∀ i, SolidTorusPiece G i) : IsPrime P :=
  isPrime_of_commutative_fundamentalGroup P (G.seamTorus ⟨0, by omega⟩ torusBase)
    (G.mul_comm_of_twoSolidTori _ G.externalCount_eq_zero hc (S _) (S _))

end DifferentialGeometry.Topology.ThreeManifold.Seifert
