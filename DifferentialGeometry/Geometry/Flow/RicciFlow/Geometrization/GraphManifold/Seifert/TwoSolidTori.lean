module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.StandardPrimes
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TwoSolidTori

public section

set_option autoImplicit false

noncomputable section
open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology unitInterval

universe u

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert

section Algebra
variable {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Monoid (G i)] [Monoid H]
  {φ : ∀ i, H →* G i}

end Algebra

section FundamentalGroup
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

end FundamentalGroup

namespace ProductFibredPiece
variable {W : CompactCarrier.{u}} {T : Seifert.TorusPresentation.{u} W} {i : Fin T.components.count}

end ProductFibredPiece

namespace TorusPresentation
variable {W : CompactCarrier.{u}} (G : Seifert.TorusPresentation W) (j : Fin G.pairing.count)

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
    (G : Seifert.TorusPresentation (Geometrization.carrier P)) (hc : G.pairing.count = 1)
    (S : ∀ i, Seifert.SolidTorusPiece G i) : IsPrime P :=
  isPrime_of_commutative_fundamentalGroup P (G.seamTorus ⟨0, by omega⟩ Seifert.DehnFilling.torusBase)
    (G.mul_comm_of_twoSolidTori _ G.externalCount_eq_zero hc (S _) (S _))

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Seifert
