module

public import DifferentialGeometry.Geometry.Thurston.FlatPrime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.PrimeDecomposition.PrimeOfIrreducible
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isPrime_of_isCoveringMap (P : ConnectedClosedOrientedManifold.{u} 3)
    {p : E3 → P.Carrier} (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    (hlocal : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p) : ThreeManifold.IsPrime P :=
  PrimeDecomposition.isPrime_of_isIrreducible P (ThreeManifold.isIrreducible_of_isCoveringMap P hp hsurj hlocal)

theorem flatStructurePrime :
    ∀ P : ConnectedClosedOrientedManifold.{u} 3,
      ∀ g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier, g.model = .euclidean → ThreeManifold.IsPrime P :=
  fun P g hg => PrimeDecomposition.isPrime_of_isIrreducible P (Thurston.isIrreducible_of_euclidean P g hg)

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston
