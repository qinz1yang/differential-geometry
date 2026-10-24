import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Opposite
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSummandConditional

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def NonsphereFactorOccurrence : Prop :=
  ∀ (M : ConnectedClosedOrientedManifold.{u} 3)
    (L K : List (ConnectedClosedOrientedManifold.{u} 3)),
    (∀ Q ∈ L, DifferentialGeometry.Topology.ThreeManifold.IsPrime Q ∧
      ¬ Nonempty (Q.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier)) →
    (∀ Q ∈ K, DifferentialGeometry.Topology.ThreeManifold.IsPrime Q ∧
      ¬ Nonempty (Q.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier)) →
    ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum L).toClosedOrientedManifold M.toClosedOrientedManifold →
    ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum K).toClosedOrientedManifold M.toClosedOrientedManifold →
    ∀ P ∈ K, ∃ Q ∈ L, Nonempty (Q.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ P.Carrier)

theorem nonsphereFactorOccurrence_of_primeDecompositionUnique :
    PrimeDecompositionUnique.{u} → NonsphereFactorOccurrence.{u} := by
  intro hU M L K hL hK eL eK P hP
  obtain ⟨Q, hQ, ⟨g⟩⟩ := hU M L K hL hK eL eK P hP
  exact ⟨Q, hQ, ⟨g.1⟩⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
