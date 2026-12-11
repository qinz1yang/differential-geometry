module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.PrimeSummand
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteCongruence
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteLawInstances

@[expose] public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology

theorem exists_nonsphere_finiteConnectedSum (L : List (ConnectedClosedOrientedManifold.{u} 3)) :
    ∃ K : List (ConnectedClosedOrientedManifold.{u} 3),
      (∀ P ∈ K, P ∈ L ∧
        ¬ Nonempty (P.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier)) ∧
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum K).toClosedOrientedManifold
        (finiteConnectedSum L).toClosedOrientedManifold) := by
  induction L with
  | nil => exact ⟨[], by simp, ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩
  | cons P L ih =>
    obtain ⟨K, hK, ⟨e⟩⟩ := ih
    obtain ⟨a⟩ : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum (P :: L)).toClosedOrientedManifold
        (connectedSum P (finiteConnectedSum L)).toClosedOrientedManifold) :=
      DifferentialGeometry.Topology.finiteConnectedSum_append_orientedDiffeomorph [P] L
    by_cases hP :
        Nonempty (P.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ standardThreeSphereLift.{u}.Carrier)
    · refine ⟨K, fun Q hQ => ⟨List.mem_cons_of_mem P (hK Q hQ).1, (hK Q hQ).2⟩, ?_⟩
      obtain ⟨f⟩ := hP
      obtain ⟨s⟩ := nonempty_orientedDiffeomorph_standardThreeSphereLift_of_diffeomorph P f
      obtain ⟨c⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph s
        (ClosedOrientedManifold.OrientedDiffeomorph.refl
          (finiteConnectedSum L).toClosedOrientedManifold)
      obtain ⟨l⟩ := connectedSum_sphere_left (finiteConnectedSum L)
      exact ⟨e.trans (a.trans (c.trans l)).symm⟩
    · obtain ⟨b⟩ : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (finiteConnectedSum (P :: K)).toClosedOrientedManifold
          (connectedSum P (finiteConnectedSum K)).toClosedOrientedManifold) :=
        DifferentialGeometry.Topology.finiteConnectedSum_append_orientedDiffeomorph [P] K
      obtain ⟨c⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
        (ClosedOrientedManifold.OrientedDiffeomorph.refl P.toClosedOrientedManifold) e
      refine ⟨P :: K, fun Q hQ => ?_, ⟨b.trans (c.trans a.symm)⟩⟩
      rcases List.mem_cons.mp hQ with rfl | hQ
      · exact ⟨List.mem_cons_self .., hP⟩
      · exact ⟨List.mem_cons_of_mem _ (hK Q hQ).1, (hK Q hQ).2⟩

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

def GraphPrimeStructure : Prop :=
  ∀ (M : ConnectedClosedOrientedManifold.{u} 3), Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M) →
    ∃ L : List (ConnectedClosedOrientedManifold.{u} 3),
      (∀ Q ∈ L, DifferentialGeometry.Topology.ThreeManifold.IsPrime Q ∧
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier Q))) ∧
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (finiteConnectedSum L).toClosedOrientedManifold M.toClosedOrientedManifold)

def PrimeDecompositionUnique : Prop :=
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
    ∀ P ∈ K, ∃ Q ∈ L, Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      Q.toClosedOrientedManifold P.toClosedOrientedManifold)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
