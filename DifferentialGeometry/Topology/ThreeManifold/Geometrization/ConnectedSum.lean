module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.PrimeSummand
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphereExample
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Transport
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteCongruence
public import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteLawInstances

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem geometricDecomposition_of_finiteConnectedSum_of_isPrime
    {P : ConnectedClosedOrientedManifold.{u} 3} (hP : IsPrime P)
    (L : List (ConnectedClosedOrientedManifold.{u} 3))
    (hL : ∀ Q ∈ L, Nonempty (GeometricDecomposition Q))
    (e : ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum L).toClosedOrientedManifold P.toClosedOrientedManifold) :
    Nonempty (GeometricDecomposition P) := by
  induction L with
  | nil =>
    rw [finiteConnectedSum_nil] at e
    exact ⟨(NoCuts.geometricDecomposition standardThreeSphereLift sphereLiftStructure).transport e⟩
  | cons Q L ih =>
    rcases diffeomorph_sphere_or_orientedDiffeomorph_of_finiteConnectedSum_of_isPrime hP e
      ⟨0, Nat.succ_pos _⟩ with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · obtain ⟨s⟩ := nonempty_orientedDiffeomorph_standardThreeSphereLift_of_diffeomorph Q f
      obtain ⟨a⟩ : Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (finiteConnectedSum (Q :: L)).toClosedOrientedManifold
          (connectedSum Q (finiteConnectedSum L)).toClosedOrientedManifold) :=
        DifferentialGeometry.Topology.finiteConnectedSum_append_orientedDiffeomorph [Q] L
      obtain ⟨c⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph s
        (ClosedOrientedManifold.OrientedDiffeomorph.refl
          (finiteConnectedSum L).toClosedOrientedManifold)
      obtain ⟨l⟩ := connectedSum_sphere_left (finiteConnectedSum L)
      exact ih (fun R hR => hL R (List.mem_cons_of_mem Q hR)) ((a.trans (c.trans l)).symm.trans e)
    · obtain ⟨DQ⟩ := hL Q List.mem_cons_self
      exact ⟨DQ.transport f⟩

end DifferentialGeometry.Topology.ThreeManifold
