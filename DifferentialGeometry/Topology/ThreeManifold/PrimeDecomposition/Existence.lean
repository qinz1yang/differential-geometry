import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Rank
import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Splitting
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.PrimeDecomposition.Splitting
import DifferentialGeometry.Topology.Manifold.ClosedOriented
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.Construction
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.FiniteCongruence
import DifferentialGeometry.Topology.ThreeManifold.ConnectedSum.OrientedCongruence
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Prime

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
universe u

namespace DifferentialGeometry.Topology

private def primeDecompositionSingleton (M : ConnectedClosedOrientedManifold.{u} 3)
    (hM : DifferentialGeometry.Topology.ThreeManifold.IsPrime M) : DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition M where
  factors := [M]
  factors_nonempty := List.cons_ne_nil _ _
  prime := fun _ hP => List.mem_singleton.mp hP ▸ hM
  reconstruction := ClosedOrientedManifold.OrientedDiffeomorph.refl _

private theorem nonempty_primeDecomposition_of_connectedSum
    {A B M : ConnectedClosedOrientedManifold.{u} 3}
    (e : ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum A B).toClosedOrientedManifold M.toClosedOrientedManifold)
    (DA : DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition A) (DB : DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition B) :
    Nonempty (DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition M) := by
  obtain ⟨f⟩ := DifferentialGeometry.Topology.finiteConnectedSum_append_orientedDiffeomorph DA.factors DB.factors
  obtain ⟨g⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph
    DA.reconstruction DB.reconstruction
  exact ⟨{ factors := DA.factors ++ DB.factors
           factors_nonempty := fun h => DA.factors_nonempty (List.append_eq_nil_iff.mp h).1
           prime := fun P hP => (List.mem_append.mp hP).elim (DA.prime P) (DB.prime P)
           reconstruction := (f.trans g).trans e }⟩

theorem exists_primeDecomposition (M : ConnectedClosedOrientedManifold.{u} 3) :
    Nonempty (DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition M) := by
  suffices h : ∀ n, ∀ N : ConnectedClosedOrientedManifold.{u} 3,
      fundamentalGroupRank N = n → Nonempty (DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition N) from
    h _ M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hN
    subst hN
    by_cases hP : DifferentialGeometry.Topology.ThreeManifold.IsPrime N
    · exact ⟨primeDecompositionSingleton N hP⟩
    · obtain ⟨A, B, ⟨e⟩, hA, hB⟩ := exists_nontrivial_splitting_of_not_isPrime N hP
      obtain ⟨hlA, hlB⟩ := fundamentalGroupRank_lt_of_connectedSum A B N e hA hB
      obtain ⟨DA⟩ := ih _ hlA A rfl
      obtain ⟨DB⟩ := ih _ hlB B rfl
      exact nonempty_primeDecomposition_of_connectedSum e DA DB

end DifferentialGeometry.Topology
