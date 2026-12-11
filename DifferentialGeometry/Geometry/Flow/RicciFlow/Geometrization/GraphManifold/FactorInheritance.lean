module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FactorInheritance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.SphereInstances

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold

universe u

theorem graphPrimeStructure_of_factorInheritance
    (hF : GraphManifold.RawPresentationFactorInheritance.{u}) : GraphManifold.GraphPrimeStructure.{u} := by
  suffices h : ∀ n, ∀ N : ConnectedClosedOrientedManifold.{u} 3,
      fundamentalGroupRank N = n → Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier N) →
      ∃ L : List (ConnectedClosedOrientedManifold.{u} 3),
        (∀ Q ∈ L, IsPrime Q ∧ Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier Q))) ∧
        Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
          (finiteConnectedSum L).toClosedOrientedManifold N.toClosedOrientedManifold) from
    fun M G => h _ M rfl G
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N hN G
    subst hN
    by_cases hP : IsPrime N
    · refine ⟨[N], fun Q hQ => ?_, ⟨ClosedOrientedManifold.OrientedDiffeomorph.refl _⟩⟩
      obtain rfl := List.mem_singleton.mp hQ
      exact ⟨hP, ⟨G⟩⟩
    · obtain ⟨A, B, ⟨e⟩, hA, hB⟩ := PrimeDecomposition.exists_nontrivial_splitting_of_not_isPrime N hP
      obtain ⟨hlA, hlB⟩ := fundamentalGroupRank_lt_of_connectedSum A B N e hA hB
      obtain ⟨⟨GA⟩, ⟨GB⟩⟩ := hF N A B G ⟨e⟩ hA hB
      obtain ⟨LA, hLA, ⟨eA⟩⟩ := ih _ hlA A rfl GA
      obtain ⟨LB, hLB, ⟨eB⟩⟩ := ih _ hlB B rfl GB
      obtain ⟨f⟩ := DifferentialGeometry.Topology.finiteConnectedSum_append_orientedDiffeomorph LA LB
      obtain ⟨g⟩ := nonempty_orientedDiffeomorph_connectedSum_of_orientedDiffeomorph eA eB
      exact ⟨LA ++ LB, fun Q hQ => (List.mem_append.mp hQ).elim (hLA Q) (hLB Q),
        ⟨(f.trans g).trans e⟩⟩

theorem exists_prime_decomposition_of_rawGraphPresentation_of_factorInheritance
    (hF : GraphManifold.RawPresentationFactorInheritance.{u}) (M : ConnectedClosedOrientedManifold.{u} 3)
    (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) :
    ∃ D : DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition M,
      ∀ i : Fin D.factors.length,
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier (D.factors.get i))) :=
  exists_prime_decomposition_of_rawGraphPresentation_of_graphPrimeStructure
    (graphPrimeStructure_of_factorInheritance hF) M G

theorem geometrizes_of_rawGraphPresentation_of_factorInheritance
    (hF : GraphManifold.RawPresentationFactorInheritance.{u})
    (hgeo : ∀ P : ConnectedClosedOrientedManifold.{u} 3, DifferentialGeometry.Topology.ThreeManifold.IsPrime P →
      Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier P) →
        Nonempty (DifferentialGeometry.Topology.ThreeManifold.GeometricDecomposition P))
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) : DifferentialGeometry.Topology.ThreeManifold.Geometrizes M :=
  geometrizes_of_rawGraphPresentation_of_graphPrimeStructure
    (graphPrimeStructure_of_factorInheritance hF) hgeo M G

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold
