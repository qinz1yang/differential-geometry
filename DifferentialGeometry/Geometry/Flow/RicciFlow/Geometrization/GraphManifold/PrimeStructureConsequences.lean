module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSummandConditional
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.PrimeDecomposition.Transport

public section

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold

universe u

theorem exists_prime_decomposition_of_rawGraphPresentation_of_structure
    (hS : GraphManifold.GraphPrimeStructure.{u})
    (G₀ : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier standardThreeSphereLift.{u}))
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) :
    ∃ D : DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition M,
      ∀ i : Fin D.factors.length,
        Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier (D.factors.get i))) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := hS M G
  cases L with
  | nil =>
    refine ⟨PrimeDecomposition.standardThreeSphereLiftPrimeDecomposition.transport e, fun i => ?_⟩
    rw [List.mem_singleton.mp (List.get_mem _ i)]
    exact ⟨G₀⟩
  | cons P L =>
    exact ⟨⟨P :: L, List.cons_ne_nil P L, fun Q hQ => (hL Q hQ).1, e⟩,
      fun i => (hL _ (List.get_mem _ i)).2⟩

theorem geometrizes_of_rawGraphPresentation_of_structure
    (hS : GraphManifold.GraphPrimeStructure.{u})
    (G₀ : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier standardThreeSphereLift.{u}))
    (hgeo : ∀ P : ConnectedClosedOrientedManifold.{u} 3, DifferentialGeometry.Topology.ThreeManifold.IsPrime P →
      Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier P) →
        Nonempty (DifferentialGeometry.Topology.ThreeManifold.GeometricDecomposition P))
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (G : Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier M)) : DifferentialGeometry.Topology.ThreeManifold.Geometrizes M := by
  obtain ⟨D, hD⟩ := exists_prime_decomposition_of_rawGraphPresentation_of_structure hS G₀ M G
  refine ⟨{ primeData := D, geometricFactors := fun i => ?_ }⟩
  exact Classical.choice
    (hgeo (D.factors.get i) (D.prime _ (List.get_mem _ _)) (Classical.choice (hD i)))

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold
