import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSummandConditional
import DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition.Transport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.PrimeDecomposition.Transport
import DifferentialGeometry.Topology.Manifold.ClosedOriented
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Prime
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.Statement
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Presentation
import DifferentialGeometry.Topology.ThreeManifold.StandardSphere

set_option autoImplicit false

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

universe u

theorem exists_prime_decomposition_of_rawGraphPresentation_of_structure
    (hS : GraphPrimeStructure.{u})
    (G₀ : RawGraphPresentation (NoCuts.carrier standardThreeSphereLift.{u}))
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (G : RawGraphPresentation (NoCuts.carrier M)) :
    ∃ D : DifferentialGeometry.Topology.ThreeManifold.PrimeDecomposition M,
      ∀ i : Fin D.factors.length,
        Nonempty (RawGraphPresentation (NoCuts.carrier (D.factors.get i))) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := hS M G
  cases L with
  | nil =>
    refine ⟨standardThreeSphereLiftPrimeDecomposition.transport e, fun i => ?_⟩
    rw [List.mem_singleton.mp (List.get_mem _ i)]
    exact ⟨G₀⟩
  | cons P L =>
    exact ⟨⟨P :: L, List.cons_ne_nil P L, fun Q hQ => (hL Q hQ).1, e⟩,
      fun i => (hL _ (List.get_mem _ i)).2⟩

theorem geometrizes_of_rawGraphPresentation_of_structure
    (hS : GraphPrimeStructure.{u})
    (G₀ : RawGraphPresentation (NoCuts.carrier standardThreeSphereLift.{u}))
    (hgeo : ∀ P : ConnectedClosedOrientedManifold.{u} 3, DifferentialGeometry.Topology.ThreeManifold.IsPrime P →
      RawGraphPresentation (NoCuts.carrier P) →
        Nonempty (DifferentialGeometry.Topology.ThreeManifold.GeometricDecomposition P))
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (G : RawGraphPresentation (NoCuts.carrier M)) : DifferentialGeometry.Topology.ThreeManifold.Geometrizes M := by
  obtain ⟨D, hD⟩ := exists_prime_decomposition_of_rawGraphPresentation_of_structure hS G₀ M G
  refine ⟨{ primeData := D, geometricFactors := fun i => ?_ }⟩
  exact Classical.choice
    (hgeo (D.factors.get i) (D.prime _ (List.get_mem _ _)) (Classical.choice (hD i)))

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
