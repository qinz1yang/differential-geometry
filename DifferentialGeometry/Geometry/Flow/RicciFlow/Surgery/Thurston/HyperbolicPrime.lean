import DifferentialGeometry.Geometry.Thurston.FlatPrime
import DifferentialGeometry.Topology.Covering.PathLiftingCriterion
import DifferentialGeometry.Topology.ThreeManifold.TorusCut.Decomposition
import DifferentialGeometry.Geometry.Thurston.HyperbolicPrime
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.PrimeDecomposition.PrimeOfIrreducible

set_option autoImplicit false

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
  DifferentialGeometry.Geometry.Riemannian.Exponential
  DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry DifferentialGeometry.Topology

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isPrime_of_hyperbolicStructure (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .hyperbolic) :
    IsPrime P :=
  isPrime_of_isIrreducible P (isIrreducible_of_hyperbolicStructure P g hg)

theorem hyperbolicStructurePrime : HyperbolicStructurePrime.{u} :=
  fun P g hg => isPrime_of_hyperbolicStructure P g hg

theorem geometricDecomposition_of_hyperbolicStructure
    (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .hyperbolic) :
    ∃ D : PrimeDecomposition P,
      ∀ i : Fin D.factors.length, Nonempty (GeometricDecomposition (D.factors.get i)) := by
  refine ⟨PrimeDecomposition.ofIsPrime P (isPrime_of_hyperbolicStructure P g hg), ?_⟩
  rintro ⟨_ | n, hn⟩
  · exact ⟨NoCuts.geometricDecomposition P g⟩
  · exact absurd hn (by simp [PrimeDecomposition.ofIsPrime_factors])

theorem geometrizes_of_hyperbolicStructure (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .hyperbolic) :
    Geometrizes P := by
  obtain ⟨D, hD⟩ := geometricDecomposition_of_hyperbolicStructure P g hg
  exact ⟨{ primeData := D, geometricFactors := fun i => Classical.choice (hD i) }⟩

theorem exists_prime_geometric_decomposition_of_hyperbolic_torusDecomposition
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) M.Carrier) (hg : g.model = .hyperbolic)
    (D : DifferentialGeometry.Topology.TorusDecomposition M)
    (incompressible : D.reconstructionAtlas.Incompressible D.reconstruction)
    (geometry : D.components.Geometry) :
    ∃ P : PrimeDecomposition M,
      ∀ i : Fin P.factors.length, Nonempty (GeometricDecomposition (P.factors.get i)) := by
  refine ⟨PrimeDecomposition.ofIsPrime M (isPrime_of_hyperbolicStructure M g hg), ?_⟩
  rintro ⟨_ | n, hn⟩
  · exact ⟨D.toGeometricDecomposition incompressible geometry⟩
  · exact absurd hn (by simp [PrimeDecomposition.ofIsPrime_factors])

end DifferentialGeometry.Topology.ThreeManifold
