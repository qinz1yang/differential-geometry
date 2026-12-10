module

public import DifferentialGeometry.Geometry.Thurston.HyperbolicPrime
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.PrimeDecomposition.PrimeOfIrreducible

public section

set_option autoImplicit false

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

open DifferentialGeometry DifferentialGeometry.Geometry
  DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

end DifferentialGeometry.Geometry

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston

open DifferentialGeometry DifferentialGeometry.Topology

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isPrime_of_hyperbolicStructure (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .hyperbolic) :
    ThreeManifold.IsPrime P :=
  PrimeDecomposition.isPrime_of_isIrreducible P (Thurston.isIrreducible_of_hyperbolicStructure P g hg)

theorem geometricDecomposition_of_hyperbolicStructure
    (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .hyperbolic) :
    ∃ D : ThreeManifold.PrimeDecomposition P,
      ∀ i : Fin D.factors.length, Nonempty (ThreeManifold.GeometricDecomposition (D.factors.get i)) := by
  refine ⟨ThreeManifold.PrimeDecomposition.ofIsPrime P (isPrime_of_hyperbolicStructure P g hg), ?_⟩
  rintro ⟨_ | n, hn⟩
  · exact ⟨ThreeManifold.Geometrization.geometricDecomposition P g⟩
  · exact absurd hn (by simp [ThreeManifold.PrimeDecomposition.ofIsPrime_factors])

theorem geometrizes_of_hyperbolicStructure (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) P.Carrier) (hg : g.model = .hyperbolic) :
    ThreeManifold.Geometrizes P := by
  obtain ⟨D, hD⟩ := geometricDecomposition_of_hyperbolicStructure P g hg
  exact ⟨{ primeData := D, geometricFactors := fun i => Classical.choice (hD i) }⟩

theorem exists_prime_geometric_decomposition_of_hyperbolic_torusDecomposition
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (g : DifferentialGeometry.Geometry.GeometricStructure (𝓡 3) M.Carrier) (hg : g.model = .hyperbolic)
    (D : DifferentialGeometry.Topology.TorusDecomposition M)
    (incompressible : D.reconstructionAtlas.Incompressible D.reconstruction)
    (geometry : D.components.Geometry) :
    ∃ P : ThreeManifold.PrimeDecomposition M,
      ∀ i : Fin P.factors.length, Nonempty (ThreeManifold.GeometricDecomposition (P.factors.get i)) := by
  refine ⟨ThreeManifold.PrimeDecomposition.ofIsPrime M (isPrime_of_hyperbolicStructure M g hg), ?_⟩
  rintro ⟨_ | n, hn⟩
  · exact ⟨D.toGeometricDecomposition incompressible geometry⟩
  · exact absurd hn (by simp [ThreeManifold.PrimeDecomposition.ofIsPrime_factors])

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Thurston
