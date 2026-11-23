module

public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassExistenceReduction
public import DifferentialGeometry.Topology.Manifold.SphereOrientation
public import DifferentialGeometry.Topology.Homology.FundamentalClass

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Topology.ThreeManifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]

def closedThreeManifoldTopHomologyInfiniteCyclic : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M], Nonempty (IntegralHomology M 3 ≃ₗ[ℤ] ℤ)

theorem exists_unique_fundamentalClass_of_realizationInput_of_topHomologyInfiniteCyclic
    (hgen : euclideanStandardSimplexClassGenerator.{u})
    (hE : ClosedThreeManifoldFundamentalClassRealizationInput.{u})
    (hH : closedThreeManifoldTopHomologyInfiniteCyclic.{u})
    (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] (o : TangentOrientationSection M) :
    ∃! z : IntegralHomology M 3, ∀ y : M,
      absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y :=
  DifferentialGeometry.Homology.exists_unique_fundamentalClass_of_exists_of_localOrientationClass_generator_of_nonempty_linearEquiv_int
    o (Classical.arbitrary M) (hE M o)
    (localOrientationClass_generator_of_euclideanStandardSimplexClassGenerator hgen o _)
    (hH M)

end DifferentialGeometry.Topology.ThreeManifold
