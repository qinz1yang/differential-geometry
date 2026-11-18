module

public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassExistenceReduction
public import DifferentialGeometry.Topology.Manifold.SphereOrientation
public import DifferentialGeometry.Topology.Homology.FundamentalClass

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Module Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.ThreeManifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
    [IsManifold ThreeModel ∞ M]

def ClosedThreeManifoldTopHomologyInfiniteCyclic : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M], Nonempty (IntegralHomology M 3 ≃ₗ[ℤ] ℤ)

theorem exists_unique_fundamentalClass_of_realizationInput_of_topHomologyInfiniteCyclic
    (hgen : ThreeManifold.euclideanStandardSimplexClassGenerator.{u})
    (hE : ClosedThreeManifoldFundamentalClassRealizationInput.{u})
    (hH : ClosedThreeManifoldTopHomologyInfiniteCyclic.{u})
    (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] (o : TangentOrientationSection M) :
    ∃! z : IntegralHomology M 3, ∀ y : M,
      absoluteToRelative M ({y}ᶜ) 3 z = localOrientationClass o y :=
  DifferentialGeometry.Homology.exists_unique_fundamentalClass_of_exists_of_localOrientationClass_generator_of_nonempty_linearEquiv_int
    o (Classical.arbitrary M) (hE M o)
    (ThreeManifold.localOrientationClass_generator_of_euclideanStandardSimplexClassGenerator hgen o _)
    (hH M)

theorem nonempty_tangentOrientationSection_sphereThree :
    Nonempty (TangentOrientationSection SphereThree) :=
  ⟨TangentOrientationSection.ofManifoldOrientation (sphereOrientation 3 (by decide))⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
