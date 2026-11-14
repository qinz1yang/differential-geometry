module

public import DifferentialGeometry.Topology.ThreeManifold.LocalClassRealizationTransport

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology

universe u

def PuncturedThreeManifoldTopHomologyVanishing
    (M : Type u) [TopologicalSpace M]
    (x₀ : M) : Prop :=
  (Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({x₀}ᶜ : Set M) 2) ∧
    Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({x₀}ᶜ : Set M) 3)) ∧
    ∀ x : M, Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({x}ᶜ : Set M) 3)

theorem exists_unique_fundamentalClass_of_puncturedVanishing_of_localClassTransport
    (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
    [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] [ConnectedSpace M]
    (x₀ : M) (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    (hvan : PuncturedThreeManifoldTopHomologyVanishing M x₀)
    (htransport : localClassTransport o) :
    ∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x := by
  obtain ⟨⟨h₂, h₃⟩, htop⟩ := hvan
  exact exists_unique_fundamentalClass_of_surjective_and_injective o
    (localClassRealizationLocallyConstant_of_localClassTransport o htransport) x₀
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_surjective_of_subsingleton_punctured x₀ h₂)
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ h₃)

def ClosedThreeManifoldFundamentalClassFrontier : Prop :=
  (∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
    [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] (x₀ : M), PuncturedThreeManifoldTopHomologyVanishing M x₀) ∧
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
    [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M), localClassTransport o

end DifferentialGeometry.Topology.ThreeManifold

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``DifferentialGeometry.Topology.ThreeManifold.PuncturedThreeManifoldTopHomologyVanishing,
      ``DifferentialGeometry.Topology.ThreeManifold.exists_unique_fundamentalClass_of_puncturedVanishing_of_localClassTransport,
      ``DifferentialGeometry.Topology.ThreeManifold.ClosedThreeManifoldFundamentalClassFrontier] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"
