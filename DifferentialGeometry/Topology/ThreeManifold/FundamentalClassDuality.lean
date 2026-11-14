module

public import DifferentialGeometry.Topology.Homology.Punctures.FundamentalClassRealizationCriterion
public import DifferentialGeometry.Topology.Homology.PoincareDualityThreeFrontier

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
  [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M]

omit [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M] [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] in
theorem subsingleton_integralHomology_compl_singleton_two_of_poincareDuality
    (x : M) (h : poincareDualityTwoOne ({x}ᶜ : Set M))
    [SimplyConnectedSpace ({x}ᶜ : Set M)] :
    Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({x}ᶜ : Set M) 2) :=
  subsingleton_integralSingularHomology_two_of_poincareDualityTwoOne_of_simplyConnected h

theorem exists_unique_fundamentalClass_of_poincareDuality_punctured
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) [ConnectedSpace M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (h : poincareDualityTwoOne ({x₀}ᶜ : Set M))
    [SimplyConnectedSpace ({x₀}ᶜ : Set M)]
    (h₃ : Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    ∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  DifferentialGeometry.Topology.ThreeManifold.exists_unique_fundamentalClass_of_local_realization o
    hprop x₀
    ((DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_surjective_of_subsingleton_punctured x₀
      (subsingleton_integralHomology_compl_singleton_two_of_poincareDuality x₀ h))
      (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x₀))
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ h₃)

theorem exists_unique_fundamentalClass_of_poincareDuality_of_noncompactTopHomologyVanishing
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) [ConnectedSpace M] [T2Space M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (h : poincareDualityTwoOne ({x₀}ᶜ : Set M))
    [SimplyConnectedSpace ({x₀}ᶜ : Set M)]
    (hv : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    ∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  exists_unique_fundamentalClass_of_poincareDuality_punctured o hprop x₀ h
    (subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
      hv x₀)

end DifferentialGeometry.Topology.ThreeManifold
