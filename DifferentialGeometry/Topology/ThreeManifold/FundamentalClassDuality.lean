module

public import DifferentialGeometry.Topology.Homology.Punctures.FundamentalClassRealizationCriterion
public import DifferentialGeometry.Topology.Homology.PoincareDualityThreeFrontier
public import DifferentialGeometry.Topology.Homology.NoncompactPoincareDualityFrontier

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
    Subsingleton (Topology.IntegralHomology ({x}ᶜ : Set M) 2) :=
  subsingleton_integralSingularHomology_two_of_poincareDualityTwoOne_of_simplyConnected h

theorem exists_unique_fundamentalClass_of_poincareDuality_punctured
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) [ConnectedSpace M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (h : poincareDualityTwoOne ({x₀}ᶜ : Set M))
    [SimplyConnectedSpace ({x₀}ᶜ : Set M)]
    (h₃ : Subsingleton (Topology.IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  DifferentialGeometry.Topology.ThreeManifold.exists_unique_fundamentalClass_of_local_realization o
    hprop x₀
    ((DifferentialGeometry.Topology.absoluteToRelative_surjective_of_subsingleton_punctured x₀
      (subsingleton_integralHomology_compl_singleton_two_of_poincareDuality x₀ h))
      (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x₀))
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ h₃)

theorem exists_unique_fundamentalClass_of_poincareDuality_of_noncompactTopHomologyVanishing
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) [ConnectedSpace M] [T2Space M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (h : poincareDualityTwoOne ({x₀}ᶜ : Set M))
    [SimplyConnectedSpace ({x₀}ᶜ : Set M)]
    (hv : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  exists_unique_fundamentalClass_of_poincareDuality_punctured o hprop x₀ h
    (subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
      hv x₀)

end DifferentialGeometry.Topology.ThreeManifold

section FundamentalClassNoncompactDuality

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
  [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M]

omit [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M] [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] in
theorem subsingleton_integralHomology_compl_singleton_two_of_noncompactPoincareDuality
    [T2Space M] [CompactSpace M] (x : M)
    (h : noncompactPoincareDualityTwoOne ({x}ᶜ : Set M))
    (h₁ : Subsingleton (integralSingularCohomology 1 M)) :
    Subsingleton (Topology.IntegralHomology ({x}ᶜ : Set M) 2) :=
  @subsingleton_integralSingularHomology_two_compl_singleton_of_noncompactPoincareDuality
    M _ _ _ x h h₁

omit [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M] [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] in
theorem subsingleton_integralHomology_compl_singleton_two_of_noncompactPoincareDuality_of_simplyConnected
    [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] (x : M)
    (h : noncompactPoincareDualityTwoOne ({x}ᶜ : Set M)) :
    Subsingleton (Topology.IntegralHomology ({x}ᶜ : Set M) 2) :=
  subsingleton_integralHomology_compl_singleton_two_of_noncompactPoincareDuality x h
    (integralSingularCohomology_one_subsingleton (X := M))

omit [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M] [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] in
theorem absoluteToRelative_surjective_of_noncompactPoincareDuality_punctured
    [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] (x : M)
    (h : noncompactPoincareDualityTwoOne ({x}ᶜ : Set M)) :
    Function.Surjective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3) :=
  Topology.absoluteToRelative_surjective_of_subsingleton_punctured x
    (subsingleton_integralHomology_compl_singleton_two_of_noncompactPoincareDuality_of_simplyConnected
      x h)

theorem exists_unique_fundamentalClass_of_noncompactPoincareDuality_punctured
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) [ConnectedSpace M] [T2Space M] [CompactSpace M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M) [SimplyConnectedSpace M]
    (h : noncompactPoincareDualityTwoOne ({x₀}ᶜ : Set M))
    (h₃ : Subsingleton (Topology.IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  DifferentialGeometry.Topology.ThreeManifold.exists_unique_fundamentalClass_of_local_realization o
    hprop x₀
    ((DifferentialGeometry.Topology.absoluteToRelative_surjective_of_subsingleton_punctured x₀
      (subsingleton_integralHomology_compl_singleton_two_of_noncompactPoincareDuality_of_simplyConnected x₀ h))
      (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x₀))
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ h₃)

theorem exists_unique_fundamentalClass_of_noncompactPoincareDuality_of_noncompactTopHomologyVanishing
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) [ConnectedSpace M] [T2Space M] [CompactSpace M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M) [SimplyConnectedSpace M]
    (h : noncompactPoincareDualityTwoOne ({x₀}ᶜ : Set M))
    (hv : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  DifferentialGeometry.Topology.ThreeManifold.exists_unique_fundamentalClass_of_local_realization o
    hprop x₀
    ((DifferentialGeometry.Topology.absoluteToRelative_surjective_of_subsingleton_punctured x₀
      (subsingleton_integralHomology_compl_singleton_two_of_noncompactPoincareDuality_of_simplyConnected x₀ h))
      (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x₀))
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton x₀
      (subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing hv x₀))

end DifferentialGeometry.Topology.ThreeManifold

end

end FundamentalClassNoncompactDuality
