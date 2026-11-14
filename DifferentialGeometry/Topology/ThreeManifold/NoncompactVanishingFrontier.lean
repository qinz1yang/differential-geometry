module

public import DifferentialGeometry.Topology.Homology.Punctures.FundamentalClassInputReduction
public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassNoncompactDuality
public import DifferentialGeometry.Topology.Homology.NoncompactTopHomologyVanishing

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
  [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M]

def noncompactPoincareDualityTopHomology : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace X] [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ X]
    [ConnectedSpace X] [NoncompactSpace X], noncompactPoincareDualityThreeZero X

theorem noncompactThreeManifoldTopHomologyVanishing_of_noncompactPoincareDualityTopHomology
    (h : noncompactPoincareDualityTopHomology.{u}) :
    noncompactThreeManifoldTopHomologyVanishing.{u} := by
  intro X _ _ _ _ _
  exact subsingleton_integralSingularHomology_three_of_noncompactPoincareDualityThreeZero (h X)

theorem noncompactThreeManifoldTopHomologyVanishing_of_forall_isCompact_subset
    (h : ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace X]
      [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ X] [ConnectedSpace X] [NoncompactSpace X],
      ∀ K : Set X, IsCompact K → ∃ U : Set X, K ⊆ U ∧ Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology U 3)) :
    noncompactThreeManifoldTopHomologyVanishing.{u} := by
  intro X _ _ _ _ _
  exact integralSingularHomology_succ_subsingleton_of_forall_isCompact_subset 2 (h X)

omit [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M] [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] in
theorem integralRelativeConnecting_two_eq_zero_of_noncompactPoincareDuality_punctured
    [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] (x : M)
    (h : noncompactPoincareDualityTwoOne ({x}ᶜ : Set M)) :
    integralRelativeConnecting 2 ({x}ᶜ : Set M) = 0 :=
  DifferentialGeometry.RicciFlow.Surgery.Topology.integralRelativeConnecting_eq_zero_of_subsingleton x
    (subsingleton_integralHomology_compl_singleton_two_of_noncompactPoincareDuality_of_simplyConnected
      x h)

theorem exists_unique_fundamentalClass_of_noncompactPoincareDuality_and_topHomologyVanishing
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) [ConnectedSpace M] [T2Space M] [CompactSpace M]
    (x₀ : M) (hprop : localClassRealizationLocallyConstant o) [SimplyConnectedSpace M]
    (h : noncompactPoincareDualityTwoOne ({x₀}ᶜ : Set M))
    (h₃ : Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    ∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x := by
  have hsurj : Function.Surjective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x₀}ᶜ) 3) := by
    change Function.Surjective (integralAbsoluteToRelative 3 ({x₀}ᶜ : Set M))
    exact (DifferentialGeometry.Topology.integralAbsoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero
      ({x₀}ᶜ : Set M) 2).mpr
      (integralRelativeConnecting_two_eq_zero_of_noncompactPoincareDuality_punctured x₀ h)
  exact exists_unique_fundamentalClass_of_surjective_and_injective o hprop x₀ hsurj
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ h₃)

theorem exists_unique_fundamentalClass_of_noncompactPoincareDuality_and_noncompactVanishing
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) [ConnectedSpace M] [T2Space M] [CompactSpace M]
    (x₀ : M) (hprop : localClassRealizationLocallyConstant o) [SimplyConnectedSpace M]
    (h : noncompactPoincareDualityTwoOne ({x₀}ᶜ : Set M))
    (hv : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    ∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  exists_unique_fundamentalClass_of_noncompactPoincareDuality_and_topHomologyVanishing
    o x₀ hprop h
    (subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
      hv x₀)

end DifferentialGeometry.Topology.ThreeManifold
