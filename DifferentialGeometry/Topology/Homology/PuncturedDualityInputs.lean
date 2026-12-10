module

public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassDuality
public import DifferentialGeometry.Topology.Homology.LowDegreeHurewiczNormalization

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology.Manifold.Background

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

def PuncturedDualityInputs (o : TangentOrientationSection M) (x₀ : M) : Prop :=
  ThreeManifold.localClassRealizationLocallyConstant o ∧
    poincareDualityTwoOne ({x₀}ᶜ : Set M) ∧
      Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3)

omit [T2Space M] [CompactSpace M] in
theorem existsUnique_localFundamentalClass_and_subsingleton_compl_of_puncturedDualityIns
    (o : TangentOrientationSection M) (x₀ : M)
    [SimplyConnectedSpace ↥({x₀}ᶜ : Set M)]
    (h : PuncturedDualityInputs o x₀) :
    (∃! z : IntegralHomology M 3, ∀ x : M,
        ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 z = ThreeManifold.localOrientationClass o x) ∧
      Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 2) :=
  ⟨ThreeManifold.exists_unique_fundamentalClass_of_poincareDuality_punctured o h.1 x₀ h.2.1 h.2.2,
    ThreeManifold.subsingleton_integralHomology_compl_singleton_two_of_poincareDuality x₀ h.2.1⟩

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem subsingleton_integralSingularHomology_two_iff_relative_of_puncturedDualityIns
    {o : TangentOrientationSection M} (x₀ : M) [SimplyConnectedSpace ↥({x₀}ᶜ : Set M)]
    (h : PuncturedDualityInputs o x₀)
    (h₁ : Subsingleton (integralSingularHomology 1 ({x₀}ᶜ : Set M))) :
    Subsingleton (integralSingularHomology 2 M) ↔
      Subsingleton (integralRelativeHomology 2 ({x₀}ᶜ : Set M)) :=
  subsingleton_integralSingularHomology_two_iff_subsingleton_compl_and_relative x₀ h₁
    (ThreeManifold.subsingleton_integralHomology_compl_singleton_two_of_poincareDuality x₀ h.2.1)

omit [CompactSpace M] in
theorem puncturedDualityInputs_of_noncompactThreeManifoldTopHomologyVanishing
    (o : TangentOrientationSection M) (x₀ : M)
    (hprop : ThreeManifold.localClassRealizationLocallyConstant o)
    (h : poincareDualityTwoOne ({x₀}ᶜ : Set M))
    (hv : ThreeManifold.noncompactThreeManifoldTopHomologyVanishing.{u}) :
    PuncturedDualityInputs o x₀ :=
  ⟨hprop, h,
    ThreeManifold.subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
      hv x₀⟩

end DifferentialGeometry.Topology
