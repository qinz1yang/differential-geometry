module

public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassMinimalHypotheses
public import DifferentialGeometry.Topology.Homology.Punctures.FundamentalClassRealizationCriterion
public import DifferentialGeometry.Topology.Homology.NoncompactPoincareDualityFrontier
public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassDuality
public import DifferentialGeometry.Topology.ThreeManifold.LocalClassRealizationLocality
public import DifferentialGeometry.Topology.ThreeManifold.Homology.FundamentalClassDegree
public import DifferentialGeometry.Topology.Homology.PoincareDualityThreeFrontier

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology.Manifold.Background

universe u

theorem not_puncturedThreeManifoldTopHomologyVanishing_threeSpace :
    ¬ ThreeManifold.PuncturedThreeManifoldTopHomologyVanishing DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace 0 :=
  fun h => not_subsingleton_integralSingularHomology_two_compl_origin h.1.1

theorem not_closedThreeManifoldPuncturedVanishing_threeSpace :
    ¬ ThreeManifold.ClosedThreeManifoldPuncturedVanishing DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace 0 :=
  fun h => not_subsingleton_integralSingularHomology_two_compl_origin h.1

theorem not_closedThreeManifoldFundamentalClassFrontier :
    ¬ ThreeManifold.ClosedThreeManifoldFundamentalClassFrontier.{0} :=
  fun h => not_puncturedThreeManifoldTopHomologyVanishing_threeSpace (h.1 DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace 0)

theorem not_poincareDualityTwoOne_punctured_threeSpace :
    ¬ poincareDualityTwoOne ({0}ᶜ : Set DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) :=
  not_poincareDualityTwoOne_punctured_of_finrank_eq_three DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (by simp)

theorem subsingleton_integralSingularHomology_compl_singleton_of_homeomorph_puncture
    {M : Type u} [TopologicalSpace M] (x y : M) (n : ℕ)
    (e : ({x}ᶜ : Set M) ≃ₜ ({y}ᶜ : Set M))
    (h : Subsingleton (integralSingularHomology n ({x}ᶜ : Set M))) :
    Subsingleton (integralSingularHomology n ({y}ᶜ : Set M)) :=
  @Function.Surjective.subsingleton _ _ _ h
    (integralSingularHomologyHomotopyEquiv n e.toHomotopyEquiv).surjective

theorem puncturedThreeManifoldTopHomologyVanishing_of_puncturedVanishing_of_punctureHomeomorph
    {M : Type u} [TopologicalSpace M] (x₀ : M)
    (h : ThreeManifold.ClosedThreeManifoldPuncturedVanishing M x₀)
    (htrans : ∀ x : M, Nonempty (({x₀}ᶜ : Set M) ≃ₜ ({x}ᶜ : Set M))) :
    ThreeManifold.PuncturedThreeManifoldTopHomologyVanishing M x₀ :=
  ⟨h, fun x => (htrans x).elim fun e =>
    subsingleton_integralSingularHomology_compl_singleton_of_homeomorph_puncture x₀ x 3 e h.2⟩

theorem puncturedThreeManifoldTopHomologyVanishing_of_noncompactPoincareDuality_of_noncompactVanishing
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M]
    (x₀ : M) (h : noncompactPoincareDualityTwoOne ({x₀}ᶜ : Set M))
    (hv : ThreeManifold.noncompactThreeManifoldTopHomologyVanishing.{u}) :
    ThreeManifold.PuncturedThreeManifoldTopHomologyVanishing M x₀ :=
  ⟨⟨ThreeManifold.subsingleton_integralHomology_compl_singleton_two_of_noncompactPoincareDuality_of_simplyConnected
      x₀ h,
    ThreeManifold.subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
      hv x₀⟩,
    fun x =>
      ThreeManifold.subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
        hv x⟩

theorem absoluteToRelative_bijective_of_noncompactPoincareDuality_of_noncompactVanishing
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M]
    (x₀ : M) (h : noncompactPoincareDualityTwoOne ({x₀}ᶜ : Set M))
    (hv : ThreeManifold.noncompactThreeManifoldTopHomologyVanishing.{u}) :
    Function.Bijective (ThreeManifold.absoluteToRelative M ({x₀}ᶜ) 3) :=
  ⟨ThreeManifold.absoluteToRelative_compl_singleton_injective_of_subsingleton x₀
      (ThreeManifold.subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
        hv x₀),
    ThreeManifold.absoluteToRelative_surjective_of_noncompactPoincareDuality_punctured x₀ h⟩

theorem closedThreeManifoldPuncturedVanishing_sphereThree (x : SphereThree) :
    ThreeManifold.ClosedThreeManifoldPuncturedVanishing SphereThree x :=
  ⟨ThreeManifold.subsingleton_integralHomology_two_compl_singleton_sphereThree x,
    ThreeManifold.subsingleton_integralHomology_three_compl_singleton_sphereThree x⟩

theorem puncturedThreeManifoldTopHomologyVanishing_sphereThree (x₀ : SphereThree) :
    ThreeManifold.PuncturedThreeManifoldTopHomologyVanishing SphereThree x₀ :=
  ⟨⟨ThreeManifold.subsingleton_integralHomology_two_compl_singleton_sphereThree x₀,
      ThreeManifold.subsingleton_integralHomology_three_compl_singleton_sphereThree x₀⟩,
    fun x => ThreeManifold.subsingleton_integralHomology_three_compl_singleton_sphereThree x⟩

theorem absoluteToRelative_bijective_sphereThree (x₀ : SphereThree) :
    Function.Bijective (ThreeManifold.absoluteToRelative SphereThree ({x₀}ᶜ) 3) :=
  ⟨ThreeManifold.absoluteToRelative_compl_singleton_injective_of_subsingleton x₀
      (ThreeManifold.subsingleton_integralHomology_three_compl_singleton_sphereThree x₀),
    absoluteToRelative_surjective_of_subsingleton_punctured x₀
      (ThreeManifold.subsingleton_integralHomology_two_compl_singleton_sphereThree x₀)⟩

def ClosedThreeManifoldFundamentalClassConnectingInput : Prop :=
  (∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] (x₀ : M),
      integralRelativeConnecting 2 ({x₀}ᶜ : Set M) = 0) ∧
  ThreeManifold.noncompactThreeManifoldTopHomologyVanishing.{u} ∧
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] (o : TangentOrientationSection M),
      ThreeManifold.localClassTransport o

theorem exists_unique_fundamentalClass_of_connectingInput
    (h : ClosedThreeManifoldFundamentalClassConnectingInput.{u})
    (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (x₀ : M) (o : TangentOrientationSection M) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 z = ThreeManifold.localOrientationClass o x :=
  ThreeManifold.exists_unique_fundamentalClass_of_connecting_eq_zero_of_localClassTransport o (h.2.2 M o)
    x₀ (h.1 M x₀)
    (ThreeManifold.subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
      h.2.1 x₀)

def ClosedThreeManifoldFundamentalClassStandingHypotheses : Prop :=
  (∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M] (x₀ : M),
      Function.Bijective (ThreeManifold.absoluteToRelative M ({x₀}ᶜ) 3)) ∧
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] (o : TangentOrientationSection M),
      ThreeManifold.localClassTransport o

theorem exists_unique_fundamentalClass_of_absoluteToRelative_bijective_of_localClassTransport
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [ConnectedSpace M] (o : TangentOrientationSection M) (htransport : ThreeManifold.localClassTransport o)
    (x₀ : M) (hbij : Function.Bijective (ThreeManifold.absoluteToRelative M ({x₀}ᶜ) 3)) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 z = ThreeManifold.localOrientationClass o x :=
  ThreeManifold.exists_unique_fundamentalClass_of_surjective_and_injective o
    (ThreeManifold.localClassRealizationLocallyConstant_of_localClassTransport o htransport) x₀ hbij.2 hbij.1

theorem exists_unique_fundamentalClass_of_closedThreeManifoldStandingHypotheses
    (h : ClosedThreeManifoldFundamentalClassStandingHypotheses.{u})
    (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M]
    (x₀ : M) (o : TangentOrientationSection M) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 z = ThreeManifold.localOrientationClass o x :=
  exists_unique_fundamentalClass_of_absoluteToRelative_bijective_of_localClassTransport o
    (h.2 M o) x₀ (h.1 M x₀)

theorem closedThreeManifoldFundamentalClassStandingHypotheses_of_noncompactPoincareDuality_of_noncompactVanishing
    (hpd : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
      [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [SimplyConnectedSpace M] (x₀ : M), noncompactPoincareDualityTwoOne ({x₀}ᶜ : Set M))
    (hv : ThreeManifold.noncompactThreeManifoldTopHomologyVanishing.{u})
    (htransport : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
      [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      (o : TangentOrientationSection M), ThreeManifold.localClassTransport o) :
    ClosedThreeManifoldFundamentalClassStandingHypotheses.{u} :=
  ⟨fun M _ _ _ _ _ _ _ x₀ =>
    absoluteToRelative_bijective_of_noncompactPoincareDuality_of_noncompactVanishing x₀
      (hpd M x₀) hv,
    htransport⟩

end DifferentialGeometry.Topology

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns := `DifferentialGeometry.Topology
  let names := ["not_puncturedThreeManifoldTopHomologyVanishing_threeSpace",
    "not_closedThreeManifoldPuncturedVanishing_threeSpace",
    "not_closedThreeManifoldFundamentalClassFrontier",
    "not_poincareDualityTwoOne_punctured_threeSpace",
    "subsingleton_integralSingularHomology_compl_singleton_of_homeomorph_puncture",
    "puncturedThreeManifoldTopHomologyVanishing_of_puncturedVanishing_of_punctureHomeomorph",
    "puncturedThreeManifoldTopHomologyVanishing_of_noncompactPoincareDuality_of_noncompactVanishing",
    "absoluteToRelative_bijective_of_noncompactPoincareDuality_of_noncompactVanishing",
    "closedThreeManifoldPuncturedVanishing_sphereThree",
    "puncturedThreeManifoldTopHomologyVanishing_sphereThree",
    "absoluteToRelative_bijective_sphereThree",
    "ClosedThreeManifoldFundamentalClassConnectingInput",
    "exists_unique_fundamentalClass_of_connectingInput",
    "ClosedThreeManifoldFundamentalClassStandingHypotheses",
    "exists_unique_fundamentalClass_of_absoluteToRelative_bijective_of_localClassTransport",
    "exists_unique_fundamentalClass_of_closedThreeManifoldStandingHypotheses",
    "closedThreeManifoldFundamentalClassStandingHypotheses_of_noncompactPoincareDuality_of_noncompactVanishing"]
  for s in names do
    let n := ns.str s
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"
