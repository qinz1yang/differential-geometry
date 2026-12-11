module

public import DifferentialGeometry.Topology.Homology.PuncturedVanishingHypotheses
public import DifferentialGeometry.Topology.Homology.Punctures.FundamentalClassInputReduction
public import DifferentialGeometry.Topology.Homology.Punctures.FundamentalClassRealizationCriterion
public import DifferentialGeometry.Topology.Homology.NoncompactPoincareDualityFrontier
public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassDuality
public import DifferentialGeometry.Topology.Homology.NoncompactTopHomologyVanishing

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology.Manifold.Background


universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]

def noncompactPoincareDualityTopHomology : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X]
    [ConnectedSpace X] [NoncompactSpace X], noncompactPoincareDualityThreeZero X

theorem noncompactThreeManifoldTopHomologyVanishing_of_noncompactPoincareDualityTopHomology
    (h : noncompactPoincareDualityTopHomology.{u}) :
    noncompactThreeManifoldTopHomologyVanishing.{u} := by
  intro X _ _ _ _ _
  exact subsingleton_integralSingularHomology_three_of_noncompactPoincareDualityThreeZero (h X)

theorem noncompactThreeManifoldTopHomologyVanishing_of_forall_isCompact_subset
    (h : ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
      [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ X] [ConnectedSpace X] [NoncompactSpace X],
      ∀ K : Set X, IsCompact K → ∃ U : Set X, K ⊆ U ∧ Subsingleton (Topology.IntegralHomology U 3)) :
    noncompactThreeManifoldTopHomologyVanishing.{u} := by
  intro X _ _ _ _ _
  exact integralSingularHomology_succ_subsingleton_of_forall_isCompact_subset 2 (h X)

omit [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] in
theorem integralRelativeConnecting_two_eq_zero_of_noncompactPoincareDuality_punctured
    [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] (x : M)
    (h : noncompactPoincareDualityTwoOne ({x}ᶜ : Set M)) :
    integralRelativeConnecting 2 ({x}ᶜ : Set M) = 0 :=
  Topology.integralRelativeConnecting_eq_zero_of_subsingleton x
    (subsingleton_integralHomology_compl_singleton_two_of_noncompactPoincareDuality_of_simplyConnected
      x h)

theorem exists_unique_fundamentalClass_of_noncompactPoincareDuality_and_topHomologyVanishing
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) [ConnectedSpace M] [T2Space M] [CompactSpace M]
    (x₀ : M) (hprop : localClassRealizationLocallyConstant o) [SimplyConnectedSpace M]
    (h : noncompactPoincareDualityTwoOne ({x₀}ᶜ : Set M))
    (h₃ : Subsingleton (Topology.IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x := by
  have hsurj : Function.Surjective (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x₀}ᶜ) 3) := by
    change Function.Surjective (integralAbsoluteToRelative 3 ({x₀}ᶜ : Set M))
    exact (DifferentialGeometry.Topology.integralAbsoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero
      ({x₀}ᶜ : Set M) 2).mpr
      (integralRelativeConnecting_two_eq_zero_of_noncompactPoincareDuality_punctured x₀ h)
  exact exists_unique_fundamentalClass_of_surjective_and_injective o hprop x₀ hsurj
    (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ h₃)

theorem exists_unique_fundamentalClass_of_noncompactPoincareDuality_and_noncompactVanishing
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) [ConnectedSpace M] [T2Space M] [CompactSpace M]
    (x₀ : M) (hprop : localClassRealizationLocallyConstant o) [SimplyConnectedSpace M]
    (h : noncompactPoincareDualityTwoOne ({x₀}ᶜ : Set M))
    (hv : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x :=
  exists_unique_fundamentalClass_of_noncompactPoincareDuality_and_topHomologyVanishing
    o x₀ hprop h
    (subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
      hv x₀)

theorem noncompactPoincareDualityTopHomology_iff_noncompactThreeManifoldTopHomologyVanishing :
    ThreeManifold.noncompactPoincareDualityTopHomology.{u} ↔
      ThreeManifold.noncompactThreeManifoldTopHomologyVanishing.{u} :=
  ⟨ThreeManifold.noncompactThreeManifoldTopHomologyVanishing_of_noncompactPoincareDualityTopHomology,
    fun h X _ _ _ _ _ => by
      exact @noncompactPoincareDualityThreeZero_of_subsingleton X _ (h X)
        (subsingleton_integralCompactSupportZeroCocycles X)⟩

theorem noncompactThreeManifoldTopHomologyVanishing_iff_forall_isCompact_subset :
    ThreeManifold.noncompactThreeManifoldTopHomologyVanishing.{u} ↔
      ∀ (X : Type u) [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
        [IsManifold ThreeModel ∞ X] [ConnectedSpace X] [NoncompactSpace X],
        ∀ K : Set X, IsCompact K →
          ∃ U : Set X, K ⊆ U ∧ Subsingleton (IntegralHomology U 3) :=
  ⟨fun h X _ _ _ _ _ =>
      (subsingleton_integralSingularHomology_succ_iff_forall_isCompact_subset (X := X) 2).mp
        (h X),
    ThreeManifold.noncompactThreeManifoldTopHomologyVanishing_of_forall_isCompact_subset⟩

def ClosedThreeManifoldFundamentalClassLocalDegreeInput : Prop :=
  (∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] (x₀ : M),
      integralRelativeConnecting 2 ({x₀}ᶜ : Set M) = 0) ∧
  (∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] (x₀ : M),
      Function.Injective (absoluteToRelative M ({x₀}ᶜ) 3)) ∧
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] (o : TangentOrientationSection M),
      ThreeManifold.localClassTransport o

theorem closedThreeManifoldFundamentalClassLocalDegreeInput_of_connectingInput
    (h : ClosedThreeManifoldFundamentalClassConnectingInput.{u}) :
    ClosedThreeManifoldFundamentalClassLocalDegreeInput.{u} := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro M _ _ _ _ _ _ x₀
  have h₃ :=
    ThreeManifold.subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
      h.2.1 x₀
  exact (subsingleton_integralHomology_compl_singleton_three_iff_injective_absoluteToRelative
    (M := M) x₀).mp h₃

theorem exists_unique_fundamentalClass_of_connecting_eq_zero_of_injective_absoluteToRelative
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
    (o : TangentOrientationSection M) [ConnectedSpace M]
    (hprop : ThreeManifold.localClassRealizationLocallyConstant o) (x₀ : M)
    (hδ : integralRelativeConnecting 2 ({x₀}ᶜ : Set M) = 0)
    (hinj : Function.Injective (absoluteToRelative M ({x₀}ᶜ) 3)) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  exists_unique_fundamentalClass_of_locallyConstant_and_connecting_eq_zero_and_subsingleton
    o x₀ hprop hδ
    ((subsingleton_integralHomology_compl_singleton_three_iff_injective_absoluteToRelative x₀).mpr
      hinj)

theorem exists_unique_fundamentalClass_of_localDegreeInput
    (h : ClosedThreeManifoldFundamentalClassLocalDegreeInput.{u})
    (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (o : TangentOrientationSection M) (x₀ : M) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  ThreeManifold.exists_unique_fundamentalClass_of_connecting_eq_zero_of_localClassTransport o (h.2.2 M o) x₀
    (h.1 M x₀)
    ((subsingleton_integralHomology_compl_singleton_three_iff_injective_absoluteToRelative x₀).mpr
      (h.2.1 M x₀))

theorem subsingleton_integralHomology_three_threeSpace :
    Subsingleton (IntegralHomology DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace 3) :=
  subsingleton_integralSingularHomology_three_euclideanThree

theorem injective_absoluteToRelative_compl_singleton_sphereThree
    (x : DifferentialGeometry.Topology.SphereThree) :
    Function.Injective (absoluteToRelative DifferentialGeometry.Topology.SphereThree ({x}ᶜ) 3) :=
  (absoluteToRelative_bijective_sphereThree x).1

theorem not_forall_subsingleton_integralHomology_three_of_isManifold :
    ¬ (∀ (X : Type) [TopologicalSpace X] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace X]
        [IsManifold ThreeModel ∞ X] [ConnectedSpace X], Subsingleton (IntegralHomology X 3)) :=
  fun h => not_subsingleton_integralSingularHomology_three_sphereThree
    (h DifferentialGeometry.Topology.SphereThree)

end DifferentialGeometry.Topology.ThreeManifold

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `DifferentialGeometry.Topology.ThreeManifold
  let decls : List String :=
    ["noncompactPoincareDualityTopHomology_iff_noncompactThreeManifoldTopHomologyVanishing",
      "noncompactThreeManifoldTopHomologyVanishing_iff_forall_isCompact_subset",
      "ClosedThreeManifoldFundamentalClassLocalDegreeInput",
      "closedThreeManifoldFundamentalClassLocalDegreeInput_of_connectingInput",
      "exists_unique_fundamentalClass_of_connecting_eq_zero_of_injective_absoluteToRelative",
      "exists_unique_fundamentalClass_of_localDegreeInput",
      "subsingleton_integralHomology_three_threeSpace",
      "injective_absoluteToRelative_compl_singleton_sphereThree",
      "not_forall_subsingleton_integralHomology_three_of_isManifold"]
  for s in decls do
    let n := ns.str s
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"
