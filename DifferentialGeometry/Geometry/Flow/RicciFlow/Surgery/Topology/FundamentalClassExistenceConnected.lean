module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassDisconnectedObstruction
public import DifferentialGeometry.Topology.Homology.Punctures.FundamentalClassInputReduction
public import DifferentialGeometry.Topology.Homology.PuncturedVanishingHypotheses
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ThreeManifoldHomologyFrontier
public import DifferentialGeometry.Topology.Homology.ComplementHomeomorphHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology

universe u

def ClosedConnectedFundamentalClassLocalizationBijective : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] (x₀ : M),
    Function.Bijective (absoluteToRelative M ({x₀}ᶜ) 3)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]

omit [IsManifold ThreeModel ∞ M] in
theorem localizationBijective_iff_surjective_and_subsingleton_punctured (x : M) :
    Function.Bijective (absoluteToRelative M ({x}ᶜ) 3) ↔
      Function.Surjective (absoluteToRelative M ({x}ᶜ) 3) ∧
        Subsingleton (IntegralHomology ({x}ᶜ : Set M) 3) :=
  ⟨fun h => ⟨h.2,
      (subsingleton_integralHomology_compl_singleton_three_iff_injective_absoluteToRelative
        x).mpr h.1⟩,
    fun h => ⟨
      (subsingleton_integralHomology_compl_singleton_three_iff_injective_absoluteToRelative
        x).mp h.2, h.1⟩⟩

theorem closedConnectedFundamentalClassLocalizationBijective_of_surjective_of_noncompactVanishing
    (hsurj : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] (x₀ : M),
      Function.Surjective (absoluteToRelative M ({x₀}ᶜ) 3))
    (hv : ThreeManifold.noncompactThreeManifoldTopHomologyVanishing.{u}) :
    ClosedConnectedFundamentalClassLocalizationBijective.{u} :=
  fun M _ _ _ _ _ _ x₀ => by
    have hsub :=
      ThreeManifold.subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
        hv x₀
    exact ⟨absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ hsub, hsurj M x₀⟩

theorem closedConnectedFundamentalClassLocalizationBijective_of_connectingInput
    (h : ClosedThreeManifoldFundamentalClassConnectingInput.{u}) :
    ClosedConnectedFundamentalClassLocalizationBijective.{u} :=
  closedConnectedFundamentalClassLocalizationBijective_of_surjective_of_noncompactVanishing
    (fun M _ _ _ _ _ _ x₀ =>
      (absoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero x₀).mpr
        (h.1 M x₀))
    h.2.1

theorem exists_unique_fundamentalClass_of_localizationBijective
    (h : ClosedConnectedFundamentalClassLocalizationBijective.{u})
    (o : TangentOrientationSection M) [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hprop : ThreeManifold.localClassRealizationLocallyConstant o) (x₀ : M) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x := by
  have hb := h M x₀
  exact ThreeManifold.exists_unique_fundamentalClass_of_local_realization o hprop x₀
    ⟨(hb.2 (localOrientationClass o x₀)).choose,
      (hb.2 (localOrientationClass o x₀)).choose_spec⟩ hb.1

theorem exists_unique_fundamentalClass_of_localizationBijective_of_localClassTransport
    (h : ClosedConnectedFundamentalClassLocalizationBijective.{u})
    (o : TangentOrientationSection M) [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (htransport : ThreeManifold.localClassTransport o) (x₀ : M) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  exists_unique_fundamentalClass_of_localizationBijective h o
    (ThreeManifold.localClassRealizationLocallyConstant_of_localClassTransport o htransport) x₀

theorem realizationInput_connected_of_localizationBijective
    (h : ClosedConnectedFundamentalClassLocalizationBijective.{u})
    (o : TangentOrientationSection M) [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hprop : ThreeManifold.localClassRealizationLocallyConstant o) (x₀ : M) :
    ∃ z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  (exists_unique_fundamentalClass_of_localizationBijective h o hprop x₀).exists

theorem localizationInjective_connected_of_localizationBijective
    (h : ClosedConnectedFundamentalClassLocalizationBijective.{u})
    [T2Space M] [CompactSpace M] [ConnectedSpace M] (x₀ : M) :
    Function.Injective (fun w : IntegralHomology M 3 =>
      fun x : M => absoluteToRelative M ({x}ᶜ) 3 w) :=
  fun w w' hww =>
    injective_localization_of_exists_injective_at ⟨x₀, (h M x₀).1⟩ w w'
      fun x => congrFun hww x

private theorem not_subsingleton_integralSingularHomology_three_compl_singleton_sum_inr
    (x : SphereThree) :
    ¬ Subsingleton
      (integralSingularHomology 3 ({Sum.inr x}ᶜ : Set (SphereThree ⊕ SphereThree))) := by
  have hY : ¬ Subsingleton (integralSingularHomology 3 SphereThree) := by
    intro hsub
    obtain ⟨z, hz⟩ := ThreeManifold.exists_ne_zero_integralSingularHomology_three_sphereThree
    exact hz (hsub.allEq z 0)
  have hleft : ¬ Subsingleton
      (integralSingularHomology 3 ({Sum.inl x}ᶜ : Set (SphereThree ⊕ SphereThree))) :=
    not_subsingleton_homology_compl_singleton_sum 3 x hY
  intro hright
  have himage : (Homeomorph.sumComm SphereThree SphereThree) ''
      ({Sum.inl x} : Set (SphereThree ⊕ SphereThree)) = {Sum.inr x} := by
    simp [Homeomorph.coe_sumComm]
  exact hleft ((subsingleton_integralComplementHomology_iff 3
    (Homeomorph.sumComm SphereThree SphereThree) ({Sum.inl x})).mpr
      (by rwa [himage]))

theorem not_subsingleton_integralHomology_three_compl_singleton_sum_inr
    (x : SphereThree) :
    ¬ Subsingleton
      (IntegralHomology ({Sum.inr x}ᶜ : Set (SphereThree ⊕ SphereThree)) 3) :=
  not_subsingleton_integralSingularHomology_three_compl_singleton_sum_inr x

theorem not_injective_absoluteToRelative_compl_singleton_sum_inl (x : SphereThree) :
    ¬ Function.Injective
      (absoluteToRelative (SphereThree ⊕ SphereThree) ({Sum.inl x}ᶜ) 3) :=
  fun hinj =>
    ThreeManifold.not_subsingleton_integralHomology_three_compl_singleton_disjointUnion x
      ((subsingleton_integralHomology_compl_singleton_three_iff_injective_absoluteToRelative
        (M := SphereThree ⊕ SphereThree) (Sum.inl x)).mpr hinj)

theorem not_injective_absoluteToRelative_compl_singleton_sum_inr (x : SphereThree) :
    ¬ Function.Injective
      (absoluteToRelative (SphereThree ⊕ SphereThree) ({Sum.inr x}ᶜ) 3) :=
  fun hinj =>
    not_subsingleton_integralHomology_three_compl_singleton_sum_inr x
      ((subsingleton_integralHomology_compl_singleton_three_iff_injective_absoluteToRelative
        (M := SphereThree ⊕ SphereThree) (Sum.inr x)).mpr hinj)

theorem not_exists_injective_absoluteToRelative_compl_singleton_sum_sphereThree :
    ¬ ∃ x : SphereThree ⊕ SphereThree,
      Function.Injective (absoluteToRelative (SphereThree ⊕ SphereThree) ({x}ᶜ) 3) := by
  rintro ⟨x, hx⟩
  rcases x with a | b
  · exact not_injective_absoluteToRelative_compl_singleton_sum_inl a hx
  · exact not_injective_absoluteToRelative_compl_singleton_sum_inr b hx

theorem not_forall_injective_absoluteToRelative_compl_singleton_of_compactSpace :
    ¬ (∀ (M : Type) [TopologicalSpace M] [ChartedSpace ThreeSpace M]
      [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M] (x₀ : M),
      Function.Injective (absoluteToRelative M ({x₀}ᶜ) 3)) :=
  fun h => not_injective_absoluteToRelative_compl_singleton_sum_inl sphereThreeNorth
    (h (SphereThree ⊕ SphereThree) (Sum.inl sphereThreeNorth))

end DifferentialGeometry.RicciFlow.Surgery.Topology

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `DifferentialGeometry.RicciFlow.Surgery.Topology
  let decls : List String :=
    ["ClosedConnectedFundamentalClassLocalizationBijective",
      "localizationBijective_iff_surjective_and_subsingleton_punctured",
      "closedConnectedFundamentalClassLocalizationBijective_of_surjective_of_noncompactVanishing",
      "closedConnectedFundamentalClassLocalizationBijective_of_connectingInput",
      "exists_unique_fundamentalClass_of_localizationBijective",
      "exists_unique_fundamentalClass_of_localizationBijective_of_localClassTransport",
      "realizationInput_connected_of_localizationBijective",
      "localizationInjective_connected_of_localizationBijective",
      "not_subsingleton_integralHomology_three_compl_singleton_sum_inr",
      "not_injective_absoluteToRelative_compl_singleton_sum_inl",
      "not_injective_absoluteToRelative_compl_singleton_sum_inr",
      "not_exists_injective_absoluteToRelative_compl_singleton_sum_sphereThree",
      "not_forall_injective_absoluteToRelative_compl_singleton_of_compactSpace"]
  for s in decls do
    let n := ns.str s
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"
