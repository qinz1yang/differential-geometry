module

public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassGeneratorFrontier
public import DifferentialGeometry.Topology.ThreeManifold.LocalClassRealizationTransport

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology

universe u

def euclideanStandardSimplexClassGenerator : Prop :=
  Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u})

theorem euclideanStandardSimplexClassGenerator_iff_exists_boundaryFunctional :
    euclideanStandardSimplexClassGenerator.{u} ↔
      ∃ ψ : integralSingularHomology 2
          ({(0 : liftedSphereSpace.{u} 1)}ᶜ : Set (liftedSphereSpace.{u} 1)) →ₗ[ℤ] ℤ,
        ψ DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexBoundaryClass.{u} = 1 :=
  euclideanStandardSimplexClass_generator_iff_exists_boundary_functional_eq_one

theorem euclideanStandardSimplexClassGenerator_iff_isSphereHomologyGenerator :
    euclideanStandardSimplexClassGenerator.{u} ↔
      DifferentialGeometry.Topology.IsSphereHomologyGenerator.{u} 1
        euclideanStandardSimplexBoundarySphereClass.{u} :=
  euclideanStandardSimplexClass_generator_iff_isSphereHomologyGenerator

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
    [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M]

theorem localOrientationClass_generator_of_euclideanStandardSimplexClassGenerator
    (h : euclideanStandardSimplexClassGenerator.{u}) (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M) :
    Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) :=
  DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass_generator_of_euclideanStandardSimplex o x h

theorem existsFundamentalClassAt_iff_integralRelativeConnecting_eq_zero
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M)
    (hgen : Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x)) :
    existsFundamentalClassAt o x ↔ integralRelativeConnecting 2 ({x}ᶜ : Set M) = 0 :=
  (exists_fundamentalClassAt_iff_surjective o x hgen.2).trans
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero x)

omit [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M] [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] in
theorem integralRelativeConnecting_eq_zero_iff_puncturedInclusion_injective (x : M) :
    integralRelativeConnecting 2 ({x}ᶜ : Set M) = 0 ↔
      Function.Injective
        (integralSingularHomologyMap 2 (singularSubspaceInclusion ({x}ᶜ : Set M))) :=
  integralRelativeConnecting_eq_zero_iff_inclusion_injective ({x}ᶜ : Set M) 2

omit [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M] [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] in
theorem integralRelativeConnecting_eq_zero_of_subsingleton_punctured (x : M)
    (h : Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({x}ᶜ : Set M) 2)) :
    integralRelativeConnecting 2 ({x}ᶜ : Set M) = 0 :=
  DifferentialGeometry.RicciFlow.Surgery.Topology.integralRelativeConnecting_eq_zero_of_subsingleton x h

theorem exists_unique_fundamentalClass_of_connecting_eq_zero_of_subsingleton_punctured
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) [ConnectedSpace M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (hδ : integralRelativeConnecting 2 ({x₀}ᶜ : Set M) = 0)
    (h₃ : Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    ∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  exists_unique_fundamentalClass_of_surjective_and_injective o hprop x₀
    ((DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero x₀).mpr hδ)
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ h₃)

theorem exists_unique_fundamentalClass_of_connecting_eq_zero_of_localClassTransport
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) [ConnectedSpace M] (htransport : localClassTransport o)
    (x₀ : M)
    (hδ : integralRelativeConnecting 2 ({x₀}ᶜ : Set M) = 0)
    (h₃ : Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    ∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  exists_unique_fundamentalClass_of_connecting_eq_zero_of_subsingleton_punctured o
    (localClassRealizationLocallyConstant_of_localClassTransport o htransport) x₀ hδ h₃

def ClosedThreeManifoldPuncturedVanishing
    (M : Type u) [TopologicalSpace M]
    (x : M) : Prop :=
  Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({x}ᶜ : Set M) 2) ∧
    Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({x}ᶜ : Set M) 3)

theorem exists_unique_fundamentalClass_of_puncturedVanishing_through_connecting
    {x : M} {o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M} [ConnectedSpace M]
    (h : ClosedThreeManifoldPuncturedVanishing M x) (htransport : localClassTransport o) :
    ∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ y : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o y :=
  exists_unique_fundamentalClass_of_connecting_eq_zero_of_localClassTransport o htransport x
    (DifferentialGeometry.RicciFlow.Surgery.Topology.integralRelativeConnecting_eq_zero_of_subsingleton x h.1) h.2

theorem bijective_zsmul_choose_of_euclideanStandardSimplexClassGenerator
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M)
    (h : ∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ y : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o y)
    (hgen : euclideanStandardSimplexClassGenerator.{u})
    (hinj : Function.Injective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3)) :
    Function.Bijective (fun k : ℤ => k • Classical.choose h) :=
  bijective_zsmul_choose_of_injective_absoluteToRelative o x h
    (localOrientationClass_generator_of_euclideanStandardSimplexClassGenerator hgen o x) hinj

end DifferentialGeometry.Topology.ThreeManifold

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology

theorem subsingleton_integralHomology_two_compl_singleton_sphereThree (v : SphereThree) :
    Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({v}ᶜ : Set SphereThree) 2) :=
  DifferentialGeometry.RicciFlow.Surgery.Topology.subsingleton_integralSingularHomology_two_punctured_threeSphere v

theorem subsingleton_integralHomology_three_compl_singleton_sphereThree (v : SphereThree) :
    Subsingleton (DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology ({v}ᶜ : Set SphereThree) 3) :=
  DifferentialGeometry.RicciFlow.Surgery.Topology.subsingleton_integralSingularHomology_three_punctured_threeSphere v

theorem integralRelativeConnecting_two_compl_singleton_sphereThree_eq_zero (v : SphereThree) :
    integralRelativeConnecting 2 ({v}ᶜ : Set SphereThree) = 0 :=
  DifferentialGeometry.RicciFlow.Surgery.Topology.integralRelativeConnecting_eq_zero_of_subsingleton v
    (subsingleton_integralHomology_two_compl_singleton_sphereThree v)

theorem integralRelativeConnecting_two_compl_origin_threeSpace_ne_zero :
    integralRelativeConnecting 2 ({0}ᶜ : Set DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) ≠ 0 := fun h0 =>
  DifferentialGeometry.RicciFlow.Surgery.Topology.not_surjective_absoluteToRelative_threeSpace_compl_origin
    ((DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero
      (M := DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) (0 : DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace)).mpr h0)

end DifferentialGeometry.Topology.ThreeManifold

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `DifferentialGeometry.Topology.ThreeManifold
  let decls : List Name :=
    [`euclideanStandardSimplexClassGenerator,
      `euclideanStandardSimplexClassGenerator_iff_exists_boundaryFunctional,
      `euclideanStandardSimplexClassGenerator_iff_isSphereHomologyGenerator,
      `localOrientationClass_generator_of_euclideanStandardSimplexClassGenerator,
      `existsFundamentalClassAt_iff_integralRelativeConnecting_eq_zero,
      `integralRelativeConnecting_eq_zero_iff_puncturedInclusion_injective,
      `integralRelativeConnecting_eq_zero_of_subsingleton_punctured,
      `exists_unique_fundamentalClass_of_connecting_eq_zero_of_subsingleton_punctured,
      `exists_unique_fundamentalClass_of_connecting_eq_zero_of_localClassTransport,
      `exists_unique_fundamentalClass_of_puncturedVanishing_through_connecting,
      `bijective_zsmul_choose_of_euclideanStandardSimplexClassGenerator,
      `subsingleton_integralHomology_two_compl_singleton_sphereThree,
      `subsingleton_integralHomology_three_compl_singleton_sphereThree,
      `integralRelativeConnecting_two_compl_singleton_sphereThree_eq_zero,
      `integralRelativeConnecting_two_compl_origin_threeSpace_ne_zero]
  for n in decls.map (ns.append ·) do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"
