module

public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassGeneratorFrontier
public import DifferentialGeometry.Topology.ThreeManifold.LocalClassRealizationLocality

@[expose] public section

section LocalClassRealizationTransport

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Bundle Manifold Set
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
    [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M]

def localClassTransport (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U,
    ∃ e : M ≃ₘ⟮DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel, DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel⟯ M, e x = y ∧
      (⟨e, e.continuous⟩ : C(M, M)).Homotopic (ContinuousMap.id M) ∧
      DifferentialGeometry.RicciFlow.Surgery.Topology.relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ)
        (fun _ hp hp' => hp (e.injective hp')) (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) =
          DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o (e x)

theorem localClassRealizationLocallyConstant_of_localClassTransport
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (h : localClassTransport o) :
    localClassRealizationLocallyConstant o := by
  intro z x
  obtain ⟨U, hU, hxU, hloc⟩ := h x
  refine ⟨U, hU, hxU, ?_⟩
  intro y hy
  obtain ⟨e, hex, hhom, hcrux⟩ := hloc y hy
  subst hex
  have hmapsTo : Set.MapsTo (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ : Set M) ({e x}ᶜ : Set M) :=
    fun p hp hp' => hp (e.injective hp')
  have hmapsTo' : Set.MapsTo e.symm ({e x}ᶜ : Set M) ({x}ᶜ : Set M) :=
    fun p hp hp' => hp (by
      have h1 : e.symm p = x := hp'
      calc p = e (e.symm p) := (e.apply_symm_apply p).symm
        _ = e x := by rw [h1])
  have hinj : Function.Injective
      (DifferentialGeometry.RicciFlow.Surgery.Topology.relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ) hmapsTo).hom :=
    DifferentialGeometry.Topology.injective_integralRelativeHomologyMap_of_homeomorph 3
      e.toHomeomorph hmapsTo hmapsTo'
  have hA : (DifferentialGeometry.RicciFlow.Surgery.Topology.relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ) hmapsTo)
      (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z) = DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({e x}ᶜ) 3 z := by
    have hnat := DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_naturality 3 (⟨e, e.continuous⟩ : C(M, M))
      ({x}ᶜ) ({e x}ᶜ) hmapsTo
    have happ := congrArg
      (fun k : Topology.IntegralHomology M 3 ⟶ DifferentialGeometry.RicciFlow.Surgery.Topology.LocalIntegralHomology M (e x) 3 => k z) hnat
    simp only [ModuleCat.comp_apply] at happ
    rw [happ, integralHomologyMap_self_eq_of_homotopic_id (⟨e, e.continuous⟩ : C(M, M)) hhom z]
  have hlc : (DifferentialGeometry.RicciFlow.Surgery.Topology.relativeIntegralHomologyMap 3 (⟨e, e.continuous⟩ : C(M, M)) ({x}ᶜ) ({e x}ᶜ) hmapsTo)
      (DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o (e x) := hcrux
  constructor
  · intro hyz
    exact hinj (by rw [hA, hlc]; exact hyz)
  · intro hxz
    rw [← hA, hxz, hlc]

theorem localClassTransport_of_localOrientationPreservingSelfDiffeomorphismTransitive
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M)
    (h : localOrientationPreservingSelfDiffeomorphismTransitive o) :
    localClassTransport o := by
  intro x
  obtain ⟨U, hU, hxU, hloc⟩ := h x
  exact ⟨U, hU, hxU, fun y hy => by
    obtain ⟨e, hex, heo, hhom⟩ := hloc y hy
    exact ⟨e, hex, hhom, ThreeManifold.localOrientationClass_natural_diffeomorph o o e heo x⟩⟩

def realizationSet (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (z : Topology.IntegralHomology M 3) : Set M :=
  {x | DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x}

theorem localClassRealizationLocallyConstant_iff_forall_isClopen
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) :
    localClassRealizationLocallyConstant o ↔
      ∀ z : Topology.IntegralHomology M 3, IsClopen (realizationSet o z) := by
  classical
  constructor
  · intro h z
    have hf : IsLocallyConstant (fun x => x ∈ realizationSet o z) :=
      (IsLocallyConstant.iff_exists_open (fun x => x ∈ realizationSet o z)).2 fun x => by
        obtain ⟨U, hU, hxU, hconst⟩ := h z x
        exact ⟨U, hU, hxU, fun y hy => propext (hconst y hy)⟩
    have hset : realizationSet o z = {x | (x ∈ realizationSet o z) = True} := by
      ext x
      change x ∈ realizationSet o z ↔ (x ∈ realizationSet o z) = True
      exact ⟨fun h => eq_true_intro h, fun h => by rw [h]; exact trivial⟩
    rw [hset]
    exact hf.isClopen_fiber True
  · intro h z x
    have hf : IsLocallyConstant (fun x => x ∈ realizationSet o z) := by
      rw [IsLocallyConstant.iff_isOpen_fiber]
      intro y
      change IsOpen {x | (x ∈ realizationSet o z) = y}
      by_cases hy : y
      · have hy' : y = True := propext ⟨fun _ => trivial, fun _ => hy⟩
        have hset : {x | (x ∈ realizationSet o z) = y} = realizationSet o z := by
          ext x
          change (x ∈ realizationSet o z) = y ↔ x ∈ realizationSet o z
          rw [hy']
          exact ⟨fun h => by rw [h]; exact trivial, fun h => eq_true_intro h⟩
        rw [hset]
        exact (h z).isOpen
      · have hy' : y = False := propext ⟨fun h => absurd h hy, fun h => False.elim h⟩
        have hset : {x | (x ∈ realizationSet o z) = y} = (realizationSet o z)ᶜ := by
          ext x
          change (x ∈ realizationSet o z) = y ↔ x ∉ realizationSet o z
          rw [hy']
          exact ⟨fun h hx => by rw [h] at hx; exact hx, fun hx => eq_false_intro hx⟩
        rw [hset]
        exact (h z).isClosed.isOpen_compl
    obtain ⟨U, hU, hxU, hconst⟩ :=
      (IsLocallyConstant.iff_exists_open (fun x => x ∈ realizationSet o z)).1 hf x
    exact ⟨U, hU, hxU, fun y hy => Iff.of_eq (hconst y hy)⟩

end DifferentialGeometry.Topology.ThreeManifold

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``DifferentialGeometry.Topology.ThreeManifold.localClassRealizationLocallyConstant_of_localClassTransport,
      ``DifferentialGeometry.Topology.ThreeManifold.localClassTransport_of_localOrientationPreservingSelfDiffeomorphismTransitive,
      ``DifferentialGeometry.Topology.ThreeManifold.localClassRealizationLocallyConstant_iff_forall_isClopen] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"
end
end LocalClassRealizationTransport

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
    (Topology.absoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero x)

omit [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M] [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] in
theorem integralRelativeConnecting_eq_zero_iff_puncturedInclusion_injective (x : M) :
    integralRelativeConnecting 2 ({x}ᶜ : Set M) = 0 ↔
      Function.Injective
        (integralSingularHomologyMap 2 (singularSubspaceInclusion ({x}ᶜ : Set M))) :=
  integralRelativeConnecting_eq_zero_iff_inclusion_injective ({x}ᶜ : Set M) 2

omit [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M] [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M] in
theorem integralRelativeConnecting_eq_zero_of_subsingleton_punctured (x : M)
    (h : Subsingleton (Topology.IntegralHomology ({x}ᶜ : Set M) 2)) :
    integralRelativeConnecting 2 ({x}ᶜ : Set M) = 0 :=
  Topology.integralRelativeConnecting_eq_zero_of_subsingleton x h

theorem exists_unique_fundamentalClass_of_connecting_eq_zero_of_subsingleton_punctured
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) [ConnectedSpace M]
    (hprop : localClassRealizationLocallyConstant o) (x₀ : M)
    (hδ : integralRelativeConnecting 2 ({x₀}ᶜ : Set M) = 0)
    (h₃ : Subsingleton (Topology.IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  exists_unique_fundamentalClass_of_surjective_and_injective o hprop x₀
    ((Topology.absoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero x₀).mpr hδ)
    (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ h₃)

theorem exists_unique_fundamentalClass_of_connecting_eq_zero_of_localClassTransport
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) [ConnectedSpace M] (htransport : localClassTransport o)
    (x₀ : M)
    (hδ : integralRelativeConnecting 2 ({x₀}ᶜ : Set M) = 0)
    (h₃ : Subsingleton (Topology.IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x :=
  exists_unique_fundamentalClass_of_connecting_eq_zero_of_subsingleton_punctured o
    (localClassRealizationLocallyConstant_of_localClassTransport o htransport) x₀ hδ h₃

def ClosedThreeManifoldPuncturedVanishing
    (M : Type u) [TopologicalSpace M]
    (x : M) : Prop :=
  Subsingleton (Topology.IntegralHomology ({x}ᶜ : Set M) 2) ∧
    Subsingleton (Topology.IntegralHomology ({x}ᶜ : Set M) 3)

theorem exists_unique_fundamentalClass_of_puncturedVanishing_through_connecting
    {x : M} {o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M} [ConnectedSpace M]
    (h : ClosedThreeManifoldPuncturedVanishing M x) (htransport : localClassTransport o) :
    ∃! z : Topology.IntegralHomology M 3, ∀ y : M,
      DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o y :=
  exists_unique_fundamentalClass_of_connecting_eq_zero_of_localClassTransport o htransport x
    (Topology.integralRelativeConnecting_eq_zero_of_subsingleton x h.1) h.2

theorem bijective_zsmul_choose_of_euclideanStandardSimplexClassGenerator
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M)
    (h : ∃! z : Topology.IntegralHomology M 3, ∀ y : M,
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
    Subsingleton (Topology.IntegralHomology ({v}ᶜ : Set SphereThree) 2) :=
  Topology.subsingleton_integralSingularHomology_two_punctured_threeSphere v

theorem subsingleton_integralHomology_three_compl_singleton_sphereThree (v : SphereThree) :
    Subsingleton (Topology.IntegralHomology ({v}ᶜ : Set SphereThree) 3) :=
  Topology.subsingleton_integralSingularHomology_three_punctured_threeSphere v

theorem integralRelativeConnecting_two_compl_singleton_sphereThree_eq_zero (v : SphereThree) :
    integralRelativeConnecting 2 ({v}ᶜ : Set SphereThree) = 0 :=
  Topology.integralRelativeConnecting_eq_zero_of_subsingleton v
    (subsingleton_integralHomology_two_compl_singleton_sphereThree v)

theorem integralRelativeConnecting_two_compl_origin_threeSpace_ne_zero :
    integralRelativeConnecting 2 ({0}ᶜ : Set DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace) ≠ 0 := fun h0 =>
  Topology.not_surjective_absoluteToRelative_threeSpace_compl_origin
    ((Topology.absoluteToRelative_surjective_iff_integralRelativeConnecting_eq_zero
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
