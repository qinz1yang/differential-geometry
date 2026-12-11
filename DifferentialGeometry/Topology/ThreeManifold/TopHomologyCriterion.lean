module

public import DifferentialGeometry.Topology.Homology.EuclideanLocalTop
public import DifferentialGeometry.Topology.Homology.LocalHomologyGeneratorCriterion
public import DifferentialGeometry.Topology.Homology.ManifoldLocalization
public import DifferentialGeometry.Topology.ThreeManifold.LocalOrientation
public import DifferentialGeometry.Topology.ThreeManifold.NoncompactVanishingNucleus

@[expose] public section

section

noncomputable section
open Set Module
open scoped Manifold ContDiff Topology
universe u
namespace DifferentialGeometry.Topology.ThreeManifold

theorem absoluteToRelative_family_injective
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [T2Space M] [CompactSpace M] :
    Function.Injective (fun a : Topology.IntegralHomology M 3 =>
      fun x : M => DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 a) := by
  let uliftChart := (Homeomorph.ulift (X := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)).symm.toOpenPartialHomeomorph
  let : ChartedSpace (ULift.{u} DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) M :=
    { atlas := (fun e : OpenPartialHomeomorph M DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace => e.trans uliftChart) ''
        atlas DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M
      chartAt := fun x => (chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace x).trans uliftChart
      mem_chart_source := fun x => by
        rw [OpenPartialHomeomorph.trans_source]
        exact ⟨mem_chart_source DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace x, trivial⟩
      chart_mem_atlas := fun x => ⟨chartAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace x, chart_mem_atlas DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace x, rfl⟩ }
  exact DifferentialGeometry.Topology.integralAbsoluteToRelative_family_injective
    (E := ULift.{u} DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 3 (by
      rw [(ULift.moduleEquiv (R := ℝ) (M := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)).finrank_eq]
      simp)

end DifferentialGeometry.Topology.ThreeManifold

end

end

section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

open DifferentialGeometry.Topology

def EuclideanStandardSimplexDegreeOne : Prop :=
  ∃ φ : integralLocalHomology 3 (0 : liftedSphereSpace.{u} 1) →ₗ[ℤ] ℤ,
    φ DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexClass.{u} = 1

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]

theorem localOrientationClass_generator_of_degreeOne
    (h : EuclideanStandardSimplexDegreeOne.{u}) (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) :
    Function.Bijective (fun z : ℤ => z • DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x) := by
  obtain ⟨φ, hφ⟩ := h
  exact DifferentialGeometry.Topology.ThreeManifold.localOrientationClass_generator_of_euclideanStandardSimplex o x
    (Topology.euclideanStandardSimplexClass_generator_of_functional_eq_one φ hφ)

theorem localOrientationClass_generator_iff_simplexLocalClass
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M) (S : DifferentialGeometry.Topology.ThreeManifold.OrientedChartSimplex o x) :
    Function.Bijective (fun z : ℤ => z • DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x) ↔
      Function.Bijective (fun z : ℤ => z • S.localClass) := by
  rw [DifferentialGeometry.Topology.ThreeManifold.localOrientationClass_spec o x S]

theorem euclideanStandardSimplexClass_generator_iff_degreeOne :
    Function.Bijective (fun z : ℤ => z • DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexClass.{u}) ↔
      EuclideanStandardSimplexDegreeOne.{u} := by
  let e := integralEuclideanLocalTopEquiv (liftedSphereSpace.{u} 1) 1
    (liftedSphereSpace_finrank 1) 0
  constructor
  · intro h
    have hu : IsUnit (e DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexClass.{u}) :=
      (Topology.euclideanStandardSimplexClass_generator_iff_isUnit_of_linearEquiv e).mp h
    obtain ⟨φ, -, hφ⟩ := (DifferentialGeometry.Topology.ThreeManifold.isUnit_apply_iff_exists_surjective_functional e _).mp hu
    exact ⟨φ, hφ⟩
  · intro h
    obtain ⟨φ, hφ⟩ := h
    exact Topology.euclideanStandardSimplexClass_generator_of_functional_eq_one φ hφ

theorem exists_generator_with_functional_eq_one :
    ∃ c : integralLocalHomology 3 (0 : liftedSphereSpace.{u} 1),
      (∃ φ : integralLocalHomology 3 (0 : liftedSphereSpace.{u} 1) →ₗ[ℤ] ℤ, φ c = 1) ∧
        Function.Bijective (fun z : ℤ => z • c) := by
  let E := liftedSphereSpace.{u} 1
  let hd : Module.finrank ℝ E = 1 + 2 := liftedSphereSpace_finrank 1
  refine ⟨integralEuclideanLocalTopGenerator E 1 hd 0,
    ⟨(integralEuclideanLocalTopEquiv E 1 hd 0).toLinearMap,
      integralEuclideanLocalTopGenerator_coordinate E 1 hd 0⟩,
    integralEuclideanLocalTopGenerator_zsmul_bijective E 1 hd 0⟩

theorem exists_ne_zero_not_generator :
    ∃ c : integralLocalHomology 3 (0 : liftedSphereSpace.{u} 1), c ≠ 0 ∧
      (∃ φ : integralLocalHomology 3 (0 : liftedSphereSpace.{u} 1) →ₗ[ℤ] ℤ, φ c ≠ 0) ∧
        ¬ Function.Bijective (fun z : ℤ => z • c) := by
  let E := liftedSphereSpace.{u} 1
  let hd : Module.finrank ℝ E = 1 + 2 := liftedSphereSpace_finrank 1
  let g := integralEuclideanLocalTopGenerator E 1 hd 0
  have hg : Function.Bijective (fun z : ℤ => z • g) :=
    integralEuclideanLocalTopGenerator_zsmul_bijective E 1 hd 0
  refine ⟨(2 : ℤ) • g, ?_, ?_, ?_⟩
  · intro hzero
    exact two_ne_zero (hg.1 (hzero.trans (zero_smul ℤ g).symm))
  · let ψ : ℤ →+ integralLocalHomology 3 (0 : liftedSphereSpace.{u} 1) :=
      { toFun := fun z => z • g
        map_zero' := zero_zsmul g
        map_add' := fun a b => add_zsmul g a b }
    have hψ : Function.Bijective ψ := hg
    let L : ℤ ≃ₗ[ℤ] integralLocalHomology 3 (0 : liftedSphereSpace.{u} 1) :=
      (AddEquiv.ofBijective ψ hψ).toIntLinearEquiv
    have hL : L 1 = g := by
      change (AddEquiv.ofBijective ψ hψ) 1 = g
      rw [AddEquiv.ofBijective_apply]
      exact one_zsmul g
    have hL2 : L 2 = (2 : ℤ) • g := by
      have h := map_zsmul L (2 : ℤ) (1 : ℤ)
      simpa only [smul_eq_mul, mul_one, hL] using h
    have h2 : L.symm ((2 : ℤ) • g) = 2 := by
      rw [← hL2, LinearEquiv.symm_apply_apply]
    exact ⟨L.symm.toLinearMap, fun hzero => two_ne_zero (h2.symm.trans hzero)⟩
  · intro hbij
    obtain ⟨k, hk⟩ := hbij.2 g
    have hk1 : k • ((2 : ℤ) • g) = g := hk
    have h1 : (k * 2) • g = (1 : ℤ) • g := by rw [← smul_smul, hk1, one_smul]
    have hk' : k * 2 = 1 := hg.1 h1
    omega
end DifferentialGeometry.Topology.ThreeManifold

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``DifferentialGeometry.Topology.ThreeManifold.EuclideanStandardSimplexDegreeOne,
      ``DifferentialGeometry.Topology.ThreeManifold.localOrientationClass_generator_of_degreeOne,
      ``DifferentialGeometry.Topology.ThreeManifold.localOrientationClass_generator_iff_simplexLocalClass,
      ``DifferentialGeometry.Topology.ThreeManifold.euclideanStandardSimplexClass_generator_iff_degreeOne,
      ``DifferentialGeometry.Topology.ThreeManifold.exists_generator_with_functional_eq_one,
      ``DifferentialGeometry.Topology.ThreeManifold.exists_ne_zero_not_generator] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"

end

end

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

open DifferentialGeometry.Topology.Manifold.Background

open DifferentialGeometry.Topology

universe u

def HasTopHomologyDegreeFunctional (M : Type u) [TopologicalSpace M] : Prop :=
  ∃ φ : IntegralHomology M 3 →ₗ[ℤ] ℤ, Function.Surjective φ

namespace HasTopHomologyDegreeFunctional

variable {M : Type u} [TopologicalSpace M]

theorem of_linearEquiv (e : IntegralHomology M 3 ≃ₗ[ℤ] ℤ) :
    HasTopHomologyDegreeFunctional M :=
  ⟨e.toLinearMap, e.surjective⟩

theorem of_apply_eq_one {φ : IntegralHomology M 3 →ₗ[ℤ] ℤ} {a : IntegralHomology M 3}
    (h : φ a = 1) : HasTopHomologyDegreeFunctional M :=
  ⟨φ, fun y => ⟨y • a, by rw [map_zsmul, h, smul_eq_mul, mul_one]⟩⟩

end HasTopHomologyDegreeFunctional

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold ThreeModel ∞ M]

omit [IsManifold ThreeModel ∞ M] in
theorem hasTopHomologyDegreeFunctional_of_punctured_subsingleton_two (x₀ : M)
    (h₂ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 2)) :
    HasTopHomologyDegreeFunctional M :=
  ⟨(localIntegralHomologyEquivInt (M := M) x₀).toLinearMap.comp
      (absoluteToRelative M ({x₀}ᶜ) 3).hom,
    (localIntegralHomologyEquivInt (M := M) x₀).surjective.comp
      (absoluteToRelative_surjective_of_subsingleton_punctured x₀ h₂)⟩

private theorem exists_surjective_intLinearMap_iff_nontrivial_of_injective
    {A : Type u} [AddCommGroup A] [Module ℤ A]
    (f : A →ₗ[ℤ] ℤ) (hf : Function.Injective f) :
    (∃ φ : A →ₗ[ℤ] ℤ, Function.Surjective φ) ↔ Nontrivial A := by
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨a, ha⟩ := hφ 1
    refine ⟨0, a, fun h0 => ?_⟩
    have hzero : φ a = 0 := by rw [← h0, map_zero]
    rw [hzero] at ha
    exact one_ne_zero ha.symm
  · intro h
    obtain ⟨a, b, hab⟩ := h
    obtain ⟨e⟩ :=
      DifferentialGeometry.Algebra.Module.nonempty_linearEquiv_int_of_injective_of_exists_ne_zero
        f hf ⟨a - b, fun h0 => hab (sub_eq_zero.mp h0)⟩
    exact ⟨e.toLinearMap, e.surjective⟩

private theorem nonempty_intLinearEquiv_iff_exists_ne_zero_generator_of_injective
    {A : Type u} [AddCommGroup A] [Module ℤ A]
    (f : A →ₗ[ℤ] ℤ) (hf : Function.Injective f) :
    Nonempty (A ≃ₗ[ℤ] ℤ) ↔
      ∃ z : A, z ≠ 0 ∧ Function.Bijective (fun k : ℤ => k • z) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm 1, fun h0 => ?_, ?_⟩
    · have hone : (1 : ℤ) = 0 := by rw [← e.apply_symm_apply 1, h0, map_zero]
      exact one_ne_zero hone
    · have hmap : ∀ k : ℤ, e (k • e.symm 1) = k := by
        intro k
        rw [map_zsmul, e.apply_symm_apply 1, smul_eq_mul, mul_one]
      constructor
      · intro a b hab
        exact (hmap a).symm.trans ((congrArg e hab).trans (hmap b))
      · intro a
        exact ⟨e a, e.injective (hmap (e a))⟩
  · rintro ⟨z, hz, -⟩
    exact DifferentialGeometry.Algebra.Module.nonempty_linearEquiv_int_of_injective_of_exists_ne_zero
      f hf ⟨z, hz⟩

omit [IsManifold ThreeModel ∞ M] in
theorem hasTopHomologyDegreeFunctional_iff_nontrivial_of_punctured_subsingleton_three
    (x₀ : M) (h₃ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    HasTopHomologyDegreeFunctional M ↔ Nontrivial (IntegralHomology M 3) := by
  exact exists_surjective_intLinearMap_iff_nontrivial_of_injective
    ((localIntegralHomologyEquivInt (M := M) x₀).toLinearMap.comp
      (absoluteToRelative M ({x₀}ᶜ) 3).hom)
    ((localIntegralHomologyEquivInt (M := M) x₀).injective.comp
      ((subsingleton_integralHomology_compl_singleton_three_iff_injective_absoluteToRelative
        x₀).mp h₃))

omit [IsManifold ThreeModel ∞ M] in
theorem nonempty_linearEquiv_int_iff_hasTopHomologyDegreeFunctional
    (x₀ : M) (h₃ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    Nonempty (IntegralHomology M 3 ≃ₗ[ℤ] ℤ) ↔ HasTopHomologyDegreeFunctional M := by
  obtain ⟨f₀, hf₀⟩ : ∃ f : IntegralHomology M 3 →ₗ[ℤ] ℤ, Function.Injective f :=
    ⟨(localIntegralHomologyEquivInt (M := M) x₀).toLinearMap.comp
        (absoluteToRelative M ({x₀}ᶜ) 3).hom,
      (localIntegralHomologyEquivInt (M := M) x₀).injective.comp
        ((subsingleton_integralHomology_compl_singleton_three_iff_injective_absoluteToRelative
          x₀).mp h₃)⟩
  exact ⟨fun ⟨e⟩ => HasTopHomologyDegreeFunctional.of_linearEquiv e,
    fun h => DifferentialGeometry.Algebra.Module.nonempty_linearEquiv_int_of_injective_of_surjective
      f₀ (Classical.choose h) hf₀ (Classical.choose_spec h)⟩

omit [IsManifold ThreeModel ∞ M] in
theorem nonempty_linearEquiv_int_iff_nontrivial_of_punctured_subsingleton_three
    (x₀ : M) (h₃ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    Nonempty (IntegralHomology M 3 ≃ₗ[ℤ] ℤ) ↔ Nontrivial (IntegralHomology M 3) :=
  DifferentialGeometry.Algebra.Module.nonempty_linearEquiv_int_iff_nontrivial_of_injective
    ((localIntegralHomologyEquivInt (M := M) x₀).toLinearMap.comp
      (absoluteToRelative M ({x₀}ᶜ) 3).hom)
    ((localIntegralHomologyEquivInt (M := M) x₀).injective.comp
      ((subsingleton_integralHomology_compl_singleton_three_iff_injective_absoluteToRelative
        x₀).mp h₃))

omit [IsManifold ThreeModel ∞ M] in
theorem nonempty_linearEquiv_int_of_punctured_subsingleton (x₀ : M)
    (h₂ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 2))
    (h₃ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    Nonempty (IntegralHomology M 3 ≃ₗ[ℤ] ℤ) :=
  (nonempty_linearEquiv_int_iff_hasTopHomologyDegreeFunctional x₀ h₃).mpr
    (hasTopHomologyDegreeFunctional_of_punctured_subsingleton_two x₀ h₂)

omit [IsManifold ThreeModel ∞ M] in
theorem hasTopHomologyDegreeFunctional_of_noncompactPoincareDuality_of_simplyConnected
    [T2Space M] [CompactSpace M] [SimplyConnectedSpace M] (x₀ : M)
    (h : noncompactPoincareDualityTwoOne ({x₀}ᶜ : Set M)) :
    HasTopHomologyDegreeFunctional M :=
  hasTopHomologyDegreeFunctional_of_punctured_subsingleton_two x₀
    (ThreeManifold.subsingleton_integralHomology_compl_singleton_two_of_noncompactPoincareDuality_of_simplyConnected
      x₀ h)

theorem nonempty_linearEquiv_int_of_noncompactPoincareDuality_of_noncompactVanishing
    [ConnectedSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
    (x₀ : M) (h : noncompactPoincareDualityTwoOne ({x₀}ᶜ : Set M))
    (hv : ThreeManifold.noncompactThreeManifoldTopHomologyVanishing.{u}) :
    Nonempty (IntegralHomology M 3 ≃ₗ[ℤ] ℤ) :=
  nonempty_linearEquiv_int_of_punctured_subsingleton x₀
    (ThreeManifold.subsingleton_integralHomology_compl_singleton_two_of_noncompactPoincareDuality_of_simplyConnected
      x₀ h)
    (ThreeManifold.subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
      hv x₀)

omit [IsManifold ThreeModel ∞ M] in
theorem hasTopHomologyDegreeFunctional_of_surjective_absoluteToRelative
    (x₀ : M) (h₃ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3))
    (hsurj : Function.Surjective (absoluteToRelative M ({x₀}ᶜ) 3)) :
    HasTopHomologyDegreeFunctional M :=
  HasTopHomologyDegreeFunctional.of_linearEquiv
    ((LinearEquiv.ofBijective ((absoluteToRelative M ({x₀}ᶜ) 3).hom)
        ⟨absoluteToRelative_compl_singleton_injective_of_subsingleton x₀ h₃, hsurj⟩).trans
      (localIntegralHomologyEquivInt (M := M) x₀))

omit [IsManifold ThreeModel ∞ M] in
theorem nonempty_linearEquiv_int_iff_exists_ne_zero_generator (x₀ : M)
    (h₃ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3)) :
    Nonempty (IntegralHomology M 3 ≃ₗ[ℤ] ℤ) ↔
      ∃ z : IntegralHomology M 3, z ≠ 0 ∧ Function.Bijective (fun k : ℤ => k • z) := by
  exact nonempty_intLinearEquiv_iff_exists_ne_zero_generator_of_injective
    ((localIntegralHomologyEquivInt (M := M) x₀).toLinearMap.comp
      (absoluteToRelative M ({x₀}ᶜ) 3).hom)
    ((localIntegralHomologyEquivInt (M := M) x₀).injective.comp
      ((subsingleton_integralHomology_compl_singleton_three_iff_injective_absoluteToRelative
        x₀).mp h₃))

omit [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M] in
theorem exists_ne_zero_topHomologyClass_of_isSphereHurewiczIsomorphism
    (x : M) (c : integralSingularHomology 3 (liftedHomotopySphere.{u} 2))
    (hc : IsSphereHurewiczIsomorphism 2 M x c)
    (γ : HomotopyGroup (Fin 3) M x) (hγ : γ ≠ 1) :
    ∃ z : IntegralHomology M 3, z ≠ 0 :=
  ⟨sphereHurewicz 2 x c γ, fun h0 =>
    hγ (hc.1.injective (h0.trans (sphereHurewicz_one 2 x c).symm))⟩

omit [IsManifold ThreeModel ∞ M] in
theorem nonempty_linearEquiv_int_of_isSphereHurewiczIsomorphism (x₀ : M)
    (h₃ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3))
    (x : M) (c : integralSingularHomology 3 (liftedHomotopySphere.{u} 2))
    (hc : IsSphereHurewiczIsomorphism 2 M x c)
    (γ : HomotopyGroup (Fin 3) M x) (hγ : γ ≠ 1) :
    Nonempty (IntegralHomology M 3 ≃ₗ[ℤ] ℤ) := by
  obtain ⟨z, hz⟩ := exists_ne_zero_topHomologyClass_of_isSphereHurewiczIsomorphism x c hc γ hγ
  exact (nonempty_linearEquiv_int_iff_nontrivial_of_punctured_subsingleton_three x₀ h₃).mpr
    ⟨0, z, fun h => hz h.symm⟩

theorem hasTopHomologyDegreeFunctional_of_surjective_sphereMap
    (M : Type) [TopologicalSpace M]
    (φ : C(M, SphereThree))
    (h : Function.Surjective (integralHomologyMap 3 φ)) :
    HasTopHomologyDegreeFunctional M := by
  let e : IntegralHomology SphereThree 3 ≃ₗ[ℤ] ℤ :=
    integralSphereTopHomologyEquiv 2 (EuclideanSpace ℝ (Fin 4)) (by simp)
  exact ⟨e.toLinearMap.comp (integralHomologyMap 3 φ).hom, e.surjective.comp h⟩

theorem hasTopHomologyDegreeFunctional_sphereThree :
    HasTopHomologyDegreeFunctional SphereThree :=
  HasTopHomologyDegreeFunctional.of_linearEquiv
    (integralSphereTopHomologyEquiv 2 (EuclideanSpace ℝ (Fin 4)) (by simp))

theorem not_hasTopHomologyDegreeFunctional_threeSpace :
    ¬ HasTopHomologyDegreeFunctional DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace := by
  rintro ⟨φ, hφ⟩
  obtain ⟨a, ha⟩ := hφ 1
  have hsub : Subsingleton (IntegralHomology DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace 3) :=
    subsingleton_integralHomology_three_threeSpace
  have hzero : φ a = 0 := by rw [hsub.allEq a 0, map_zero]
  rw [hzero] at ha
  exact one_ne_zero ha.symm

theorem not_forall_hasTopHomologyDegreeFunctional_of_subsingleton :
    ¬ (∀ (X : Type) [TopologicalSpace X],
        Subsingleton (IntegralHomology X 3) → HasTopHomologyDegreeFunctional X) :=
  fun h => not_hasTopHomologyDegreeFunctional_threeSpace
    (h DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace subsingleton_integralHomology_three_threeSpace)

def ClosedThreeManifoldTopHomologyDegreeInput : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M], HasTopHomologyDegreeFunctional M

def ClosedThreeManifoldInfiniteCyclicTopHomologyFrontier : Prop :=
  ThreeManifold.noncompactThreeManifoldTopHomologyVanishing.{u} ∧
    ClosedThreeManifoldTopHomologyDegreeInput.{u}

theorem closedThreeManifoldTopHomologyDegreeInput_of_forall_nonempty_linearEquiv_int
    (h : ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
      [IsManifold ThreeModel ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M],
      Nonempty (IntegralHomology M 3 ≃ₗ[ℤ] ℤ)) :
    ClosedThreeManifoldTopHomologyDegreeInput.{u} :=
  fun M htop hchart hman hT2 hcomp hconn =>
    HasTopHomologyDegreeFunctional.of_linearEquiv
      (Classical.choice (@h M htop hchart hman hT2 hcomp hconn))

theorem nonempty_linearEquiv_int_of_closedThreeManifoldInfiniteCyclicTopHomologyFrontier
    (h : ClosedThreeManifoldInfiniteCyclicTopHomologyFrontier.{u})
    (M : Type u) [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold ThreeModel ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] (x₀ : M) :
    Nonempty (IntegralHomology M 3 ≃ₗ[ℤ] ℤ) :=
  (nonempty_linearEquiv_int_iff_hasTopHomologyDegreeFunctional (M := M) x₀
    (ThreeManifold.subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
      h.1 x₀)).mpr (h.2 M)

end DifferentialGeometry.Topology.ThreeManifold

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let ns : Name := `DifferentialGeometry.Topology.ThreeManifold
  let decls : List String :=
    ["HasTopHomologyDegreeFunctional",
      "hasTopHomologyDegreeFunctional_of_punctured_subsingleton_two",
      "hasTopHomologyDegreeFunctional_iff_nontrivial_of_punctured_subsingleton_three",
      "nonempty_linearEquiv_int_iff_hasTopHomologyDegreeFunctional",
      "nonempty_linearEquiv_int_iff_nontrivial_of_punctured_subsingleton_three",
      "nonempty_linearEquiv_int_iff_exists_ne_zero_generator",
      "exists_ne_zero_topHomologyClass_of_isSphereHurewiczIsomorphism",
      "nonempty_linearEquiv_int_of_isSphereHurewiczIsomorphism",
      "nonempty_linearEquiv_int_of_punctured_subsingleton",
      "hasTopHomologyDegreeFunctional_of_noncompactPoincareDuality_of_simplyConnected",
      "nonempty_linearEquiv_int_of_noncompactPoincareDuality_of_noncompactVanishing",
      "hasTopHomologyDegreeFunctional_of_surjective_absoluteToRelative",
      "hasTopHomologyDegreeFunctional_of_surjective_sphereMap",
      "hasTopHomologyDegreeFunctional_sphereThree",
      "not_hasTopHomologyDegreeFunctional_threeSpace",
      "not_forall_hasTopHomologyDegreeFunctional_of_subsingleton",
      "ClosedThreeManifoldTopHomologyDegreeInput",
      "ClosedThreeManifoldInfiniteCyclicTopHomologyFrontier",
      "closedThreeManifoldTopHomologyDegreeInput_of_forall_nonempty_linearEquiv_int",
      "nonempty_linearEquiv_int_of_closedThreeManifoldInfiniteCyclicTopHomologyFrontier"]
  for d in decls do
    let n := ns.str d
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"
