module

public import DifferentialGeometry.Topology.Homology.Punctures.FundamentalClassRealizationCriterion
public import DifferentialGeometry.Topology.Homology.LocalHomologyGeneratorCriterion
public import DifferentialGeometry.Topology.Homology.SphereGeneratorCriterion
public import DifferentialGeometry.Topology.ThreeManifold.Homology.LocalOrientationDegree
public import DifferentialGeometry.Topology.FundamentalGroup.Sphere
public import DifferentialGeometry.Topology.Algebra.Module.RankInvariant

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

def puncturedAbsoluteToRelativeInjective (M : Type u) [TopologicalSpace M] : Prop :=
  ∃ x : M, Function.Injective (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3)

noncomputable def fundamentalClassCandidate {M : Type u} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) : Topology.IntegralHomology M 3 := by
  classical
  exact if h : ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x
    then Classical.choose h else 0

theorem fundamentalClassCandidate_eq_choose {M : Type u} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M)
    (h : ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x) :
    fundamentalClassCandidate o = Classical.choose h := by
  unfold fundamentalClassCandidate
  rw [dite_eq_left h]

theorem fundamentalClassCandidate_local {M : Type u} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M)
    (h : ∃! z : Topology.IntegralHomology M 3, ∀ x : M,
      DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x) :
    ∀ x : M, DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3 (fundamentalClassCandidate o) =
      DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x := by
  intro x
  rw [fundamentalClassCandidate_eq_choose o h]
  exact (Classical.choose_spec h).1 x

theorem injective_of_bijective_zsmul_linearMap {A B : Type*}
    [AddCommGroup A] [Module ℤ A] [AddCommGroup B] [Module ℤ B]
    (f : A →ₗ[ℤ] B) (z : A) (c : B) (hz : f z = c)
    (hgen : Function.Bijective (fun k : ℤ => k • z))
    (hlocal : Function.Bijective (fun k : ℤ => k • c)) :
    Function.Injective f :=
  LinearMap.injective_of_surjective_zsmul_of_injective_zsmul f hz hgen.surjective
    hlocal.injective

theorem bijective_zsmul_choose_iff_injective_absoluteToRelative
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M)
    (h : ∃! z : Topology.IntegralHomology M 3, ∀ y : M,
      DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o y)
    (hlocal : Function.Bijective (fun k : ℤ => k • DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x)) :
    Function.Bijective (fun k : ℤ => k • Classical.choose h) ↔
      Function.Injective (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3) := by
  have hz : ∀ y : M, DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({y}ᶜ) 3 (Classical.choose h) =
      DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o y := (Classical.choose_spec h).1
  constructor
  · intro hgen
    exact injective_of_bijective_zsmul_linearMap
      ((DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3).hom) (Classical.choose h)
      (DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x) (hz x) hgen hlocal
  · intro hinj
    exact bijective_zsmul_of_forall_absoluteToRelative_eq_and_injective o x
      (Classical.choose h) hz hlocal hinj

theorem bijective_zsmul_choose_of_injective_absoluteToRelative
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M)
    (h : ∃! z : Topology.IntegralHomology M 3, ∀ y : M,
      DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o y)
    (hlocal : Function.Bijective (fun k : ℤ => k • DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x))
    (hinj : Function.Injective (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3)) :
    Function.Bijective (fun k : ℤ => k • Classical.choose h) :=
  (bijective_zsmul_choose_iff_injective_absoluteToRelative o x h hlocal).mpr hinj

theorem fundamentalClassCandidate_generator_of_injective
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M)
    (h : ∃ z : Topology.IntegralHomology M 3, ∀ y : M,
      DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o y)
    (hlocal : Function.Bijective (fun k : ℤ => k • DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x))
    (hinj : Function.Injective (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({x}ᶜ) 3)) :
    Function.Bijective (fun k : ℤ => k • fundamentalClassCandidate o) := by
  have h' : ∃! z : Topology.IntegralHomology M 3, ∀ y : M,
      DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o y :=
    exists_unique_fundamentalClass_of_exists o h ⟨x, hinj⟩
  rw [fundamentalClassCandidate_eq_choose o h']
  exact bijective_zsmul_choose_of_injective_absoluteToRelative o x h' hlocal hinj

theorem puncturedAbsoluteToRelativeInjective_of_noncompactThreeManifoldTopHomologyVanishing
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [ConnectedSpace M] [T2Space M]
    (h : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    puncturedAbsoluteToRelativeInjective M := by
  refine ⟨Classical.arbitrary M, ?_⟩
  exact DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative_compl_singleton_injective_of_subsingleton
    (Classical.arbitrary M)
    (subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
      h (Classical.arbitrary M))

theorem bijective_zsmul_choose_of_noncompactThreeManifoldTopHomologyVanishing
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [ConnectedSpace M] [T2Space M]
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M)
    (h : ∃! z : Topology.IntegralHomology M 3, ∀ y : M,
      DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o y)
    (hlocal : Function.Bijective (fun k : ℤ => k • DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x))
    (hv : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    Function.Bijective (fun k : ℤ => k • Classical.choose h) :=
  bijective_zsmul_choose_of_injective_absoluteToRelative o x h hlocal
    (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative_compl_singleton_injective_of_subsingleton x
      (subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
        hv x))

theorem fundamentalClassCandidate_generator_of_noncompactThreeManifoldTopHomologyVanishing
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [ConnectedSpace M] [T2Space M]
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x : M)
    (h : ∃ z : Topology.IntegralHomology M 3, ∀ y : M,
      DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o y)
    (hlocal : Function.Bijective (fun k : ℤ => k • DifferentialGeometry.Topology.ThreeManifold.localOrientationClass o x))
    (hv : noncompactThreeManifoldTopHomologyVanishing.{u}) :
    Function.Bijective (fun k : ℤ => k • fundamentalClassCandidate o) :=
  fundamentalClassCandidate_generator_of_injective o x h hlocal
    (DifferentialGeometry.Topology.ThreeManifold.absoluteToRelative_compl_singleton_injective_of_subsingleton x
      (subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
        hv x))

theorem puncturedAbsoluteToRelativeInjective_sphereThree :
    puncturedAbsoluteToRelativeInjective
      DifferentialGeometry.Topology.SphereThree :=
  ⟨DifferentialGeometry.Topology.sphereThreeNorth,
    (Topology.absoluteToRelative_punctured_threeSphere_bijective
      DifferentialGeometry.Topology.sphereThreeNorth).1⟩

theorem exists_linearMap_eq_and_bijective_zsmul_not_bijective_zsmul :
    ∃ (A B : Type) (_ : AddCommGroup A) (_ : Module ℤ A)
      (_ : AddCommGroup B) (_ : Module ℤ B)
      (f : A →ₗ[ℤ] B) (z : A) (c : B),
      f z = c ∧ Function.Bijective (fun k : ℤ => k • c) ∧
        ¬ Function.Bijective (fun k : ℤ => k • z) := by
  refine ⟨ℤ × ℤ, ℤ, inferInstance, inferInstance, inferInstance, inferInstance,
    LinearMap.snd ℤ ℤ ℤ, (0, 1), 1, rfl, ?_, ?_⟩
  · constructor
    · intro a b hab
      simpa using hab
    · intro b
      exact ⟨b, by simp⟩
  · intro h
    obtain ⟨p, hp⟩ := h.surjective (1, 0)
    have hfst := congrArg Prod.fst hp
    simp at hfst

end DifferentialGeometry.Topology.ThreeManifold

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``DifferentialGeometry.Topology.ThreeManifold.puncturedAbsoluteToRelativeInjective,
      ``DifferentialGeometry.Topology.ThreeManifold.fundamentalClassCandidate,
      ``DifferentialGeometry.Topology.ThreeManifold.fundamentalClassCandidate_eq_choose,
      ``DifferentialGeometry.Topology.ThreeManifold.fundamentalClassCandidate_local,
      ``DifferentialGeometry.Topology.ThreeManifold.injective_of_bijective_zsmul_linearMap,
      ``DifferentialGeometry.Topology.ThreeManifold.bijective_zsmul_choose_iff_injective_absoluteToRelative,
      ``DifferentialGeometry.Topology.ThreeManifold.bijective_zsmul_choose_of_injective_absoluteToRelative,
      ``DifferentialGeometry.Topology.ThreeManifold.fundamentalClassCandidate_generator_of_injective,
      ``DifferentialGeometry.Topology.ThreeManifold.puncturedAbsoluteToRelativeInjective_of_noncompactThreeManifoldTopHomologyVanishing,
      ``DifferentialGeometry.Topology.ThreeManifold.bijective_zsmul_choose_of_noncompactThreeManifoldTopHomologyVanishing,
      ``DifferentialGeometry.Topology.ThreeManifold.fundamentalClassCandidate_generator_of_noncompactThreeManifoldTopHomologyVanishing,
      ``DifferentialGeometry.Topology.ThreeManifold.puncturedAbsoluteToRelativeInjective_sphereThree,
      ``DifferentialGeometry.Topology.ThreeManifold.exists_linearMap_eq_and_bijective_zsmul_not_bijective_zsmul] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"
