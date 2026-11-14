module

public import DifferentialGeometry.Topology.Homology.LocalHomologyGeneratorCriterion
public import DifferentialGeometry.Topology.Homology.EuclideanLocalTop

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

open DifferentialGeometry.Topology

def EuclideanStandardSimplexDegreeOne : Prop :=
  ∃ φ : integralLocalHomology 3 (0 : liftedSphereSpace.{u} 1) →ₗ[ℤ] ℤ,
    φ DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u} = 1

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
  [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M]

theorem localOrientationClass_generator_of_degreeOne
    (h : EuclideanStandardSimplexDegreeOne.{u}) (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M) :
    Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) := by
  obtain ⟨φ, hφ⟩ := h
  exact DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass_generator_of_euclideanStandardSimplex o x
    (DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass_generator_of_functional_eq_one φ hφ)

theorem localOrientationClass_generator_iff_simplexLocalClass
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M) (S : DifferentialGeometry.RicciFlow.Surgery.Topology.OrientedChartSimplex o x) :
    Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) ↔
      Function.Bijective (fun z : ℤ => z • S.localClass) := by
  rw [DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass_spec o x S]

theorem euclideanStandardSimplexClass_generator_iff_degreeOne :
    Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u}) ↔
      EuclideanStandardSimplexDegreeOne.{u} := by
  let e := integralEuclideanLocalTopEquiv (liftedSphereSpace.{u} 1) 1
    (liftedSphereSpace_finrank 1) 0
  constructor
  · intro h
    have hu : IsUnit (e DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u}) :=
      (DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass_generator_iff_isUnit_of_linearEquiv e).mp h
    obtain ⟨φ, -, hφ⟩ := (DifferentialGeometry.RicciFlow.Surgery.Topology.isUnit_apply_iff_exists_surjective_functional e _).mp hu
    exact ⟨φ, hφ⟩
  · intro h
    obtain ⟨φ, hφ⟩ := h
    exact DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass_generator_of_functional_eq_one φ hφ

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
