module

public import DifferentialGeometry.Topology.Homology.LocalHomologyGeneratorCriterion
public import DifferentialGeometry.Topology.Homology.SphereGeneratorCriterion

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Module
open scoped Simplicial Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

theorem euclideanStandardSimplexClass_generator_iff_exists_boundary_functional_eq_one :
    Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u}) ↔
      ∃ ψ : DifferentialGeometry.Topology.integralSingularHomology 2
          ({(0 : DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)}ᶜ :
            Set (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)) →ₗ[ℤ] ℤ,
        ψ DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexBoundaryClass.{u} = 1 := by
  constructor
  · intro h
    have hU : IsUnit
        ((DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
            (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2).trans
          (DifferentialGeometry.Topology.integralSphereTopHomologyEquiv 1
            (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)
            (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1))
          DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexBoundaryClass.{u}) :=
      (DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass_generator_iff_isUnit_boundaryClass).mp h
    obtain ⟨φ, -, hφ⟩ :=
      (DifferentialGeometry.RicciFlow.Surgery.Topology.isUnit_apply_iff_exists_surjective_functional
        ((DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
            (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2).trans
          (DifferentialGeometry.Topology.integralSphereTopHomologyEquiv 1
            (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)
            (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1)))
        DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexBoundaryClass.{u}).mp hU
    exact ⟨φ, hφ⟩
  · rintro ⟨ψ, hψ⟩
    exact DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass_generator_of_boundaryClass_functional_eq_one ψ hψ

theorem euclideanStandardSimplexClass_generator_iff_puncturedBoundaryClass_generator :
    Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u}) ↔
      Function.Bijective (fun z : ℤ => z •
        DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
          (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
          DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexBoundaryClass.{u}) :=
  (DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass_generator_iff_isUnit_boundaryClass).trans
    (DifferentialGeometry.RicciFlow.Surgery.Topology.isUnit_apply_iff_bijective_zsmul
      (DifferentialGeometry.Topology.integralSphereTopHomologyEquiv 1
        (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1)
        (DifferentialGeometry.Topology.liftedSphereSpace_finrank 1))
      (DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
        (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
        DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexBoundaryClass.{u}))

def euclideanStandardSimplexBoundarySphereClass :
    DifferentialGeometry.Topology.integralSingularHomology 2
      (DifferentialGeometry.Topology.liftedHomotopySphere.{u} 1) :=
  (DifferentialGeometry.Topology.integralSingularHomologyHomotopyEquiv 2
      (DifferentialGeometry.Topology.liftedSphereHomeomorph.{u} 1).toHomotopyEquiv).symm
    (DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
      (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
      DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexBoundaryClass.{u})

theorem euclideanStandardSimplexClass_generator_iff_isSphereHomologyGenerator :
    Function.Bijective (fun z : ℤ => z • DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexClass.{u}) ↔
      DifferentialGeometry.Topology.IsSphereHomologyGenerator.{u} 1
        euclideanStandardSimplexBoundarySphereClass.{u} := by
  rw [DifferentialGeometry.Topology.isSphereHomologyGenerator_iff_bijective_zsmul]
  have hdef : euclideanStandardSimplexBoundarySphereClass.{u} =
      (DifferentialGeometry.Topology.integralSingularHomologyHomotopyEquiv 2
        (DifferentialGeometry.Topology.liftedSphereHomeomorph.{u} 1).toHomotopyEquiv).symm
        (DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
          (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
          DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexBoundaryClass.{u}) := rfl
  rw [hdef]
  exact (euclideanStandardSimplexClass_generator_iff_puncturedBoundaryClass_generator).trans
    (DifferentialGeometry.RicciFlow.Surgery.Topology.bijective_zsmul_iff_of_linearEquiv
      (DifferentialGeometry.Topology.integralSingularHomologyHomotopyEquiv 2
        (DifferentialGeometry.Topology.liftedSphereHomeomorph.{u} 1).toHomotopyEquiv).symm
      (DifferentialGeometry.Topology.integralPuncturedSpaceSphereHomologyEquiv
        (DifferentialGeometry.Topology.liftedSphereSpace.{u} 1) 2
        DifferentialGeometry.RicciFlow.Surgery.Topology.euclideanStandardSimplexBoundaryClass.{u})).symm

variable {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeSpace M]
  [IsManifold DifferentialGeometry.RicciFlow.Surgery.Topology.ThreeModel ∞ M]

theorem exists_unique_fundamentalClass_iff_exists_and_injective_localization
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) :
    (∃! z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
        DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) ↔
      (∃ z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3, ∀ x : M,
        DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x) ∧
      Function.Injective (fun w : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3 =>
        fun x : M => DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 w) := by
  constructor
  · rintro ⟨z, hz, huniq⟩
    refine ⟨⟨z, hz⟩, ?_⟩
    intro w w' hww
    have hdiff : ∀ x : M, DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 (w - w') = 0 := by
      intro x
      have hx : DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 w = DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 w' :=
        congrFun hww x
      rw [map_sub, hx, sub_self]
    have hzw : ∀ x : M,
        DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 (z + (w - w')) = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x := by
      intro x
      rw [map_add, hdiff x, add_zero, hz x]
    have h1 : z + (w - w') = z := huniq _ hzw
    have h0 : w - w' = 0 := by
      have h2 := congrArg (fun t : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3 => t - z) h1
      simpa using h2
    exact sub_eq_zero.mp h0
  · rintro ⟨⟨z, hz⟩, hinj⟩
    exact ⟨z, hz, fun z' hz' => hinj (funext fun x => by
      change DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z' = DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 z
      rw [hz' x, hz x])⟩

theorem bijective_zsmul_of_forall_absoluteToRelative_eq_and_injective
    (o : DifferentialGeometry.RicciFlow.Surgery.Topology.TangentOrientationSection M) (x : M) (z : DifferentialGeometry.RicciFlow.Surgery.Topology.IntegralHomology M 3)
    (hz : ∀ y : M, DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({y}ᶜ) 3 z = DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o y)
    (hlocal : Function.Bijective (fun k : ℤ => k • DifferentialGeometry.RicciFlow.Surgery.Topology.localOrientationClass o x))
    (hinj : Function.Injective (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3)) :
    Function.Bijective (fun k : ℤ => k • z) := by
  constructor
  · intro a b hab
    apply hlocal.1
    have h := congrArg (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3) hab
    simpa only [map_zsmul, hz x] using h
  · intro w
    obtain ⟨k, hk⟩ := hlocal.2 (DifferentialGeometry.RicciFlow.Surgery.Topology.absoluteToRelative M ({x}ᶜ) 3 w)
    refine ⟨k, hinj ?_⟩
    rw [map_zsmul, hz x]
    exact hk

end DifferentialGeometry.Topology.ThreeManifold
