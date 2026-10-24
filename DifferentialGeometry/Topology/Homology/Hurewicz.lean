import DifferentialGeometry.Topology.Homology.HurewiczTwo
import DifferentialGeometry.Topology.Homology.HurewiczTwoAdditivity
import DifferentialGeometry.Topology.Homology.HurewiczThree
import DifferentialGeometry.Topology.Homology.CubeSphereGenerator
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.AddCircle
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy
import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
import DifferentialGeometry.Topology.FundamentalGroup.Circle
import DifferentialGeometry.Topology.Homology.HurewiczOne

noncomputable section

universe u

namespace DifferentialGeometry.Topology

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

noncomputable def hurewiczTwoAddEquiv (x : X) :
    Additive (HomotopyGroup (Fin 2) X x) ≃+ integralSingularHomology 2 X :=
  AddEquiv.ofBijective
    ({ toFun := fun a =>
        sphereHurewicz 1 x (integralLiftedSphereGenerator.{u} 1) a.toMul
       map_zero' := sphereHurewicz_one 1 x (integralLiftedSphereGenerator.{u} 1)
       map_add' := fun a b =>
         sphereHurewicz_two_mul x (integralLiftedSphereGenerator.{u} 1) a.toMul b.toMul } :
      Additive (HomotopyGroup (Fin 2) X x) →+ integralSingularHomology 2 X)
    (bijective_sphereHurewicz_two x (integralLiftedSphereGenerator.{u} 1)
      (integralLiftedSphereGenerator_isGenerator 1))

theorem hurewiczTwoAddEquiv_apply (x : X) (a : HomotopyGroup (Fin 2) X x) :
    hurewiczTwoAddEquiv x (Additive.ofMul a) =
      sphereHurewicz 1 x (integralLiftedSphereGenerator.{u} 1) a := rfl

noncomputable def hurewiczThreeAddEquiv (x : X)
    [Subsingleton (HomotopyGroup (Fin 2) X x)] :
    Additive (HomotopyGroup (Fin 3) X x) ≃+ integralSingularHomology 3 X :=
  AddEquiv.ofBijective
    ({ toFun := fun a =>
        sphereHurewicz 2 x (integralLiftedSphereGenerator.{u} 2) a.toMul
       map_zero' := sphereHurewicz_one 2 x (integralLiftedSphereGenerator.{u} 2)
       map_add' := fun a b =>
         sphereHurewicz_three_mul x (integralLiftedSphereGenerator.{u} 2) a.toMul b.toMul } :
      Additive (HomotopyGroup (Fin 3) X x) →+ integralSingularHomology 3 X)
    (bijective_sphereHurewicz_three x (integralLiftedSphereGenerator.{u} 2)
      (integralLiftedSphereGenerator_isGenerator 2))

theorem hurewiczThreeAddEquiv_apply (x : X)
    [Subsingleton (HomotopyGroup (Fin 2) X x)]
    (a : HomotopyGroup (Fin 3) X x) :
    hurewiczThreeAddEquiv x (Additive.ofMul a) =
      sphereHurewicz 2 x (integralLiftedSphereGenerator.{u} 2) a := rfl

theorem isSphereHurewiczIsomorphism_one (x : X) :
    IsSphereHurewiczIsomorphism 1 X x (integralLiftedSphereGenerator.{u} 1) := by
  refine ⟨(hurewiczTwoAddEquiv x).bijective, ?_⟩
  intro a b
  change sphereHurewicz 1 x (integralLiftedSphereGenerator.{u} 1) (a * b) =
    sphereHurewicz 1 x (integralLiftedSphereGenerator.{u} 1) a +
      sphereHurewicz 1 x (integralLiftedSphereGenerator.{u} 1) b
  have h := map_add (hurewiczTwoAddEquiv x) (Additive.ofMul a) (Additive.ofMul b)
  rw [← ofMul_mul a b] at h
  rw [hurewiczTwoAddEquiv_apply, hurewiczTwoAddEquiv_apply,
    hurewiczTwoAddEquiv_apply] at h
  exact h

theorem isSphereHurewiczIsomorphism_two (x : X)
    [Subsingleton (HomotopyGroup (Fin 2) X x)] :
    IsSphereHurewiczIsomorphism 2 X x (integralLiftedSphereGenerator.{u} 2) := by
  refine ⟨(hurewiczThreeAddEquiv x).bijective, ?_⟩
  intro a b
  change sphereHurewicz 2 x (integralLiftedSphereGenerator.{u} 2) (a * b) =
    sphereHurewicz 2 x (integralLiftedSphereGenerator.{u} 2) a +
      sphereHurewicz 2 x (integralLiftedSphereGenerator.{u} 2) b
  have h := map_add (hurewiczThreeAddEquiv x) (Additive.ofMul a) (Additive.ofMul b)
  rw [← ofMul_mul a b] at h
  rw [hurewiczThreeAddEquiv_apply, hurewiczThreeAddEquiv_apply,
    hurewiczThreeAddEquiv_apply] at h
  exact h

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

private noncomputable def loopCircleLiftedSphereHomeomorph :
    loopCircle ≃ₜ liftedHomotopySphere.{u} 0 :=
  (AddCircle.homeomorphCircle one_ne_zero).trans
    ((Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
      change z ∈ Metric.sphere (0 : ℂ) 1 ↔
        Complex.orthonormalBasisOneI.repr z ∈ Metric.sphere 0 1
      rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
        Complex.orthonormalBasisOneI.repr.norm_map]).trans Homeomorph.ulift.symm)

private theorem intAddEndomorphism_injective_of_surjective (f : ℤ →+ ℤ)
    (hs : Function.Surjective f) : Function.Injective f := by
  have hf (z : ℤ) : f z = z * f 1 := by
    conv_lhs => rw [show z = z • (1 : ℤ) by simp]
    rw [map_zsmul]
    simp
  obtain ⟨n, hn⟩ := hs 1
  have hmul : n * f 1 = 1 := by rw [← hf n]; exact hn
  have hnonzero : f 1 ≠ 0 := by
    intro h
    simp [h] at hmul
  intro a b hab
  have hab' : a * f 1 = b * f 1 := by
    calc
      a * f 1 = f a := (hf a).symm
      _ = f b := hab
      _ = b * f 1 := hf b
  exact mul_right_cancel₀ hnonzero hab'

theorem hurewiczOne_bijective_of_homotopyEquiv_circle
    {Y : Type u} [TopologicalSpace Y] [PathConnectedSpace Y]
    (h : Nonempty (ContinuousMap.HomotopyEquiv Y loopCircle)) (x : Y) :
    Function.Bijective (hurewiczOne x) := by
  obtain ⟨e⟩ := h
  let eH : integralSingularHomology 1 Y ≃+ ℤ :=
    ((integralSingularHomologyHomotopyEquiv 1
      (e.trans loopCircleLiftedSphereHomeomorph.toHomotopyEquiv)).trans
      (integralLiftedSphereTopEquiv 0)).toAddEquiv
  let eG : FundamentalGroup Y x ≃* Multiplicative ℤ :=
    (fundamentalGroupMulEquivOfHomotopyEquiv e x (e x) rfl).trans
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath
        (PathConnectedSpace.somePath (e x) (0 : loopCircle))).trans
        fundamentalGroupUnitAddCircleEquivInt)
  let F : Multiplicative ℤ →* Multiplicative ℤ :=
    eH.toMultiplicative.toMonoidHom.comp
      ((hurewiczOne x).comp eG.symm.toMonoidHom)
  let f : ℤ →+ ℤ := MonoidHom.toAdditiveRight F
  have hFsurj : Function.Surjective F :=
    eH.toMultiplicative.surjective.comp
      ((hurewiczOne_surjective x).comp eG.symm.surjective)
  have hfsurj : Function.Surjective f := by
    intro z
    obtain ⟨a, ha⟩ := hFsurj (Multiplicative.ofAdd z)
    refine ⟨Multiplicative.toAdd a, ?_⟩
    change Multiplicative.toAdd (F a) = z
    exact congrArg Multiplicative.toAdd ha
  have hfinj : Function.Injective f :=
    intAddEndomorphism_injective_of_surjective f hfsurj
  have hFinj : Function.Injective F := by
    intro a b hab
    apply Multiplicative.toAdd.injective
    exact hfinj (congrArg Multiplicative.toAdd hab)
  refine ⟨?_, hurewiczOne_surjective x⟩
  intro a b hab
  apply eG.injective
  apply hFinj
  simpa [F] using congrArg eH.toMultiplicative hab

end DifferentialGeometry.Topology
