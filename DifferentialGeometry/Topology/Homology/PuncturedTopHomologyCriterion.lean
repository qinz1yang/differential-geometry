module

public import DifferentialGeometry.Topology.Homology.Punctures.FundamentalClassInputReduction
public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassMinimalHypotheses
public import DifferentialGeometry.Topology.Homology.Punctures.FundamentalClassRealizationCriterion
public import DifferentialGeometry.Topology.Homology.NoncompactPoincareDualityFrontier
public import DifferentialGeometry.Topology.ThreeManifold.FundamentalClassDuality
public import DifferentialGeometry.Topology.Algebra.Module.ExactSequenceRankOne

public section

noncomputable section

open CategoryTheory Module Set

universe u

namespace DifferentialGeometry.Topology

theorem injective_of_surjective_intLinearMap_int (φ : ℤ →ₗ[ℤ] ℤ)
    (hφ : Function.Surjective φ) : Function.Injective φ :=
  DifferentialGeometry.Algebra.Module.injective_of_surjective_of_linearEquiv_int
    φ (LinearEquiv.refl ℤ ℤ) (LinearEquiv.refl ℤ ℤ) hφ

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem injective_subsingletonInclusion_of_subsingleton_localTopHomology_succ (n : ℕ)
    (hd : finrank ℝ E = n + 2) (M : Type u) [TopologicalSpace M] [T1Space M]
    [ChartedSpace E M] (x : M) :
    Function.Injective (integralSingularHomologyMap (n + 2)
      (singularSubspaceInclusion ({x}ᶜ : Set M))) := by
  have hloc : Subsingleton (integralLocalHomology (n + 3) x) :=
    integralManifoldLocal_subsingleton E n (n + 3) hd (by omega) M x
  intro a b hab
  have hex := LinearMap.exact_iff.mp
    (integralRelative_exact_subspace (X := M) (n + 2) ({x}ᶜ))
  have hmem : a - b ∈ LinearMap.ker (integralSingularHomologyMap (n + 2)
      (singularSubspaceInclusion ({x}ᶜ : Set M))) :=
    LinearMap.mem_ker.mpr (by rw [map_sub, hab, sub_self])
  rw [hex] at hmem
  obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hmem
  rw [hloc.allEq c 0, map_zero] at hc
  exact sub_eq_zero.mp hc.symm

theorem nonempty_linearEquiv_int_of_subsingleton_compl_singleton (n : ℕ)
    (hd : finrank ℝ E = n + 2) (M : Type u) [TopologicalSpace M] [T1Space M]
    [ChartedSpace E M] (x : M)
    (hsurj : Function.Surjective (integralAbsoluteToRelative (n + 2) ({x}ᶜ : Set M)))
    (h : Subsingleton (integralSingularHomology (n + 2) ({x}ᶜ : Set M))) :
    Nonempty (integralSingularHomology (n + 2) M ≃ₗ[ℤ] ℤ) := by
  have hf : Function.Injective (integralSingularHomologyMap (n + 2)
      (singularSubspaceInclusion ({x}ᶜ : Set M))) :=
    injective_subsingletonInclusion_of_subsingleton_localTopHomology_succ (E := E) n hd M x
  exact (DifferentialGeometry.Algebra.Module.subsingleton_iff_nonempty_linearEquiv_int_of_injective_kernel
    (f := integralSingularHomologyMap (n + 2) (singularSubspaceInclusion ({x}ᶜ : Set M)))
    (g := integralAbsoluteToRelative (n + 2) ({x}ᶜ : Set M)) hf
    (LinearMap.exact_iff.mp (integralRelative_exact_absolute (X := M) (n + 2) ({x}ᶜ))).symm
    hsurj (integralManifoldLocalTopEquiv E n hd M x)).mp h

theorem subsingleton_compl_singleton_of_nonempty_linearEquiv_int (n : ℕ)
    (hd : finrank ℝ E = n + 2) (M : Type u) [TopologicalSpace M] [T1Space M]
    [ChartedSpace E M] (x : M)
    (hsurj : Function.Surjective (integralAbsoluteToRelative (n + 2) ({x}ᶜ : Set M)))
    (he : Nonempty (integralSingularHomology (n + 2) M ≃ₗ[ℤ] ℤ)) :
    Subsingleton (integralSingularHomology (n + 2) ({x}ᶜ : Set M)) := by
  have hf : Function.Injective (integralSingularHomologyMap (n + 2)
      (singularSubspaceInclusion ({x}ᶜ : Set M))) :=
    injective_subsingletonInclusion_of_subsingleton_localTopHomology_succ (E := E) n hd M x
  exact (DifferentialGeometry.Algebra.Module.subsingleton_iff_nonempty_linearEquiv_int_of_injective_kernel
    (f := integralSingularHomologyMap (n + 2) (singularSubspaceInclusion ({x}ᶜ : Set M)))
    (g := integralAbsoluteToRelative (n + 2) ({x}ᶜ : Set M)) hf
    (LinearMap.exact_iff.mp (integralRelative_exact_absolute (X := M) (n + 2) ({x}ᶜ))).symm
    hsurj (integralManifoldLocalTopEquiv E n hd M x)).mpr he

theorem subsingleton_compl_singleton_iff_nonempty_linearEquiv_int (n : ℕ)
    (hd : finrank ℝ E = n + 2) (M : Type u) [TopologicalSpace M] [T1Space M]
    [ChartedSpace E M] (x : M)
    (hsurj : Function.Surjective (integralAbsoluteToRelative (n + 2) ({x}ᶜ : Set M))) :
    Subsingleton (integralSingularHomology (n + 2) ({x}ᶜ : Set M)) ↔
      Nonempty (integralSingularHomology (n + 2) M ≃ₗ[ℤ] ℤ) :=
  ⟨fun h => nonempty_linearEquiv_int_of_subsingleton_compl_singleton n hd M x hsurj h,
    fun he => subsingleton_compl_singleton_of_nonempty_linearEquiv_int n hd M x hsurj he⟩

theorem nonempty_linearEquiv_int_sphereThree :
    Nonempty (integralSingularHomology 3 SphereThree ≃ₗ[ℤ] ℤ) :=
  ⟨integralSphereTopHomologyEquiv 2 (EuclideanSpace ℝ (Fin 4)) (by simp)⟩

theorem not_nonempty_linearEquiv_int_euclideanThree :
    ¬ Nonempty (integralSingularHomology 3 (EuclideanSpace ℝ (Fin 3)) ≃ₗ[ℤ] ℤ) := by
  rintro ⟨e⟩
  have hsub := integralSingularHomology_subsingleton_of_contractible 3 (by norm_num)
    (EuclideanSpace ℝ (Fin 3))
  exact zero_ne_one (e.symm.injective (hsub.allEq _ _))

theorem subsingleton_integralSingularHomology_three_compl_singleton_sphereThree
    (v : SphereThree) :
    Subsingleton (integralSingularHomology 3 ({v}ᶜ : Set SphereThree)) :=
  integralSingularHomology_subsingleton_of_punctured_sphere 3 (by norm_num) v

theorem surjective_integralAbsoluteToRelative_three_compl_singleton_sphereThree
    (v : SphereThree) :
    Function.Surjective (integralAbsoluteToRelative 3 ({v}ᶜ : Set SphereThree)) := by
  have hconn : integralRelativeConnecting 2 ({v}ᶜ : Set SphereThree) = 0 := by
    have hsub := integralSingularHomology_subsingleton_of_punctured_sphere 2 (by norm_num) v
    exact LinearMap.ext fun a => hsub.allEq _ 0
  have hex := LinearMap.exact_iff.mp (integralRelative_exact_relative (X := SphereThree) 2 ({v}ᶜ))
  exact LinearMap.range_eq_top.mp (by rw [← hex, hconn, LinearMap.ker_zero])

theorem subsingleton_integralSingularHomology_three_compl_singleton_sphereThree_iff
    (v : SphereThree) :
    Subsingleton (integralSingularHomology 3 ({v}ᶜ : Set SphereThree)) ↔
      Nonempty (integralSingularHomology 3 SphereThree ≃ₗ[ℤ] ℤ) :=
  subsingleton_compl_singleton_iff_nonempty_linearEquiv_int
    (E := EuclideanSpace ℝ (Fin 3)) 1 (by simp) SphereThree v
    (surjective_integralAbsoluteToRelative_three_compl_singleton_sphereThree v)

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

open DifferentialGeometry.Topology.ThreeManifold
open scoped _root_.Manifold ContDiff

theorem subsingleton_compl_singleton_three_of_infiniteCyclicTopHomology
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
    (x₀ : M) (hpd : noncompactPoincareDualityTwoOne ({x₀}ᶜ : Set M))
    (he : Nonempty (IntegralHomology M 3 ≃ₗ[ℤ] ℤ)) :
    Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3) := by
  have hsurj : Function.Surjective (integralAbsoluteToRelative 3 ({x₀}ᶜ : Set M)) :=
    ThreeManifold.absoluteToRelative_surjective_of_noncompactPoincareDuality_punctured x₀ hpd
  have hf : Function.Injective (integralSingularHomologyMap 3
      (singularSubspaceInclusion ({x₀}ᶜ : Set M))) :=
    injective_subsingletonInclusion_of_subsingleton_localIntegralHomology_four x₀
  exact (DifferentialGeometry.Algebra.Module.subsingleton_iff_nonempty_linearEquiv_int_of_injective_kernel
    (f := integralSingularHomologyMap 3 (singularSubspaceInclusion ({x₀}ᶜ : Set M)))
    (g := (absoluteToRelative M ({x₀}ᶜ) 3).hom) hf
    (LinearMap.exact_iff.mp (integralRelative_exact_absolute 3 ({x₀}ᶜ : Set M))).symm
    hsurj (localIntegralHomologyEquivInt (M := M) x₀)).mpr he

theorem nonempty_integralHomology_linearEquiv_int_of_punctured_subsingleton
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M]
    (x₀ : M) (h₃ : Subsingleton (IntegralHomology ({x₀}ᶜ : Set M) 3))
    (hsurj : Function.Surjective (absoluteToRelative M ({x₀}ᶜ) 3)) :
    Nonempty (IntegralHomology M 3 ≃ₗ[ℤ] ℤ) := by
  have hf : Function.Injective (integralSingularHomologyMap 3
      (singularSubspaceInclusion ({x₀}ᶜ : Set M))) :=
    injective_subsingletonInclusion_of_subsingleton_localIntegralHomology_four x₀
  exact (DifferentialGeometry.Algebra.Module.subsingleton_iff_nonempty_linearEquiv_int_of_injective_kernel
    (f := integralSingularHomologyMap 3 (singularSubspaceInclusion ({x₀}ᶜ : Set M)))
    (g := (absoluteToRelative M ({x₀}ᶜ) 3).hom) hf
    (LinearMap.exact_iff.mp (integralRelative_exact_absolute 3 ({x₀}ᶜ : Set M))).symm
    hsurj (localIntegralHomologyEquivInt (M := M) x₀)).mp h₃

theorem nonempty_integralHomology_linearEquiv_int_of_noncompactThreeManifoldTopHomologyVanishing
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    [ConnectedSpace M] [T2Space M] (x₀ : M)
    (hv : ThreeManifold.noncompactThreeManifoldTopHomologyVanishing.{u})
    (hsurj : Function.Surjective (absoluteToRelative M ({x₀}ᶜ) 3)) :
    Nonempty (IntegralHomology M 3 ≃ₗ[ℤ] ℤ) :=
  nonempty_integralHomology_linearEquiv_int_of_punctured_subsingleton x₀
    (ThreeManifold.subsingleton_integralHomology_compl_singleton_of_noncompactThreeManifoldTopHomologyVanishing
      hv x₀) hsurj

theorem exists_unique_fundamentalClass_of_noncompactPoincareDuality_of_infiniteCyclicTopHomology
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M]
    (o : DifferentialGeometry.Topology.Manifold.Background.TangentOrientationSection M) (x₀ : M) (htransport : ThreeManifold.localClassTransport o)
    (hpd : noncompactPoincareDualityTwoOne ({x₀}ᶜ : Set M))
    (he : Nonempty (IntegralHomology M 3 ≃ₗ[ℤ] ℤ)) :
    ∃! z : IntegralHomology M 3, ∀ x : M,
      absoluteToRelative M ({x}ᶜ) 3 z = localOrientationClass o x :=
  ThreeManifold.exists_unique_fundamentalClass_of_puncturedVanishing_through_connecting (x := x₀) (o := o)
    ⟨ThreeManifold.subsingleton_integralHomology_compl_singleton_two_of_noncompactPoincareDuality_of_simplyConnected
        x₀ hpd,
      subsingleton_compl_singleton_three_of_infiniteCyclicTopHomology x₀ hpd he⟩
    htransport

end DifferentialGeometry.Topology
