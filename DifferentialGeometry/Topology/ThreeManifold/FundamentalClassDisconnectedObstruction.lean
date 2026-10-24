import Mathlib.Algebra.Homology.HomologicalComplexBiprod
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Basic.Real.Sign
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereTopHomology
import DifferentialGeometry.Topology.FundamentalGroup.Sphere
import DifferentialGeometry.Topology.Homology.IntegralChainMaps
import DifferentialGeometry.Topology.Homology.DisjointUnion

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.Topology

theorem exists_ne_zero_integralSingularHomology_three_sphereThree :
    ∃ z : integralSingularHomology 3 SphereThree, z ≠ 0 := by
  let e := integralSphereTopHomologyEquiv 2 (EuclideanSpace ℝ (Fin 4)) (by simp)
  exact ⟨e.symm 1, fun h => one_ne_zero (by rw [← e.apply_symm_apply 1, h, map_zero])⟩

theorem not_subsingleton_integralSingularHomology_three_compl_singleton_disjointUnion
    (x : SphereThree) :
    ¬ Subsingleton
      (integralSingularHomology 3 ({Sum.inl x}ᶜ : Set (SphereThree ⊕ SphereThree))) := by
  have hY : ¬ Subsingleton (integralSingularHomology 3 SphereThree) := by
    intro hsub
    obtain ⟨z, hz⟩ := exists_ne_zero_integralSingularHomology_three_sphereThree
    exact hz (hsub.allEq z 0)
  exact not_subsingleton_homology_compl_singleton_sum 3 x hY

theorem not_subsingleton_integralHomology_three_compl_singleton_disjointUnion
    (x : SphereThree) :
    ¬ Subsingleton
      (IntegralHomology ({Sum.inl x}ᶜ : Set (SphereThree ⊕ SphereThree)) 3) :=
  not_subsingleton_integralSingularHomology_three_compl_singleton_disjointUnion x

theorem not_forall_subsingleton_integralHomology_three_compl_singleton_disjointUnion :
    ¬ (∀ x : SphereThree ⊕ SphereThree,
        Subsingleton (IntegralHomology ({x}ᶜ : Set (SphereThree ⊕ SphereThree)) 3)) :=
  fun h =>
    not_subsingleton_integralHomology_three_compl_singleton_disjointUnion sphereThreeNorth
      (h (Sum.inl sphereThreeNorth))

theorem not_preconnectedSpace_disjointUnion_sphereThree :
    ¬ PreconnectedSpace (SphereThree ⊕ SphereThree) := by
  intro hp
  have hunion : (univ : Set (SphereThree ⊕ SphereThree)) ⊆
      Set.range (Sum.inl : SphereThree → SphereThree ⊕ SphereThree) ∪
        Set.range (Sum.inr : SphereThree → SphereThree ⊕ SphereThree) := by
    intro z _
    rcases z with a | b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  have hdisj : Disjoint (Set.range (Sum.inl : SphereThree → SphereThree ⊕ SphereThree))
      (Set.range (Sum.inr : SphereThree → SphereThree ⊕ SphereThree)) := by
    rw [Set.disjoint_left]
    rintro z ⟨a, rfl⟩ ⟨b, hb⟩
    exact Sum.inr_ne_inl hb
  rcases IsPreconnected.subset_or_subset isOpen_range_inl isOpen_range_inr hdisj hunion
      (@isPreconnected_univ _ _ hp) with h1 | h2
  · have hm : (Sum.inr sphereThreeNorth : SphereThree ⊕ SphereThree) ∈
        Set.range (Sum.inl : SphereThree → SphereThree ⊕ SphereThree) := h1 (mem_univ _)
    obtain ⟨a, ha⟩ := hm
    exact Sum.inr_ne_inl ha.symm
  · have hm : (Sum.inl sphereThreeNorth : SphereThree ⊕ SphereThree) ∈
        Set.range (Sum.inr : SphereThree → SphereThree ⊕ SphereThree) := h2 (mem_univ _)
    obtain ⟨b, hb⟩ := hm
    exact Sum.inl_ne_inr hb.symm

end DifferentialGeometry.RicciFlow.Surgery.Topology

open Lean in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for n in [``DifferentialGeometry.RicciFlow.Surgery.Topology.exists_ne_zero_integralSingularHomology_three_sphereThree,
      ``DifferentialGeometry.RicciFlow.Surgery.Topology.not_subsingleton_integralSingularHomology_three_compl_singleton_disjointUnion,
      ``DifferentialGeometry.RicciFlow.Surgery.Topology.not_subsingleton_integralHomology_three_compl_singleton_disjointUnion,
      ``DifferentialGeometry.RicciFlow.Surgery.Topology.not_forall_subsingleton_integralHomology_three_compl_singleton_disjointUnion,
      ``DifferentialGeometry.RicciFlow.Surgery.Topology.not_preconnectedSpace_disjointUnion_sphereThree] do
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => allowed.contains a) do
      throwError "unexpected axioms for {n}: {axs}"
