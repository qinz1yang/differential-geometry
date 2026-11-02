import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Relative
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.EuclideanLocalTop
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set Metric Module

namespace DifferentialGeometry.Topology

theorem not_surjective_absoluteToRelative_euclideanSpace_compl_origin (n : ℕ) (hn : 1 ≤ n) :
    ¬ Function.Surjective
      (integralAbsoluteToRelative n ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hmain : ¬ Function.Surjective
      (integralAbsoluteToRelative (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro hsurj
    obtain ⟨c, hc⟩ := exists_integralLocalHomology_generator
      (E := EuclideanSpace ℝ (Fin n)) (0 : EuclideanSpace ℝ (Fin n))
    change integralRelativeHomology (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) at c
    have hc_ne : c ≠ 0 := by
      intro hc0
      have h1 : (0 : ℤ) = 1 := hc.1 (by simp [hc0])
      exact zero_ne_one h1
    obtain ⟨a, ha⟩ := hsurj c
    have hsub : Subsingleton (integralSingularHomology
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) (EuclideanSpace ℝ (Fin n))) :=
      integralSingularHomology_subsingleton_of_contractible _ (by omega) _
    exact hc_ne (by rw [← ha, hsub.allEq a 0, map_zero])
  rw [hfin] at hmain
  exact hmain

end DifferentialGeometry.Topology
