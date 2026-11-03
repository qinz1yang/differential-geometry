module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

@[expose] public section

open MeasureTheory Set

namespace DifferentialGeometry.Analysis

theorem integral_subtype_comap_smul_eq_of_tsupport_subset {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} (psi : ℝ → ℝ) (f : ℝ → F)
    (hs : tsupport psi ⊆ Set.Icc a b) :
    (∫ t : Set.Icc a b, psi t • f t ∂(volume.comap Subtype.val)) = ∫ t, psi t • f t := by
  rw [integral_subtype_comap (f := fun t => psi t • f t) measurableSet_Icc]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hs h)), zero_smul]

end DifferentialGeometry.Analysis
