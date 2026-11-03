module

public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section

noncomputable section

open Set Filter

namespace DifferentialGeometry.Analysis

theorem hasDerivWithinAt_endpoints_of_hasDerivWithinAt_Ioo {a b : ℝ} (hab : a < b)
    {f F : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivWithinAt f (F t) (Icc a b) t) :
    HasDerivWithinAt f (F a) (Ici a) a ∧ HasDerivWithinAt f (F b) (Iic b) b := by
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt f (F t) t :=
    (hderiv t ht).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hdiff : DifferentiableOn ℝ f (Ioo a b) :=
    fun t ht => (hd t ht).differentiableAt.differentiableWithinAt
  constructor
  · apply hasDerivWithinAt_Ici_of_tendsto_deriv hdiff
      ((hf a ⟨le_rfl, hab.le⟩).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsGT hab)
    have hlim : ContinuousWithinAt F (Ici a) a :=
      (continuousWithinAt_Icc_iff_Ici hab).mp (hF a ⟨le_rfl, hab.le⟩)
    apply (hlim.mono Ioi_subset_Ici_self).congr'
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    exact (hd t ht).deriv.symm
  · apply hasDerivWithinAt_Iic_of_tendsto_deriv hdiff
      ((hf b ⟨hab.le, le_rfl⟩).mono Ioo_subset_Icc_self) (Ioo_mem_nhdsLT hab)
    have hlim : ContinuousWithinAt F (Iic b) b :=
      (continuousWithinAt_Icc_iff_Iic hab).mp (hF b ⟨hab.le, le_rfl⟩)
    apply (hlim.mono Iio_subset_Iic_self).congr'
    filter_upwards [Ioo_mem_nhdsLT hab] with t ht
    exact (hd t ht).deriv.symm

end DifferentialGeometry.Analysis
