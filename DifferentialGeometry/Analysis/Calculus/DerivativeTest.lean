module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

theorem hasDerivWithinAt_nonpos_of_nonnegative_of_eq_zero
    {f f' : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t)
    (hlim : Tendsto f' (𝓝[<] b) (𝓝 L))
    (hnonneg : ∀ t ∈ Icc a b, 0 ≤ f t) (hzero : f b = 0) : L ≤ 0 := by
  have hdiff : DifferentiableOn ℝ f (Ioo a b) := fun t ht =>
    (hderiv t ht).differentiableAt.differentiableWithinAt
  have hcontWithin : ContinuousWithinAt f (Ioo a b) b :=
    (hcont b ⟨hab.le, le_rfl⟩).mono Ioo_subset_Icc_self
  have hlimDeriv : Tendsto (deriv f) (𝓝[<] b) (𝓝 L) :=
    hlim.congr' (by
      filter_upwards [Ioo_mem_nhdsLT hab] with t ht
      exact (hderiv t ht).deriv.symm)
  have hd : HasDerivWithinAt f L (Iic b) b :=
    hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hcontWithin (Ioo_mem_nhdsLT hab) hlimDeriv
  have hslope : Tendsto (slope f b) (𝓝[<] b) (𝓝 L) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : b ∉ Iio b)).mp
      (hd.mono Iio_subset_Iic_self)
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  rw [slope_def_field, hzero, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (hnonneg t ⟨ht.1.le, ht.2.le⟩)
    (sub_nonpos.mpr ht.2.le)

end DifferentialGeometry.Analysis
