module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace DifferentialGeometry.Analysis.Calculus

theorem inner_deriv_nonpos_of_nonneg_endpoint {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {A : ℝ → W →L[ℝ] W} {B : W →L[ℝ] W} {a b : ℝ} (hab : a < b)
    (hd : HasDerivWithinAt A B (Set.Iic b) b) (hpos : ∀ t ∈ Set.Icc a b, (A t).IsPositive)
    {v : W} (hv : A b v = 0) : inner ℝ (B v) v ≤ 0 := by
  have heval := hd.clm_apply (hasDerivWithinAt_const b (Iic b) v)
  simp only [map_zero, add_zero] at heval
  have hscalar := heval.inner ℝ (hasDerivWithinAt_const b (Iic b) v)
  simp only [inner_zero_right, zero_add] at hscalar
  have hlim : Tendsto (slope (fun t => inner ℝ (A t v) v) b)
      (𝓝[<] b) (𝓝 (inner ℝ (B v) v)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : b ∉ Iio b)).mp
      (hscalar.mono Iio_subset_Iic_self)
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  rw [slope_def_field, hv, inner_zero_left, sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos
    ((hpos t ⟨ht.1.le, ht.2.le⟩).inner_nonneg_left v) (sub_nonpos.mpr ht.2.le)

end DifferentialGeometry.Analysis.Calculus
