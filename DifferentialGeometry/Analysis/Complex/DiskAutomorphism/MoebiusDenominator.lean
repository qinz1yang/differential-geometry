module

public import DifferentialGeometry.Analysis.Complex.DiskAutomorphism.Basic

@[expose] public section

noncomputable section

open scoped ComplexConjugate

namespace Complex

theorem one_sub_conj_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - conj a * z ≠ 0 :=
  diskMoebius_denominator_ne_zero ha hz.le

theorem one_add_conj_mul_ne_zero {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) :
    1 + conj a * w ≠ 0 := by
  have h := diskMoebius_denominator_ne_zero (a := a) (z := -w) ha (by simpa using hw.le)
  simpa [sub_neg_eq_add, mul_neg] using h

end Complex
