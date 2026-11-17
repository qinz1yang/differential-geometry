module

public import DifferentialGeometry.Geometry.Curvature.DimensionThree.RicciNotDeterminedByScalarAndRmNormBounds

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

theorem standardRmNormSq3_roundSphere_unit :
    standardRmNormSq3 (standardRmDiag3 2 2 2) = 12 := by
  rw [standardRmNormSq3_diag]
  norm_num [rmSecNormSq3, sec12Ric3, sec13Ric3, sec23Ric3]

theorem standardRmNormSq3_roundSphere_le_twelve (l : ℝ)
    (h0 : 0 ≤ l) (h2 : l ≤ 2) :
    standardRmNormSq3 (standardRmDiag3 l l l) ≤ 12 := by
  rw [standardRmNormSq3_diag]
  simp only [rmSecNormSq3, sec12Ric3, sec13Ric3, sec23Ric3]
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h2)]

theorem standardRmNormSq3_roundSphere_scalar_one_le_twelve :
    standardRmNormSq3 (standardRmDiag3 (1 / 3) (1 / 3) (1 / 3)) ≤ 12 := by
  rw [DifferentialGeometry.Geometry.Curvature.standardRmNormSq3_standardRmDiag3_roundSphere]
  norm_num

end DifferentialGeometry.Geometry.Curvature
