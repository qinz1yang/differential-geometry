import DifferentialGeometry.Analysis.ODE.IndexForm.SmoothNegativeDirection
import DifferentialGeometry.Analysis.ODE.IndexForm.ConjugatePoint

set_option autoImplicit false

open Set
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry.Analysis.ODE

theorem IsJacobiFieldOn.exists_contDiff_indexForm_neg_shifted
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {R : ℝ → F →L[ℝ] F} {c : ℝ} {y v : ℝ → F}
    (hsol : IsJacobiFieldOn R 0 1 y v)
    (hc : c ∈ Ioo (0 : ℝ) 1)
    (hR : ContinuousOn R (Icc (0 : ℝ) 1))
    (hSym : ∀ t, ∀ x x' : F, ⟪R t x, x'⟫ = ⟪x, R t x'⟫)
    (hy : ContDiff ℝ ∞ y) (hya : y 0 = 0) (hyc : y c = 0)
    (hne : ∃ t ∈ Icc (0 : ℝ) 1, y t ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ 2 * a < 1 ∧
      ∃ Z : ℝ → F, ContDiff ℝ ∞ Z ∧ Z a = 0 ∧ Z 1 = 0 ∧
        indexForm R a 1 Z (deriv Z) Z (deriv Z) < 0 := by
  exact DifferentialGeometry.Analysis.ODE.IsJacobiFieldOn.exists_indexForm_neg_shifted
    hsol hc hR hSym hy hya hyc hne

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
