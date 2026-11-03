module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis.ODE

theorem wronskian_hasDerivAt_zero
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : ℝ → F →L[ℝ] F) (J K J' K' : ℝ → F) {t : ℝ}
    (hJ : HasDerivAt J (J' t) t) (hJ' : HasDerivAt J' (-(A t) (J t)) t)
    (hK : HasDerivAt K (K' t) t) (hK' : HasDerivAt K' (-(A t) (K t)) t)
    (hA : ∀ x y, inner ℝ (A t x) y = inner ℝ x (A t y)) :
    HasDerivAt (fun s => inner ℝ (J' s) (K s) - inner ℝ (J s) (K' s)) 0 t := by
  have hleft : HasDerivAt (fun s => inner ℝ (J' s) (K s))
      (inner ℝ (J' t) (K' t) + inner ℝ (-(A t) (J t)) (K t)) t :=
    HasDerivAt.inner ℝ hJ' hK
  have hright : HasDerivAt (fun s => inner ℝ (J s) (K' s))
      (inner ℝ (J t) (-(A t) (K t)) + inner ℝ (J' t) (K' t)) t :=
    HasDerivAt.inner ℝ hJ hK'
  have hsub : HasDerivAt (fun s => inner ℝ (J' s) (K s) - inner ℝ (J s) (K' s))
      ((inner ℝ (J' t) (K' t) + inner ℝ (-(A t) (J t)) (K t)) -
        (inner ℝ (J t) (-(A t) (K t)) + inner ℝ (J' t) (K' t))) t :=
    hleft.sub hright
  refine hsub.congr_deriv ?_
  simp only [inner_neg_left, inner_neg_right]
  rw [hA (J t) (K t)]
  ring

end DifferentialGeometry.Analysis.ODE
