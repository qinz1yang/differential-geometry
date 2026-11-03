module

public import Mathlib.Analysis.Normed.Lp.ProdLp

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Analysis

def splittingFirstBlock {E F G : Type*}
    [SeminormedAddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup F] [Module ℝ F]
    [SeminormedAddCommGroup G] [Module ℝ G]
    (Q : E ≃ₗᵢ[ℝ] WithLp 2 (F × G)) : E →L[ℝ] F :=
  (WithLp.fstL 2 ℝ F G).comp (Q : E →L[ℝ] WithLp 2 (F × G))

end DifferentialGeometry.Analysis
