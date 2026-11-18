module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace WithLp

theorem norm_toLp_prod_le {W : Type*} [NormedAddCommGroup W] (w : W) (t : ℝ) :
    ‖(WithLp.toLp 2 (w, t) : WithLp 2 (W × ℝ))‖ ≤ ‖w‖ + |t| := by
  rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_le_left (by positivity)]
  have h1 : (WithLp.toLp 2 (w, t) : WithLp 2 (W × ℝ)).fst = w := rfl
  have h2 : (WithLp.toLp 2 (w, t) : WithLp 2 (W × ℝ)).snd = t := rfl
  rw [h1, h2, Real.norm_eq_abs]
  nlinarith [norm_nonneg w, abs_nonneg t, sq_abs t]

end WithLp
