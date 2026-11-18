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

theorem prod_eq_zero {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {z : WithLp 2 (A × B)} (h1 : z.fst = 0) (h2 : z.snd = 0) : z = 0 := by
  have h : WithLp.ofLp z = 0 := Prod.ext h1 h2
  calc z = WithLp.toLp 2 (WithLp.ofLp z) := (WithLp.toLp_ofLp 2 z).symm
    _ = WithLp.toLp 2 0 := by rw [h]
    _ = 0 := rfl

end WithLp
