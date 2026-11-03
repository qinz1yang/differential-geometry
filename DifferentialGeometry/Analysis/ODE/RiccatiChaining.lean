module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set
open scoped ENNReal

theorem scalar_le_mul_pow_of_chain {X : Type*} {d : X → X → ℝ≥0∞} {R : X → ℝ} {D : ℝ}
    (hD : 1 < D)
    (hcmp : ∀ x y, 2 ≤ R x → d x y ≤ ENNReal.ofReal (1 / Real.sqrt (R x)) →
      R y ≤ D * R x)
    {x : X} {p : ℕ → X} (hp0 : p 0 = x)
    (hbig : ∀ k, 2 ≤ R (p k))
    (hchain : ∀ k, d (p k) (p (k + 1)) ≤
      ENNReal.ofReal (1 / Real.sqrt (D ^ k * R x))) :
    ∀ n, R (p n) ≤ D ^ n * R x := by
  intro n
  induction n with
  | zero => rw [hp0]; simp
  | succ n ih =>
    have hpnp : 0 < R (p n) := lt_of_lt_of_le (by norm_num) (hbig n)
    have hrad : 1 / Real.sqrt (D ^ n * R x) ≤ 1 / Real.sqrt (R (p n)) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 hpnp) (Real.sqrt_le_sqrt ih)
    have hbound : d (p n) (p (n + 1)) ≤
        ENNReal.ofReal (1 / Real.sqrt (R (p n))) :=
      le_trans (hchain n) (ENNReal.ofReal_le_ofReal hrad)
    have hstep := hcmp (p n) (p (n + 1)) (hbig n) hbound
    calc R (p (n + 1)) ≤ D * R (p n) := hstep
      _ ≤ D * (D ^ n * R x) := mul_le_mul_of_nonneg_left ih (lt_trans zero_lt_one hD).le
      _ = D ^ (n + 1) * R x := by ring

end
