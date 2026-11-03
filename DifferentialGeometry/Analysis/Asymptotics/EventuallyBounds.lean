module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology

namespace Filter

namespace Tendsto

theorem eventually_one_le_const_mul
    {a : ℝ} (ha : 0 < a) {f : ℕ → ℝ}
    (hf : Tendsto f atTop atTop) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ a * f n := by
  have h : ∀ᶠ n : ℕ in atTop, 1 / a ≤ f n := hf.eventually_ge_atTop (1 / a)
  filter_upwards [h] with n hn
  have hmul : a * (1 / a) ≤ a * f n := mul_le_mul_of_nonneg_left hn ha.le
  have ha' : a * (1 / a) = 1 := by field_simp
  linarith

end Tendsto

end Filter
