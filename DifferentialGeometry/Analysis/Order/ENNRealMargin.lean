module

public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Analysis.Order

open scoped ENNReal

theorem forall_of_forall_two_mul_scale {dO dp dw dσ : ℝ≥0∞} {Lp Dd Ls s : ℝ}
    (hLp : 0 ≤ Lp) (hDd : 0 ≤ Dd) (hs : 0 ≤ s) (hgap : Lp + Dd ≤ Ls)
    (htri : dO ≤ dp + dw) (hp : dp ≤ dσ + ENNReal.ofReal (Lp / s))
    (hw : dw ≤ ENNReal.ofReal (Dd / s)) :
    dO ≤ dσ + ENNReal.ofReal (Ls / s) := by
  calc dO ≤ dp + dw := htri
    _ ≤ (dσ + ENNReal.ofReal (Lp / s)) + ENNReal.ofReal (Dd / s) := add_le_add hp hw
    _ = dσ + ENNReal.ofReal (Lp / s + Dd / s) := by
        rw [add_assoc, ENNReal.ofReal_add (div_nonneg hLp hs) (div_nonneg hDd hs)]
    _ ≤ dσ + ENNReal.ofReal (Ls / s) := by
        refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
        rw [← add_div]
        exact div_le_div_of_nonneg_right hgap hs

theorem ofReal_mul_lt_of_scale {n ρ r' r₁ : ℝ} {c : ℝ≥0∞}
    (hst : ENNReal.ofReal (2 * n * r₁) < c) (hanti : r' ≤ r₁) (hρ : ρ < 2 * r') (hn : 0 < n) :
    ENNReal.ofReal (n * ρ) < c := by
  refine (ENNReal.ofReal_le_ofReal ?_).trans_lt hst
  nlinarith

theorem chain_telescope (v w : ℕ → ℝ≥0∞) (hw0 : ∀ i, w i ≠ 0) (hwt : ∀ i, w i ≠ ⊤)
    (h : ∀ i, v (i + 1) * w i ≤ v i * w (i + 1)) (n : ℕ) :
    v n * w 0 ≤ v 0 * w n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h1 : v (n + 1) * w 0 * w n ≤ v 0 * w (n + 1) * w n := by
      calc v (n + 1) * w 0 * w n = (v (n + 1) * w n) * w 0 := by ring
        _ ≤ (v n * w (n + 1)) * w 0 := mul_le_mul_left (h n) _
        _ = (v n * w 0) * w (n + 1) := by ring
        _ ≤ (v 0 * w n) * w (n + 1) := by gcongr
        _ = v 0 * w (n + 1) * w n := by ring
    exact (ENNReal.mul_le_mul_iff_left (hw0 n) (hwt n)).mp h1

end DifferentialGeometry.Analysis.Order
