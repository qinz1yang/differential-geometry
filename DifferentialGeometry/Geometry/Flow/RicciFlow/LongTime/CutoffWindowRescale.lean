module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.AdapterAgeObject
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Basic.Real.Star
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.CutoffParameters

theorem neckRadius_window_rescale_iff {q : CutoffParameters}
    {c : ℝ} (hc : 0 < c) {a b r : ℝ} :
    (∀ w : ℝ, a / c ≤ w → w ≤ b / c →
      (q.rescale c hc).neckRadius w ≤ r / Real.sqrt c) ↔
    (∀ s : ℝ, a ≤ s → s ≤ b → q.neckRadius s ≤ r) := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  constructor
  · intro h s has hsb
    have hbound := h (s / c) ((div_le_div_iff_of_pos_right hc).mpr has)
      ((div_le_div_iff_of_pos_right hc).mpr hsb)
    rw [(q.rescale_eval c hc s).2.1] at hbound
    exact (div_le_div_iff_of_pos_right hs).mp hbound
  · intro h w haw hwb
    have haw' : a ≤ c * w := by
      simpa only [mul_comm] using (div_le_iff₀ hc).mp haw
    have hwb' : c * w ≤ b := by
      simpa only [mul_comm] using (le_div_iff₀ hc).mp hwb
    exact (div_le_div_iff_of_pos_right hs).mpr (h (c * w) haw' hwb')

theorem seedScale_half_window_rescale_iff {q : CutoffParameters}
    {c : ℝ} (hc : 0 < c) {t r : ℝ} :
    (∀ w : ℝ, t / c - (r / Real.sqrt c) ^ 2 / 2 ≤ w → w ≤ t / c →
      (q.rescale c hc).neckRadius w ≤ r / Real.sqrt c) ↔
    (∀ s : ℝ, t - r ^ 2 / 2 ≤ s → s ≤ t → q.neckRadius s ≤ r) := by
  have hleft : t / c - (r / Real.sqrt c) ^ 2 / 2 = (t - r ^ 2 / 2) / c := by
    rw [div_pow, Real.sq_sqrt hc.le]
    ring
  rw [hleft]
  exact neckRadius_window_rescale_iff hc

theorem seedScale_half_window_uniform_bound_iff_at_window_start {q : CutoffParameters}
    (hanti : AntitoneOn q.neckRadius (Ici 0)) {t r : ℝ}
    (hleft : 0 ≤ t - r ^ 2 / 2) :
    (∀ s : ℝ, t - r ^ 2 / 2 ≤ s → s ≤ t → q.neckRadius s ≤ r) ↔
    q.neckRadius (t - r ^ 2 / 2) ≤ r := by
  constructor
  · intro h
    exact h _ le_rfl (by nlinarith [sq_nonneg r])
  · intro h s hlow _hup
    exact (hanti hleft (hleft.trans hlow) hlow).trans h

end DifferentialGeometry.RicciFlow.Surgery.Topology.CutoffParameters
