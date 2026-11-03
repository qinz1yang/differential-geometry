module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set

namespace DifferentialGeometry.Analysis

theorem le_exp_mul_of_antitoneOn_exp_mul_div
    {C r k b : ℝ} (hk : 0 < k) (hkb : k < b) {m : ℝ → ℝ}
    (hanti : AntitoneOn
      (fun w : ℝ => Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w) (Icc k b))
    (hclosed : Real.exp (-C * k ^ 2 / r ^ 2 - 32 * k / r) * m k / k ≤ 2 * r) :
    ∀ w ∈ Icc k b,
      m w ≤ Real.exp (C * (w ^ 2 - k ^ 2) / r ^ 2 + 32 * (w - k) / r) *
        (w / k) * m k ∧
      m w ≤ 2 * r * w * Real.exp (C * w ^ 2 / r ^ 2 + 32 * w / r) := by
  classical
  intro w hw
  have hw0 : 0 < w := hk.trans_le hw.1
  have hh := hanti ⟨le_rfl, hkb.le⟩ hw hw.1
  constructor
  · change Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w ≤
      Real.exp (-C * k ^ 2 / r ^ 2 - 32 * k / r) * m k / k at hh
    have hmul := (div_le_div_iff₀ hw0 hk).mp hh
    have hexp : Real.exp (C * (w ^ 2 - k ^ 2) / r ^ 2 + 32 * (w - k) / r) *
        Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) =
        Real.exp (-C * k ^ 2 / r ^ 2 - 32 * k / r) := by
      rw [← Real.exp_add]
      congr 1
      ring
    apply le_of_mul_le_mul_right ?_
      (mul_pos (Real.exp_pos (-C * w ^ 2 / r ^ 2 - 32 * w / r)) hk)
    calc
      m w * (Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * k) =
          (Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w) * k := by ring
      _ ≤ (Real.exp (-C * k ^ 2 / r ^ 2 - 32 * k / r) * m k) * w := hmul
      _ = (Real.exp (C * (w ^ 2 - k ^ 2) / r ^ 2 + 32 * (w - k) / r) * (w / k) * m k) *
          (Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * k) := by
        rw [← hexp]
        field_simp [hk.ne']
  · have hbound : Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w / w ≤ 2 * r :=
      hh.trans hclosed
    have hscaled : Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) * m w ≤ 2 * r * w :=
      (div_le_iff₀ hw0).mp hbound
    have hcancel : Real.exp (C * w ^ 2 / r ^ 2 + 32 * w / r) *
        Real.exp (-C * w ^ 2 / r ^ 2 - 32 * w / r) = 1 := by
      rw [← Real.exp_add, show (C * w ^ 2 / r ^ 2 + 32 * w / r) +
        (-C * w ^ 2 / r ^ 2 - 32 * w / r) = 0 by ring, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_left hscaled
      (Real.exp_pos (C * w ^ 2 / r ^ 2 + 32 * w / r)).le
    have hm : m w ≤ Real.exp (C * w ^ 2 / r ^ 2 + 32 * w / r) * (2 * r * w) := by
      simpa only [← mul_assoc, hcancel, one_mul] using hmul
    simpa only [mul_comm] using hm

end DifferentialGeometry.Analysis
