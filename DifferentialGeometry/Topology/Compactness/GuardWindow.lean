module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

set_option autoImplicit false

open Set

namespace DifferentialGeometry

theorem exists_guard_window_of_compact {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {R : X → ℝ} (hR : Continuous R) {q Ct T c : ℝ} (hCt : 0 ≤ Ct) (hc : c < T) :
    ∃ c' : ℝ, c ≤ c' ∧ c' < T ∧
      ∀ x t, c' ≤ t → t ≤ T → 2 * Ct * max (R x) q * (T - t) ≤ 1 := by
  obtain ⟨Mb, hMb⟩ := isCompact_univ.bddAbove_image hR.continuousOn
  have hRle : ∀ x, R x ≤ Mb := fun x => hMb ⟨x, mem_univ x, rfl⟩
  have hMc : 0 < |Mb| + |q| + 1 :=
    add_pos_of_nonneg_of_pos (add_nonneg (abs_nonneg Mb) (abs_nonneg q)) zero_lt_one
  have hCt' : 0 < Ct + 1 := add_pos_of_nonneg_of_pos hCt zero_lt_one
  have hden : 0 < 2 * (Ct + 1) * (|Mb| + |q| + 1) :=
    mul_pos (mul_pos zero_lt_two hCt') hMc
  obtain ⟨τ, hτ, hb⟩ : ∃ τ : ℝ, 0 < τ ∧ Ct * (|Mb| + |q| + 1) * τ ≤ 1 / 2 := by
    refine ⟨1 / (2 * (Ct + 1) * (|Mb| + |q| + 1)), one_div_pos.mpr hden, ?_⟩
    rw [mul_one_div, div_le_iff₀ hden]
    calc
      Ct * (|Mb| + |q| + 1) ≤ (Ct + 1) * (|Mb| + |q| + 1) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hMc.le
      _ = 1 / 2 * (2 * (Ct + 1) * (|Mb| + |q| + 1)) := by ring
  refine ⟨max c (T - τ), le_max_left _ _, max_lt hc (sub_lt_self T hτ), ?_⟩
  intro x t hct htT
  have hxm : max (R x) q ≤ |Mb| + |q| + 1 := by
    apply max_le
    · calc
        R x ≤ Mb := hRle x
        _ ≤ |Mb| := le_abs_self Mb
        _ ≤ |Mb| + |q| := le_add_of_nonneg_right (abs_nonneg q)
        _ ≤ |Mb| + |q| + 1 := le_add_of_nonneg_right zero_le_one
    · calc
        q ≤ |q| := le_abs_self q
        _ ≤ |Mb| + |q| := le_add_of_nonneg_left (abs_nonneg Mb)
        _ ≤ |Mb| + |q| + 1 := le_add_of_nonneg_right zero_le_one
  have hd0 : 0 ≤ T - t := sub_nonneg.mpr htT
  have hdτ : T - t ≤ τ := by
    have : T - τ ≤ t := (le_max_right c (T - τ)).trans hct
    linarith
  have hmul : max (R x) q * (T - t) ≤ (|Mb| + |q| + 1) * τ :=
    mul_le_mul hxm hdτ hd0 hMc.le
  have h2 : 2 * Ct * max (R x) q * (T - t) ≤
      2 * Ct * (|Mb| + |q| + 1) * τ := by
    calc
      2 * Ct * max (R x) q * (T - t) =
          2 * Ct * (max (R x) q * (T - t)) := by ring
      _ ≤ 2 * Ct * ((|Mb| + |q| + 1) * τ) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 2 * Ct * (|Mb| + |q| + 1) * τ := by ring
  nlinarith [h2, hb]

end DifferentialGeometry
