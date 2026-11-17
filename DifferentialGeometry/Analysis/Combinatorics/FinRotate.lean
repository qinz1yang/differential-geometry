module

public import Mathlib.Data.Int.Star
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Fin

theorem fin_eq_of_int_eq {len : ℕ} {j k : Fin len} {m : ℤ}
    (h : ((j : ℕ) : ℤ) = (k : ℕ) + len * m) : j = k := by
  have hj := j.2
  have hk := k.2
  have hm : m = 0 := by
    by_contra hm0
    rcases lt_or_gt_of_ne hm0 with hlt | hgt
    · have : (len : ℤ) * m ≤ -len := by nlinarith
      omega
    · have : (len : ℤ) ≤ len * m := by nlinarith
      omega
  subst hm
  apply Fin.ext
  omega

theorem finRotate_eq_add_one {len : ℕ} (k : Fin len) :
    ∃ m : ℤ, (((finRotate len k : Fin len) : ℕ) : ℤ) = (k : ℕ) + 1 + len * m := by
  obtain ⟨n, rfl⟩ : ∃ n, len = n + 1 := ⟨len - 1, by have := k.2; omega⟩
  by_cases hk : k = Fin.last n
  · subst hk
    refine ⟨-1, ?_⟩
    rw [finRotate_last]
    simp
  · refine ⟨0, ?_⟩
    rw [coe_finRotate_of_ne_last hk]
    simp

theorem eq_finRotate_of_int_eq {len : ℕ} {j k : Fin len} {m : ℤ}
    (h : ((j : ℕ) : ℤ) = (k : ℕ) + 1 + len * m) : j = finRotate len k := by
  obtain ⟨m', hm'⟩ := finRotate_eq_add_one k
  apply fin_eq_of_int_eq (m := m - m')
  rw [h, hm']
  ring

end Fin
