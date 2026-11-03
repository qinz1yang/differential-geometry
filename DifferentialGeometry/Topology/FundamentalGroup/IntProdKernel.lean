module

public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.Topology

theorem exists_ne_zero_of_addMonoidHom_fin_int {n : ℕ} (hn : 2 ≤ n)
    (f : (Fin n → ℤ) →+ ℤ) : ∃ x, x ≠ 0 ∧ f x = 0 := by
  let i : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
  let j : Fin n := ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩
  have hij : i ≠ j := by
    intro h
    have h' := congrArg Fin.val h
    simp [i, j] at h'
  let u : Fin n → ℤ := Pi.single i 1
  let v : Fin n → ℤ := Pi.single j 1
  by_cases hu : f u = 0
  · refine ⟨u, ?_, hu⟩
    intro h
    have h' : u i = 0 := congrFun h i
    simp [u] at h'
  by_cases hv : f v = 0
  · refine ⟨v, ?_, hv⟩
    intro h
    have h' : v j = 0 := congrFun h j
    simp [v] at h'
  · let x : Fin n → ℤ := f v • u - f u • v
    have hx : x i = f v := by
      change (f v • u - f u • v) i = f v
      simp only [Pi.sub_apply, Pi.smul_apply, u, v, Pi.single_eq_same]
      rw [Pi.single_eq_of_ne' (M := fun _ => ℤ) (i := j) (i' := i) hij.symm]
      ring
    refine ⟨x, ?_, ?_⟩
    · intro h
      have h' : x i = 0 := congrFun h i
      rw [hx] at h'
      exact hv h'
    · calc
        f x = f (f v • u) - f (f u • v) := by simp [x, map_sub]
        _ = f v • f u - f u • f v := by rw [map_zsmul, map_zsmul]
        _ = 0 := by ring

end DifferentialGeometry.Topology
