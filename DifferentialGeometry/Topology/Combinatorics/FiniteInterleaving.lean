module

public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.SuccPred

@[expose] public section

namespace DifferentialGeometry

theorem exists_strictMono_fin_interleaving {N : ℕ} {a b v : ℝ} {c d : Fin N → ℝ}
    (hab : a < b) (hbv : b < v) (hac : ∀ k, a < c k) (hcd : ∀ k, c k < d k)
    (hsep : ∀ k l, k < l → d k < c l) (hdb : ∀ k, d k < b) :
    ∃ s : Fin (2 * N + 3) → ℝ,
      StrictMono s ∧ s 0 = a ∧ s (Fin.last (2 * N + 2)) = v ∧
      s ⟨2 * N + 1, by omega⟩ = b ∧
      (∀ k : Fin N,
        s ⟨2 * k.val + 1, by omega⟩ = c k ∧
        s ⟨2 * k.val + 2, by omega⟩ = d k) := by
  let s (i : Fin (2 * N + 3)) : ℝ :=
    if hzero : i.val = 0 then a else
    if hmid : i.val < 2 * N + 1 then
      if hodd : i.val % 2 = 1 then c ⟨i.val / 2, by omega⟩
      else d ⟨i.val / 2 - 1, by omega⟩
    else if i.val = 2 * N + 1 then b else v
  have hs0 : s 0 = a := by simp [s]
  have hsv : s (Fin.last (2 * N + 2)) = v := by
    simp only [s, Fin.val_last, dite_eq_right (by omega : 2 * N + 2 ≠ 0),
      dite_eq_right (by omega : ¬2 * N + 2 < 2 * N + 1),
      ite_eq_right (by omega : 2 * N + 2 ≠ 2 * N + 1)]
  have hsb : s ⟨2 * N + 1, by omega⟩ = b := by
    simp [s]
  have hsc (k : Fin N) : s ⟨2 * k.val + 1, by omega⟩ = c k := by
    have hk := k.isLt
    simp only [s, dite_eq_right (by omega : 2 * k.val + 1 ≠ 0),
      dite_eq_left (by omega : 2 * k.val + 1 < 2 * N + 1),
      dite_eq_left (by omega : (2 * k.val + 1) % 2 = 1)]
    congr 1
    apply Fin.ext
    dsimp only
    omega
  have hsd (k : Fin N) : s ⟨2 * k.val + 2, by omega⟩ = d k := by
    have hk := k.isLt
    simp only [s, dite_eq_right (by omega : 2 * k.val + 2 ≠ 0),
      dite_eq_left (by omega : 2 * k.val + 2 < 2 * N + 1),
      dite_eq_right (by omega : ¬(2 * k.val + 2) % 2 = 1)]
    congr 1
    apply Fin.ext
    dsimp only
    omega
  refine ⟨s, ?_, hs0, hsv, hsb, fun k => ⟨hsc k, hsd k⟩⟩
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  have hi := i.isLt
  by_cases hi0 : i.val = 0
  · have hzero : i.castSucc = 0 := Fin.ext hi0
    rw [hzero, hs0]
    by_cases hN : N = 0
    · have his : i.succ = ⟨2 * N + 1, by omega⟩ := Fin.ext (by simp only [Fin.val_succ]; omega)
      rw [his, hsb]
      exact hab
    · let k : Fin N := ⟨0, by omega⟩
      have his : i.succ = ⟨2 * k.val + 1, by omega⟩ :=
        Fin.ext (by simp only [Fin.val_succ]; dsimp only [k]; omega)
      rw [his, hsc]
      exact hac k
  · by_cases hilast : i.val = 2 * N + 1
    · have hic : i.castSucc = ⟨2 * N + 1, by omega⟩ := Fin.ext hilast
      have his : i.succ = Fin.last (2 * N + 2) := by
        apply Fin.ext
        have hstep := congrArg (fun n => n + 1) hilast
        simpa only [Fin.val_succ, Fin.val_last] using hstep
      rw [hic, his, hsb, hsv]
      exact hbv
    · have himid : i.val < 2 * N + 1 := by omega
      by_cases hodd : i.val % 2 = 1
      · let k : Fin N := ⟨i.val / 2, by omega⟩
        have hic : i.castSucc = ⟨2 * k.val + 1, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_castSucc]; dsimp only [k]; omega)
        have his : i.succ = ⟨2 * k.val + 2, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; dsimp only [k]; omega)
        rw [hic, his, hsc, hsd]
        exact hcd k
      · let k : Fin N := ⟨i.val / 2 - 1, by omega⟩
        have hic : i.castSucc = ⟨2 * k.val + 2, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_castSucc]; dsimp only [k]; omega)
        rw [hic, hsd]
        by_cases hk : k.val + 1 < N
        · let l : Fin N := ⟨k.val + 1, hk⟩
          have his : i.succ = ⟨2 * l.val + 1, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; dsimp only [k, l]; omega)
          rw [his, hsc]
          exact hsep k l (by change k.val < k.val + 1; omega)
        · have his : i.succ = ⟨2 * N + 1, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_succ]; dsimp only [k] at hk; omega)
          rw [his, hsb]
          exact hdb k

end DifferentialGeometry
