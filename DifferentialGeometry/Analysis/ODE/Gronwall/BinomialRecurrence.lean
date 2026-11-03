module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith.Frontend
public import Batteries.Tactic.Lint.Frontend
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Data.Nat.Basic
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace ODE

def binomialRecurrenceBound (C0 KR K : Real) (m : Nat) : Real :=
  (Nat.strongRec (motive := fun _ => Real) fun n C =>
    C0 * (KR + ∑ c : Fin n, (n.choose c : Real) *
      (C c c.isLt * (1 + K)) * K)) m

theorem binomialRecurrenceBound_eq (C0 KR K : Real) (m : Nat) :
    binomialRecurrenceBound C0 KR K m =
      C0 * (KR + ∑ c ∈ Finset.range m, (m.choose c : Real) *
        (binomialRecurrenceBound C0 KR K c * (1 + K)) * K) := by
  rw [binomialRecurrenceBound, Nat.strongRec_eq,
    ← Fin.sum_univ_eq_sum_range]
  rfl

theorem le_binomialRecurrenceBound_of_binomial_bound (a b : Nat → Real)
    (C0 KR K : Real) (m : Nat) (ha : ∀ n, 0 ≤ a n)
    (hb : ∀ n, 0 ≤ b n) (hK : 0 ≤ K) (hKR : 0 ≤ KR) (hC0 : 0 ≤ C0)
    (hbm : ∀ n, 1 ≤ n → n ≤ m → b n ≤ K)
    (hrec : ∀ n, n ≤ m → a n ≤ C0 * (KR * b (n + 1) +
      ∑ c ∈ Finset.range n, (n.choose c : Real) * a c * b (n - c))) :
    a m ≤ binomialRecurrenceBound C0 KR K m * (1 + b (m + 1)) := by
  let C : Nat → Real := binomialRecurrenceBound C0 KR K
  have hCeq (n : Nat) : C n = C0 * (KR + ∑ c ∈ Finset.range n,
      (n.choose c : Real) * (C c * (1 + K)) * K) :=
    binomialRecurrenceBound_eq C0 KR K n
  have hC0' (n : Nat) : 0 ≤ C n := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        rw [hCeq]
        exact mul_nonneg hC0 (add_nonneg hKR (Finset.sum_nonneg fun c hc =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (ih c (Finset.mem_range.mp hc)) (by linarith))) hK))
  have hOneK : 0 ≤ 1 + K := add_nonneg zero_le_one hK
  have hbound : ∀ n, n ≤ m → a n ≤ C n * (1 + b (n + 1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        intro hn
        let S : Real := ∑ c ∈ Finset.range n,
          (n.choose c : Real) * (C c * (1 + K)) * K
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun c _ =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (hC0' c) hOneK)) hK
        have hsum : (∑ c ∈ Finset.range n,
            (n.choose c : Real) * a c * b (n - c)) ≤ S := by
          refine Finset.sum_le_sum fun c hc => ?_
          have hcn : c < n := Finset.mem_range.mp hc
          have hcm : c ≤ m := (Nat.le_of_lt hcn).trans hn
          have hAc : a c ≤ C c * (1 + K) :=
            (ih c hcn hcm).trans
              (mul_le_mul_of_nonneg_left
                (add_le_add le_rfl
                  (hbm (c + 1) (Nat.succ_le_succ (Nat.zero_le c))
                    ((Nat.succ_le_of_lt hcn).trans hn))) (hC0' c))
          have hbc : b (n - c) ≤ K :=
            hbm (n - c) (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hcn))
              ((Nat.sub_le n c).trans hn)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hAc (Nat.cast_nonneg _)) hbc
            (hb (n - c))
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC0' c) hOneK))
        have hbr : KR * b (n + 1) +
            (∑ c ∈ Finset.range n, (n.choose c : Real) * a c * b (n - c)) ≤
            (KR + S) * (1 + b (n + 1)) := by
          nlinarith only [hKR, hsum, mul_nonneg hS0 (hb (n + 1)),
            mul_nonneg hKR (hb (n + 1))]
        calc a n
            ≤ C0 * (KR * b (n + 1) +
                ∑ c ∈ Finset.range n, (n.choose c : Real) * a c * b (n - c)) :=
              hrec n hn
          _ ≤ C0 * ((KR + S) * (1 + b (n + 1))) :=
              mul_le_mul_of_nonneg_left hbr hC0
          _ = C n * (1 + b (n + 1)) := by
              rw [show C n = C0 * (KR + S) from hCeq n]
              ring
  exact (fun _ : 0 ≤ a m => hbound m le_rfl) (ha m)

end ODE
end Analysis
end DifferentialGeometry
