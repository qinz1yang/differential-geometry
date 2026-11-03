module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.SuccPred
public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Ring.Basic
public import Batteries.Tactic.Lint.Frontend
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Nat.SuccPred
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Abs
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
public import Mathlib.Tactic.Ring.RingNF

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open scoped BigOperators

abbrev SlotArray (Idx : Type*) := (ℕ → Idx) → Real

abbrev ContractionMap (Idx : Type*) :=
  SlotArray Idx → SlotArray Idx → SlotArray Idx

variable {Idx : Type*}

def consSlot (a : Idx) (s : ℕ → Idx) : ℕ → Idx
  | 0 => a
  | (n + 1) => s n

def tailSlot (s : ℕ → Idx) : ℕ → Idx := fun n => s (n + 1)

@[simp] theorem consSlot_zero (a : Idx) (s : ℕ → Idx) : consSlot a s 0 = a := rfl

@[simp] theorem consSlot_succ (a : Idx) (s : ℕ → Idx) (n : ℕ) :
    consSlot a s (n + 1) = s n := rfl

@[simp] theorem tailSlot_apply (s : ℕ → Idx) (n : ℕ) : tailSlot s n = s (n + 1) := rfl

def slotIndexArray (a b c d : Idx) : ℕ → Idx
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def slotArrayOfComponents {r : ℕ} (X : (Fin r → Idx) → Real) : SlotArray Idx :=
  fun s => X (fun t => s (t : ℕ))

def componentSlotSeq {k : ℕ} (m : Fin (4 + k) → Idx) : ℕ → Idx :=
  fun n => if h : n < 4 + k then m ⟨n, h⟩ else m ⟨0, by omega⟩

theorem slotArrayOfComponents_componentSlotSeq {k : ℕ}
    (X : (Fin (4 + k) → Idx) → Real) (m : Fin (4 + k) → Idx) :
    slotArrayOfComponents X (componentSlotSeq m) = X m := by
  unfold slotArrayOfComponents componentSlotSeq
  congr 1
  funext t
  rw [dite_eq_left t.isLt, Fin.eta]

def firstSlotDerivativeLift (B : ContractionMap Idx) : ContractionMap Idx :=
  fun X Y s => B (fun m => X (consSlot (s 0) m)) Y (tailSlot s)

def secondSlotDerivativeLift (B : ContractionMap Idx) : ContractionMap Idx :=
  fun X Y s => B X (fun m => Y (consSlot (s 0) m)) (tailSlot s)

def curvatureSlotContraction [Fintype Idx] (q : ℕ) : ContractionMap Idx :=
  fun P Z s =>
    2 * ∑ r : Fin q, ∑ e : Idx, ∑ d : Idx,
      P (slotIndexArray (s 0) e d (s ((r : ℕ) + 1))) *
        Z (consSlot e (Function.update (tailSlot s) (r : ℕ) d))

def recursiveCurvatureContraction [Fintype Idx] (Q : ContractionMap Idx) :
    ℕ → ℕ → ContractionMap Idx
  | 0, 0 => Q
  | (i + 1), 0 => firstSlotDerivativeLift (recursiveCurvatureContraction Q i 0)
  | 0, (j + 1) =>
      fun X Y s =>
        secondSlotDerivativeLift (recursiveCurvatureContraction Q 0 j) X Y s +
          curvatureSlotContraction (4 + j) X Y s
  | (i + 1), (j + 1) =>
      fun X Y s =>
        firstSlotDerivativeLift (recursiveCurvatureContraction Q i (j + 1)) X Y s +
          secondSlotDerivativeLift (recursiveCurvatureContraction Q (i + 1) j) X Y s
  termination_by i j => i + j

theorem recursiveCurvatureContraction_zero_zero [Fintype Idx]
    (Q : ContractionMap Idx) :
    recursiveCurvatureContraction Q 0 0 = Q := by
  simp [recursiveCurvatureContraction]

theorem recursiveCurvatureContraction_succ_zero [Fintype Idx]
    (Q : ContractionMap Idx) (i : ℕ) :
    recursiveCurvatureContraction Q (i + 1) 0 =
      firstSlotDerivativeLift (recursiveCurvatureContraction Q i 0) := by
  simp [recursiveCurvatureContraction]

theorem recursiveCurvatureContraction_zero_succ [Fintype Idx]
    (Q : ContractionMap Idx) (j : ℕ) (X Y : SlotArray Idx) (s : ℕ → Idx) :
    recursiveCurvatureContraction Q 0 (j + 1) X Y s =
      secondSlotDerivativeLift (recursiveCurvatureContraction Q 0 j) X Y s +
        curvatureSlotContraction (4 + j) X Y s := by
  simp [recursiveCurvatureContraction]

theorem recursiveCurvatureContraction_succ_succ [Fintype Idx]
    (Q : ContractionMap Idx) (i j : ℕ) (X Y : SlotArray Idx) (s : ℕ → Idx) :
    recursiveCurvatureContraction Q (i + 1) (j + 1) X Y s =
      firstSlotDerivativeLift (recursiveCurvatureContraction Q i (j + 1)) X Y s +
        secondSlotDerivativeLift (recursiveCurvatureContraction Q (i + 1) j) X Y s := by
  simp [recursiveCurvatureContraction]

theorem recursiveCurvatureContraction_succ_left [Fintype Idx]
    (Q : ContractionMap Idx) (i j : ℕ) (X Y : SlotArray Idx) (s : ℕ → Idx) :
    recursiveCurvatureContraction Q (i + 1) j X Y s =
      firstSlotDerivativeLift (recursiveCurvatureContraction Q i j) X Y s +
        (if j = 0 then 0 else
          secondSlotDerivativeLift (recursiveCurvatureContraction Q (i + 1) (j - 1)) X Y s) := by
  cases j with
  | zero => rw [recursiveCurvatureContraction_succ_zero]; simp
  | succ j => rw [recursiveCurvatureContraction_succ_succ]; simp

theorem sum_recursiveCurvatureContraction_succ [Fintype Idx]
    (Q : ContractionMap Idx) (A : ℕ → SlotArray Idx) (k : ℕ) (s : ℕ → Idx) :
    (∑ i ∈ Finset.range (k + 1 + 1),
        recursiveCurvatureContraction Q i (k + 1 - i) (A i) (A (k + 1 - i)) s) =
      (∑ i ∈ Finset.range (k + 1),
          (firstSlotDerivativeLift (recursiveCurvatureContraction Q i (k - i))
              (A (i + 1)) (A (k - i)) s +
            secondSlotDerivativeLift (recursiveCurvatureContraction Q i (k - i))
              (A i) (A (k - i + 1)) s)) +
        curvatureSlotContraction (4 + k) (A 0) (A (k + 1)) s := by
  classical
  rw [Finset.sum_range_succ' (fun i =>
    recursiveCurvatureContraction Q i (k + 1 - i) (A i) (A (k + 1 - i)) s) (k + 1)]
  have hstep : ∀ i ∈ Finset.range (k + 1),
      recursiveCurvatureContraction Q (i + 1) (k + 1 - (i + 1))
          (A (i + 1)) (A (k + 1 - (i + 1))) s =
        firstSlotDerivativeLift (recursiveCurvatureContraction Q i (k - i))
            (A (i + 1)) (A (k - i)) s +
          (if k - i = 0 then (0 : Real) else
            secondSlotDerivativeLift (recursiveCurvatureContraction Q (i + 1) (k - i - 1))
              (A (i + 1)) (A (k - i)) s) := by
    intro i _
    have hsub : k + 1 - (i + 1) = k - i := by omega
    rw [hsub]
    exact recursiveCurvatureContraction_succ_left Q i (k - i) (A (i + 1)) (A (k - i)) s
  have hzeroterm :
      recursiveCurvatureContraction Q 0 (k + 1 - 0) (A 0) (A (k + 1 - 0)) s =
        secondSlotDerivativeLift (recursiveCurvatureContraction Q 0 k) (A 0) (A (k + 1)) s +
          curvatureSlotContraction (4 + k) (A 0) (A (k + 1)) s := by
    have hsub : k + 1 - 0 = k + 1 := by omega
    rw [hsub]
    exact recursiveCurvatureContraction_zero_succ Q k (A 0) (A (k + 1)) s
  rw [Finset.sum_congr rfl hstep, hzeroterm, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have hsecond :
      (∑ i ∈ Finset.range (k + 1),
          (if k - i = 0 then (0 : Real) else
            secondSlotDerivativeLift (recursiveCurvatureContraction Q (i + 1) (k - i - 1))
              (A (i + 1)) (A (k - i)) s)) +
        secondSlotDerivativeLift (recursiveCurvatureContraction Q 0 k) (A 0) (A (k + 1)) s =
      ∑ i ∈ Finset.range (k + 1),
        secondSlotDerivativeLift (recursiveCurvatureContraction Q i (k - i))
          (A i) (A (k - i + 1)) s := by
    rw [Finset.sum_range_succ' (fun i =>
      secondSlotDerivativeLift (recursiveCurvatureContraction Q i (k - i))
        (A i) (A (k - i + 1)) s) k]
    rw [Finset.sum_range_succ (fun i =>
      (if k - i = 0 then (0 : Real) else
        secondSlotDerivativeLift (recursiveCurvatureContraction Q (i + 1) (k - i - 1))
          (A (i + 1)) (A (k - i)) s)) k]
    have hlast : k - k = 0 := by omega
    rw [ite_eq_left hlast]
    have hterm : ∀ i ∈ Finset.range k,
        (if k - i = 0 then (0 : Real) else
          secondSlotDerivativeLift (recursiveCurvatureContraction Q (i + 1) (k - i - 1))
            (A (i + 1)) (A (k - i)) s) =
          secondSlotDerivativeLift (recursiveCurvatureContraction Q (i + 1) (k - (i + 1)))
            (A (i + 1)) (A (k - (i + 1) + 1)) s := by
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 : k - i ≠ 0 := by omega
      have h2 : k - i - 1 = k - (i + 1) := by omega
      have h3 : k - i = k - (i + 1) + 1 := by omega
      rw [ite_eq_right h1, h2, h3]
    rw [Finset.sum_congr rfl hterm]
    have h4 : k - 0 = k := by omega
    rw [h4]
    ring
  linarith [hsecond]

def contractionBoundedBy (B : ContractionMap Idx) (c : Real) : Prop :=
  ∀ (X Y : SlotArray Idx) (p r : Real),
    (∀ s : ℕ → Idx, |X s| ≤ p) → (∀ s : ℕ → Idx, |Y s| ≤ r) →
      ∀ s : ℕ → Idx, |B X Y s| ≤ c * (p * r)

theorem contractionBoundedBy_firstSlotDerivativeLift
    {B : ContractionMap Idx} {c : Real} (h : contractionBoundedBy B c) :
    contractionBoundedBy (firstSlotDerivativeLift B) c := by
  intro X Y p r hX hY s
  exact h (fun m => X (consSlot (s 0) m)) Y p r (fun _ => hX _) hY (tailSlot s)

theorem contractionBoundedBy_secondSlotDerivativeLift
    {B : ContractionMap Idx} {c : Real} (h : contractionBoundedBy B c) :
    contractionBoundedBy (secondSlotDerivativeLift B) c := by
  intro X Y p r hX hY s
  exact h X (fun m => Y (consSlot (s 0) m)) p r hX (fun _ => hY _) (tailSlot s)

theorem contractionBoundedBy_of_add {B B₁ B₂ : ContractionMap Idx} {c₁ c₂ : Real}
    (hB : ∀ X Y s, B X Y s = B₁ X Y s + B₂ X Y s)
    (h₁ : contractionBoundedBy B₁ c₁) (h₂ : contractionBoundedBy B₂ c₂) :
    contractionBoundedBy B (c₁ + c₂) := by
  intro X Y p r hX hY s
  rw [hB]
  calc |B₁ X Y s + B₂ X Y s| ≤ |B₁ X Y s| + |B₂ X Y s| := abs_add_le _ _
    _ ≤ c₁ * (p * r) + c₂ * (p * r) :=
      add_le_add (h₁ X Y p r hX hY s) (h₂ X Y p r hX hY s)
    _ = (c₁ + c₂) * (p * r) := by ring

theorem contractionBoundedBy_curvatureSlotContraction [Fintype Idx] (q : ℕ) :
    contractionBoundedBy (Idx := Idx) (curvatureSlotContraction q)
      (2 * (q : Real) * (Fintype.card Idx : Real) ^ 2) := by
  classical
  intro X Y p r hX hY s
  have hp : (0 : Real) ≤ p := le_trans (abs_nonneg _) (hX s)
  have hterm : ∀ t : Fin q,
      |∑ e : Idx, ∑ d : Idx,
          X (slotIndexArray (s 0) e d (s ((t : ℕ) + 1))) *
            Y (consSlot e (Function.update (tailSlot s) (t : ℕ) d))| ≤
        (Fintype.card Idx : Real) ^ 2 * (p * r) := by
    intro t
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum
      (g := fun _ : Idx => (Fintype.card Idx : Real) * (p * r)) fun e _ => ?_) ?_
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum (g := fun _ : Idx => p * r) fun d _ => ?_) ?_
      · rw [abs_mul]
        exact mul_le_mul (hX _) (hY _) (abs_nonneg _) hp
      · exact le_of_eq (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    · refine le_of_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
  unfold curvatureSlotContraction
  set S : Real := ∑ t : Fin q, ∑ e : Idx, ∑ d : Idx,
      X (slotIndexArray (s 0) e d (s ((t : ℕ) + 1))) *
        Y (consSlot e (Function.update (tailSlot s) (t : ℕ) d)) with hS
  have hsum : |S| ≤ (q : Real) * ((Fintype.card Idx : Real) ^ 2 * (p * r)) := by
    rw [hS]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum
      (g := fun _ : Fin q => (Fintype.card Idx : Real) ^ 2 * (p * r)) fun t _ => hterm t) ?_
    exact le_of_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [abs_mul]
  have habs2 : |(2 : Real)| = 2 := by norm_num
  rw [habs2]
  calc
    2 * |S| ≤ 2 * ((q : Real) * ((Fintype.card Idx : Real) ^ 2 * (p * r))) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = (2 * (q : Real) * (Fintype.card Idx : Real) ^ 2) * (p * r) := by ring

def contractionBoundConstant (κ : Real) : ℕ → ℕ → Real
  | 0, 0 => 8 * κ
  | (i + 1), 0 => contractionBoundConstant κ i 0
  | 0, (j + 1) => contractionBoundConstant κ 0 j + 2 * ((4 + j : ℕ) : Real) * κ
  | (i + 1), (j + 1) =>
      contractionBoundConstant κ i (j + 1) + contractionBoundConstant κ (i + 1) j
  termination_by i j => i + j

theorem contractionBoundConstant_zero_zero (κ : Real) :
    contractionBoundConstant κ 0 0 = 8 * κ := by
  simp [contractionBoundConstant]

theorem contractionBoundConstant_succ_zero (κ : Real) (i : ℕ) :
    contractionBoundConstant κ (i + 1) 0 = contractionBoundConstant κ i 0 := by
  simp [contractionBoundConstant]

theorem contractionBoundConstant_zero_succ (κ : Real) (j : ℕ) :
    contractionBoundConstant κ 0 (j + 1) =
      contractionBoundConstant κ 0 j + 2 * ((4 + j : ℕ) : Real) * κ := by
  simp [contractionBoundConstant]

theorem contractionBoundConstant_succ_succ (κ : Real) (i j : ℕ) :
    contractionBoundConstant κ (i + 1) (j + 1) =
      contractionBoundConstant κ i (j + 1) + contractionBoundConstant κ (i + 1) j := by
  simp [contractionBoundConstant]

theorem contractionBoundedBy_recursiveCurvatureContraction [Fintype Idx]
    (Q : ContractionMap Idx) (κ : Real)
    (hQ : contractionBoundedBy Q (8 * κ))
    (hC : ∀ q : ℕ,
      contractionBoundedBy (Idx := Idx) (curvatureSlotContraction q) (2 * (q : Real) * κ))
    (i j : ℕ) :
    contractionBoundedBy (recursiveCurvatureContraction Q i j)
      (contractionBoundConstant κ i j) := by
  induction i generalizing j with
  | zero =>
      induction j with
      | zero =>
          rw [recursiveCurvatureContraction_zero_zero, contractionBoundConstant_zero_zero]
          exact hQ
      | succ j ihj =>
          rw [contractionBoundConstant_zero_succ]
          refine contractionBoundedBy_of_add
            (recursiveCurvatureContraction_zero_succ Q j)
            (contractionBoundedBy_secondSlotDerivativeLift ihj) ?_
          exact hC (4 + j)
  | succ i ihi =>
      induction j with
      | zero =>
          rw [recursiveCurvatureContraction_succ_zero, contractionBoundConstant_succ_zero]
          exact contractionBoundedBy_firstSlotDerivativeLift (ihi 0)
      | succ j ihj =>
          rw [contractionBoundConstant_succ_succ]
          exact contractionBoundedBy_of_add
            (recursiveCurvatureContraction_succ_succ Q i j)
            (contractionBoundedBy_firstSlotDerivativeLift (ihi (j + 1)))
            (contractionBoundedBy_secondSlotDerivativeLift ihj)


end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.RicciFlow

theorem abs_sum_recursiveContraction_le {ι : Type*} [Fintype ι]
    (Q : ContractionMap ι) (κ : Real)
    (hQ : contractionBoundedBy Q (8 * κ))
    (hC : ∀ q : ℕ,
      contractionBoundedBy (Idx := ι) (curvatureSlotContraction q) (2 * (q : Real) * κ))
    (A : ℕ → SlotArray ι) (b : ℕ → Real)
    (hA : ∀ (i : ℕ) (s : ℕ → ι), |A i s| ≤ b i) (k : ℕ) (s : ℕ → ι) :
    |∑ i ∈ Finset.range (k + 1),
        recursiveCurvatureContraction Q i (k - i) (A i) (A (k - i)) s| ≤
      ∑ i ∈ Finset.range (k + 1),
        contractionBoundConstant κ i (k - i) * (b i * b (k - i)) := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
  exact contractionBoundedBy_recursiveCurvatureContraction Q κ hQ hC i (k - i)
    (A i) (A (k - i)) (b i) (b (k - i)) (hA i) (hA (k - i)) s

theorem sum_recursiveContractionBound_succ (κ : Real) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1 + 1), contractionBoundConstant κ i (k + 1 - i)) =
      2 * (∑ i ∈ Finset.range (k + 1), contractionBoundConstant κ i (k - i)) +
        2 * ((4 + k : ℕ) : Real) * κ := by
  classical
  rw [Finset.sum_range_succ' (fun i => contractionBoundConstant κ i (k + 1 - i)) (k + 1)]
  have hstep : ∀ i ∈ Finset.range (k + 1),
      contractionBoundConstant κ (i + 1) (k + 1 - (i + 1)) =
        contractionBoundConstant κ i (k - i) +
          (if k - i = 0 then (0 : Real) else contractionBoundConstant κ (i + 1) (k - i - 1)) := by
    intro i _
    have hsub : k + 1 - (i + 1) = k - i := by omega
    rw [hsub]
    cases hk : k - i with
    | zero => simp [contractionBoundConstant_succ_zero]
    | succ n => simp [contractionBoundConstant_succ_succ]
  have hzeroterm :
      contractionBoundConstant κ 0 (k + 1 - 0) =
        contractionBoundConstant κ 0 k + 2 * ((4 + k : ℕ) : Real) * κ := by
    have hsub : k + 1 - 0 = k + 1 := by omega
    rw [hsub, contractionBoundConstant_zero_succ]
  rw [Finset.sum_congr rfl hstep, hzeroterm, Finset.sum_add_distrib]
  have hsecond :
      (∑ i ∈ Finset.range (k + 1),
          (if k - i = 0 then (0 : Real) else
            contractionBoundConstant κ (i + 1) (k - i - 1))) +
          contractionBoundConstant κ 0 k =
        ∑ i ∈ Finset.range (k + 1), contractionBoundConstant κ i (k - i) := by
    rw [Finset.sum_range_succ' (fun i => contractionBoundConstant κ i (k - i)) k]
    rw [Finset.sum_range_succ (fun i =>
      (if k - i = 0 then (0 : Real) else
        contractionBoundConstant κ (i + 1) (k - i - 1))) k]
    have hlast : k - k = 0 := by omega
    rw [ite_eq_left hlast]
    have hterm : ∀ i ∈ Finset.range k,
        (if k - i = 0 then (0 : Real) else
          contractionBoundConstant κ (i + 1) (k - i - 1)) =
          contractionBoundConstant κ (i + 1) (k - (i + 1)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have h1 : k - i ≠ 0 := by omega
      have h2 : k - i - 1 = k - (i + 1) := by omega
      rw [ite_eq_right h1, h2]
    rw [Finset.sum_congr rfl hterm]
    have h4 : k - 0 = k := by omega
    rw [h4]
    ring
  linarith [hsecond]

theorem sum_recursiveContractionBound_eq (κ : Real) (k : ℕ) :
    (∑ i ∈ Finset.range (k + 1), contractionBoundConstant κ i (k - i)) =
      (18 * 2 ^ k - 2 * (k : Real) - 10) * κ := by
  induction k with
  | zero =>
      rw [Finset.sum_range_one]
      have h0 : (0 : ℕ) - 0 = 0 := by omega
      rw [h0, contractionBoundConstant_zero_zero]
      norm_num
  | succ k ih =>
      rw [sum_recursiveContractionBound_succ, ih]
      push_cast
      ring

end DifferentialGeometry.Analysis.Parabolic
