module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Ring
public import DifferentialGeometry.Analysis.Combinatorics.CompositionGrid
import all DifferentialGeometry.Analysis.Combinatorics.CompositionGrid

@[expose] public section

open scoped BigOperators

namespace DifferentialGeometry
namespace Combinatorics

open DifferentialGeometry.Combinatorics (consQ_injective consQ_mem)

local notation "general_consQ_injective" => consQ_injective

local notation "general_consQ_mem" => consQ_mem

noncomputable def antidiagonalTupleGrid (b : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (i + 1),
    ∑ e ∈ Finset.Nat.antidiagonalTuple n i, ∏ m : Fin n, b (e m)

lemma antidiagonalTupleGrid_nonneg (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (i : ℕ) :
    0 ≤ antidiagonalTupleGrid b i :=
  Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => hb _)))

lemma antidiagonalTupleGrid_zero (b : ℕ → ℝ) :
    antidiagonalTupleGrid b 0 = 1 := by
  rw [antidiagonalTupleGrid, Finset.sum_range_one,
    Finset.Nat.antidiagonalTuple_zero_zero, Finset.sum_singleton, Fin.prod_univ_zero]

private def consQ (q n : ℕ) (e : Fin n → ℕ) : Fin (n + 1) → ℕ := Fin.cons q e

private lemma consQ_injective (q n : ℕ) :
    Function.Injective (consQ q n) :=
  general_consQ_injective q n

private lemma consQ_mem (q k n : ℕ) (e : Fin n → ℕ)
    (he : e ∈ Finset.Nat.antidiagonalTuple n k) :
    consQ q n e ∈ Finset.Nat.antidiagonalTuple (n + 1) (k + q) :=
  general_consQ_mem q k n e he

lemma single_factor_mul_antidiagonalTupleGrid_le
    (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (k q : ℕ) (hq : 1 ≤ q) :
    b q * antidiagonalTupleGrid b k ≤ antidiagonalTupleGrid b (k + q) := by
  classical
  have hterm : ∀ n : ℕ,
      b q * (∑ e ∈ Finset.Nat.antidiagonalTuple n k, ∏ m : Fin n, b (e m)) ≤
        ∑ e' ∈ Finset.Nat.antidiagonalTuple (n + 1) (k + q), ∏ m : Fin (n + 1), b (e' m) := by
    intro n
    rw [Finset.mul_sum]
    have hcons : ∀ e ∈ Finset.Nat.antidiagonalTuple n k,
        b q * ∏ m : Fin n, b (e m) =
          ∏ m : Fin (n + 1), b (consQ q n e m) := by
      intro e _
      rw [consQ, Fin.prod_univ_succ, Fin.cons_zero]
      refine congrArg (fun t => b q * t) (Finset.prod_congr rfl (fun m _ => ?_))
      rw [Fin.cons_succ]
    rw [Finset.sum_congr rfl hcons]
    rw [← Finset.sum_image
      (f := fun e' : Fin (n + 1) → ℕ => ∏ m : Fin (n + 1), b (e' m))
      (g := consQ q n)
      ((consQ_injective q n).injOn)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_
      (fun e' _ _ => Finset.prod_nonneg (fun _ _ => hb _))
    intro e' he'
    rw [Finset.mem_image] at he'
    obtain ⟨e, he, rfl⟩ := he'
    exact consQ_mem q k n e he
  have hstep : b q * antidiagonalTupleGrid b k ≤
      ∑ n ∈ Finset.range (k + 1),
        ∑ e' ∈ Finset.Nat.antidiagonalTuple (n + 1) (k + q), ∏ m : Fin (n + 1), b (e' m) := by
    rw [antidiagonalTupleGrid, Finset.mul_sum]
    exact Finset.sum_le_sum (fun n _ => hterm n)
  refine hstep.trans ?_
  rw [antidiagonalTupleGrid]
  have hshift : ∑ n ∈ Finset.range (k + 1),
        ∑ e' ∈ Finset.Nat.antidiagonalTuple (n + 1) (k + q), ∏ m : Fin (n + 1), b (e' m) =
      ∑ N ∈ Finset.Ico 1 (k + 2),
        ∑ e' ∈ Finset.Nat.antidiagonalTuple N (k + q), ∏ m : Fin N, b (e' m) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by rw [show k + 2 - 1 = k + 1 from by omega]) (fun n _ => ?_)
    rw [show 1 + n = n + 1 from by omega]
  rw [hshift]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun N _ _ => Finset.sum_nonneg (fun e' _ => Finset.prod_nonneg (fun _ _ => hb _)))
  intro N hN
  rw [Finset.mem_Ico] at hN
  rw [Finset.mem_range]
  omega

noncomputable def antidiagonalTupleGridCoefficientSum (A : ℝ) (B : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (A, A)
  | (n + 1) => let p := Combinatorics.antidiagonalTupleGridCoefficientSum A B n; (B n * p.2, p.2 + B n * p.2)

lemma antidiagonalTupleGridCoefficientSum_snd_eq (A : ℝ) (B : ℕ → ℝ) :
    ∀ i, (antidiagonalTupleGridCoefficientSum A B i).2 = ∑ k ∈ Finset.range (i + 1), (antidiagonalTupleGridCoefficientSum A B k).1 := by
  intro i
  induction i with
  | zero => rw [Finset.sum_range_one]; rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    change (antidiagonalTupleGridCoefficientSum A B n).2 + B n * (antidiagonalTupleGridCoefficientSum A B n).2 =
      (antidiagonalTupleGridCoefficientSum A B n).2 + (antidiagonalTupleGridCoefficientSum A B (n + 1)).1
    rw [antidiagonalTupleGridCoefficientSum]

lemma antidiagonalTupleGridCoefficientSum_nonneg (A : ℝ) (B : ℕ → ℝ) (hA : 0 ≤ A) (hB : ∀ m, 0 ≤ B m) :
    ∀ i, 0 ≤ (antidiagonalTupleGridCoefficientSum A B i).1 ∧ 0 ≤ (antidiagonalTupleGridCoefficientSum A B i).2 := by
  intro i
  induction i with
  | zero => exact ⟨hA, hA⟩
  | succ n ih =>
    refine ⟨?_, ?_⟩ <;>
      · show 0 ≤ _
        rw [antidiagonalTupleGridCoefficientSum]
        first
        | exact mul_nonneg (hB n) ih.2
        | exact add_nonneg ih.2 (mul_nonneg (hB n) ih.2)

theorem antidiagonalTupleGrid_convolution_bound
    (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (a : ℕ → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m)
    (hbase : a 0 ≤ A)
    (hstep : ∀ m, a (m + 1) ≤
      B m * ∑ k ∈ Finset.range (m + 1), b ((m - k) + 1) * a k) :
    ∀ i, a i ≤ (antidiagonalTupleGridCoefficientSum A B i).1 * antidiagonalTupleGrid b i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 =>
      rw [antidiagonalTupleGrid_zero, mul_one]
      change a 0 ≤ (antidiagonalTupleGridCoefficientSum A B 0).1
      rw [antidiagonalTupleGridCoefficientSum]; exact hbase
    | (m + 1) =>
      refine (hstep m).trans ?_
      have hkey : ∀ k ∈ Finset.range (m + 1),
          b ((m - k) + 1) * a k ≤
            (antidiagonalTupleGridCoefficientSum A B k).1 * antidiagonalTupleGrid b (m + 1) := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hIH : a k ≤ (antidiagonalTupleGridCoefficientSum A B k).1 * antidiagonalTupleGrid b k := ih k (by omega)
        have hCk_nn : 0 ≤ (antidiagonalTupleGridCoefficientSum A B k).1 := (antidiagonalTupleGridCoefficientSum_nonneg A B hA hB k).1
        calc b ((m - k) + 1) * a k
            ≤ b ((m - k) + 1) * ((antidiagonalTupleGridCoefficientSum A B k).1 * antidiagonalTupleGrid b k) :=
              mul_le_mul_of_nonneg_left hIH (hb _)
          _ = (antidiagonalTupleGridCoefficientSum A B k).1 * (b ((m - k) + 1) * antidiagonalTupleGrid b k) := by ring
          _ ≤ (antidiagonalTupleGridCoefficientSum A B k).1 *
                antidiagonalTupleGrid b (k + ((m - k) + 1)) :=
              mul_le_mul_of_nonneg_left
                (single_factor_mul_antidiagonalTupleGrid_le b hb k ((m - k) + 1)
                  (by omega)) hCk_nn
          _ = (antidiagonalTupleGridCoefficientSum A B k).1 * antidiagonalTupleGrid b (m + 1) := by
              rw [show k + ((m - k) + 1) = m + 1 from by omega]
      calc B m * ∑ k ∈ Finset.range (m + 1), b ((m - k) + 1) * a k
          ≤ B m * ∑ k ∈ Finset.range (m + 1),
              (antidiagonalTupleGridCoefficientSum A B k).1 * antidiagonalTupleGrid b (m + 1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hkey) (hB m)
        _ = B m * ((∑ k ∈ Finset.range (m + 1), (antidiagonalTupleGridCoefficientSum A B k).1) *
              antidiagonalTupleGrid b (m + 1)) := by rw [← Finset.sum_mul]
        _ = (antidiagonalTupleGridCoefficientSum A B (m + 1)).1 * antidiagonalTupleGrid b (m + 1) := by
            rw [← antidiagonalTupleGridCoefficientSum_snd_eq A B m]
            show B m * ((antidiagonalTupleGridCoefficientSum A B m).2 * antidiagonalTupleGrid b (m + 1)) = _
            rw [antidiagonalTupleGridCoefficientSum]; ring

theorem antidiagonalTupleGrid_convolution_closure
    (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (a : ℕ → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m)
    (hbase : a 0 ≤ A)
    (hstep : ∀ m, a (m + 1) ≤
      B m * ∑ k ∈ Finset.range (m + 1), b ((m - k) + 1) * a k) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧ ∀ i, a i ≤ C i * antidiagonalTupleGrid b i :=
  ⟨fun i => (antidiagonalTupleGridCoefficientSum A B i).1, fun i => (antidiagonalTupleGridCoefficientSum_nonneg A B hA hB i).1,
    antidiagonalTupleGrid_convolution_bound b hb a A hA B hB hbase hstep⟩

noncomputable def antidiagonalTupleGridCount (i : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (i + 1), ((Finset.Nat.antidiagonalTuple n i).card : ℝ)

lemma antidiagonalTupleGridCount_nonneg (i : ℕ) : 0 ≤ antidiagonalTupleGridCount i :=
  Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

lemma prodTerm_le_antidiagonalTupleGrid (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j)
    (k n : ℕ) (hn : n < k + 1) (e : Fin n → ℕ)
    (he : e ∈ Finset.Nat.antidiagonalTuple n k) :
    (∏ m : Fin n, b (e m)) ≤ antidiagonalTupleGrid b k := by
  rw [antidiagonalTupleGrid]
  have h1 : (∏ m : Fin n, b (e m)) ≤
      ∑ e' ∈ Finset.Nat.antidiagonalTuple n k, ∏ m : Fin n, b (e' m) :=
    Finset.single_le_sum (f := fun e' : Fin n → ℕ => ∏ m : Fin n, b (e' m))
      (fun e' _ => Finset.prod_nonneg (fun m _ => hb _)) he
  refine le_trans h1 ?_
  exact Finset.single_le_sum
    (f := fun n' : ℕ => ∑ e' ∈ Finset.Nat.antidiagonalTuple n' k, ∏ m : Fin n', b (e' m))
    (fun n' _ => Finset.sum_nonneg (fun e' _ => Finset.prod_nonneg (fun m _ => hb _)))
    (Finset.mem_range.mpr hn)

theorem antidiagonalTupleGrid_mul_le (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (j k : ℕ) :
    antidiagonalTupleGrid b j * antidiagonalTupleGrid b k ≤
      (antidiagonalTupleGridCount j * antidiagonalTupleGridCount k) *
        antidiagonalTupleGrid b (j + k) := by
  classical
  have hpair : ∀ n ∈ Finset.range (j + 1), ∀ e ∈ Finset.Nat.antidiagonalTuple n j,
      ∀ n' ∈ Finset.range (k + 1), ∀ e' ∈ Finset.Nat.antidiagonalTuple n' k,
      (∏ m : Fin n, b (e m)) * (∏ m : Fin n', b (e' m)) ≤
        antidiagonalTupleGrid b (j + k) := by
    intro n hn e he n' hn' e' he'
    have happend : (∏ m : Fin n, b (e m)) * (∏ m : Fin n', b (e' m)) =
        ∏ m : Fin (n + n'), b (Fin.append e e' m) := by
      rw [Fin.prod_univ_add]
      congr 1
      · exact Finset.prod_congr rfl (fun m _ => by rw [Fin.append_left])
      · exact Finset.prod_congr rfl (fun m _ => by rw [Fin.append_right])
    rw [happend]
    have hmem : Fin.append e e' ∈ Finset.Nat.antidiagonalTuple (n + n') (j + k) := by
      rw [Finset.Nat.mem_antidiagonalTuple] at he he' ⊢
      rw [Fin.sum_univ_add]
      have h1 : (∑ m : Fin n, Fin.append e e' (Fin.castAdd n' m)) = j := by
        rw [← he]
        exact Finset.sum_congr rfl (fun m _ => by rw [Fin.append_left])
      have h2 : (∑ m : Fin n', Fin.append e e' (Fin.natAdd n m)) = k := by
        rw [← he']
        exact Finset.sum_congr rfl (fun m _ => by rw [Fin.append_right])
      rw [h1, h2]
    have hnn' : n + n' < j + k + 1 := by
      rw [Finset.mem_range] at hn hn'
      omega
    exact prodTerm_le_antidiagonalTupleGrid b hb (j + k) (n + n') hnn' _ hmem
  calc antidiagonalTupleGrid b j * antidiagonalTupleGrid b k
      = ∑ n ∈ Finset.range (j + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n j,
          ((∏ m : Fin n, b (e m)) * antidiagonalTupleGrid b k) := by
        rw [antidiagonalTupleGrid, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun n _ => by rw [Finset.sum_mul])
    _ ≤ ∑ n ∈ Finset.range (j + 1), ∑ e ∈ Finset.Nat.antidiagonalTuple n j,
          (antidiagonalTupleGridCount k * antidiagonalTupleGrid b (j + k)) := by
        refine Finset.sum_le_sum (fun n hn => Finset.sum_le_sum (fun e he => ?_))
        calc (∏ m : Fin n, b (e m)) * antidiagonalTupleGrid b k
            = ∑ n' ∈ Finset.range (k + 1), ∑ e' ∈ Finset.Nat.antidiagonalTuple n' k,
                ((∏ m : Fin n, b (e m)) * ∏ m : Fin n', b (e' m)) := by
              rw [antidiagonalTupleGrid, Finset.mul_sum]
              exact Finset.sum_congr rfl (fun n' _ => by rw [Finset.mul_sum])
          _ ≤ ∑ n' ∈ Finset.range (k + 1), ∑ e' ∈ Finset.Nat.antidiagonalTuple n' k,
                antidiagonalTupleGrid b (j + k) := by
              refine Finset.sum_le_sum (fun n' hn' => Finset.sum_le_sum (fun e' he' => ?_))
              exact hpair n hn e he n' hn' e' he'
          _ = antidiagonalTupleGridCount k * antidiagonalTupleGrid b (j + k) := by
              rw [antidiagonalTupleGridCount, Finset.sum_mul]
              exact Finset.sum_congr rfl (fun n' _ => by
                rw [Finset.sum_const, nsmul_eq_mul])
    _ = ∑ n ∈ Finset.range (j + 1), ((Finset.Nat.antidiagonalTuple n j).card : ℝ) *
          (antidiagonalTupleGridCount k * antidiagonalTupleGrid b (j + k)) := by
        exact Finset.sum_congr rfl (fun n _ => by rw [Finset.sum_const, nsmul_eq_mul])
    _ = (antidiagonalTupleGridCount j * antidiagonalTupleGridCount k) *
          antidiagonalTupleGrid b (j + k) := by
        rw [show (antidiagonalTupleGridCount j * antidiagonalTupleGridCount k) *
            antidiagonalTupleGrid b (j + k) =
            antidiagonalTupleGridCount j *
              (antidiagonalTupleGridCount k * antidiagonalTupleGrid b (j + k)) from by
          ring]
        rw [show antidiagonalTupleGridCount j = ∑ n ∈ Finset.range (j + 1),
            ((Finset.Nat.antidiagonalTuple n j).card : ℝ) from rfl]
        rw [Finset.sum_mul]

noncomputable def antidiagonalTupleGridWindow (b : ℕ → ℝ) (w : ℕ) : ℝ :=
  ∑ k ∈ Finset.range w, antidiagonalTupleGrid b k

lemma antidiagonalTupleGridWindow_nonneg (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (w : ℕ) :
    0 ≤ antidiagonalTupleGridWindow b w :=
  Finset.sum_nonneg (fun k _ => antidiagonalTupleGrid_nonneg b hb k)

lemma antidiagonalTupleGridWindow_mono (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) {w w' : ℕ}
    (h : w ≤ w') :
    antidiagonalTupleGridWindow b w ≤ antidiagonalTupleGridWindow b w' :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    (fun k _ _ => antidiagonalTupleGrid_nonneg b hb k)

lemma antidiagonalTupleGrid_le_window (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) {k w : ℕ}
    (hk : k < w) :
    antidiagonalTupleGrid b k ≤ antidiagonalTupleGridWindow b w :=
  Finset.single_le_sum (fun k' _ => antidiagonalTupleGrid_nonneg b hb k')
    (Finset.mem_range.mpr hk)

lemma one_le_antidiagonalTupleGridWindow (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) {w : ℕ}
    (hw : 0 < w) : 1 ≤ antidiagonalTupleGridWindow b w := by
  rw [← antidiagonalTupleGrid_zero b]
  exact antidiagonalTupleGrid_le_window b hb hw

noncomputable def antidiagonalTupleGridWindowMulConst (a c : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (a + 1), ∑ k ∈ Finset.range (c + 1),
    antidiagonalTupleGridCount j * antidiagonalTupleGridCount k

lemma antidiagonalTupleGridWindowMulConst_nonneg (a c : ℕ) :
    0 ≤ antidiagonalTupleGridWindowMulConst a c :=
  Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ =>
    mul_nonneg (antidiagonalTupleGridCount_nonneg j) (antidiagonalTupleGridCount_nonneg k)))

theorem antidiagonalTupleGridWindow_mul_le (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (a c : ℕ) :
    antidiagonalTupleGridWindow b (a + 1) * antidiagonalTupleGridWindow b (c + 1) ≤
      antidiagonalTupleGridWindowMulConst a c * antidiagonalTupleGridWindow b (a + c + 1) := by
  calc antidiagonalTupleGridWindow b (a + 1) * antidiagonalTupleGridWindow b (c + 1)
      = ∑ j ∈ Finset.range (a + 1), ∑ k ∈ Finset.range (c + 1),
          antidiagonalTupleGrid b j * antidiagonalTupleGrid b k := by
        rw [antidiagonalTupleGridWindow, antidiagonalTupleGridWindow, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum])
    _ ≤ ∑ j ∈ Finset.range (a + 1), ∑ k ∈ Finset.range (c + 1),
          (antidiagonalTupleGridCount j * antidiagonalTupleGridCount k) *
            antidiagonalTupleGridWindow b (a + c + 1) := by
        refine Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun k hk => ?_))
        refine le_trans (antidiagonalTupleGrid_mul_le b hb j k) ?_
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (antidiagonalTupleGridCount_nonneg j)
            (antidiagonalTupleGridCount_nonneg k))
        refine antidiagonalTupleGrid_le_window b hb ?_
        rw [Finset.mem_range] at hj hk
        omega
    _ = antidiagonalTupleGridWindowMulConst a c *
          antidiagonalTupleGridWindow b (a + c + 1) := by
        rw [antidiagonalTupleGridWindowMulConst, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_mul])

noncomputable def antidiagonalTupleGridWindowShiftConstant (Λ : ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (k + 1), Λ ^ m * antidiagonalTupleGridCount m

lemma antidiagonalTupleGridWindowShiftConstant_nonneg {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (k : ℕ) : 0 ≤ antidiagonalTupleGridWindowShiftConstant Λ k :=
  Finset.sum_nonneg (fun m _ => mul_nonneg (pow_nonneg hΛ0 m)
    (antidiagonalTupleGridCount_nonneg m))

private lemma prodShift {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) {Λ : ℝ} (hΛ1 : 1 ≤ Λ)
    (h0 : b 0 ≤ Λ) (h1 : b 1 ≤ Λ) {n m : ℕ} (hn : n ≤ m) (hm : 1 ≤ m)
    (e : Fin n → ℕ) (he : ∑ q, e q = m) :
    (∏ q : Fin n, b (e q)) ≤
      Λ ^ m * antidiagonalTupleGridWindow (fun j => b (j + 1)) m := by
  classical
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hΛ1
  set b' : ℕ → ℝ := fun j => b (j + 1) with hb'def
  have hb'nn : ∀ j, 0 ≤ b' j := fun j => hb _
  set W : ℝ := antidiagonalTupleGridWindow b' m with hWdef
  have hW1 : (1 : ℝ) ≤ W :=
    one_le_antidiagonalTupleGridWindow b' hb'nn (by omega)
  have hWnn : (0 : ℝ) ≤ W := le_trans zero_le_one hW1
  set S : Finset (Fin n) := Finset.univ.filter (fun q => 2 ≤ e q) with hSdef
  set Sc : Finset (Fin n) := Finset.univ.filter (fun q => ¬ (2 ≤ e q)) with hScdef
  set mT : ℕ := ∑ q ∈ S, (e q - 1) with hmTdef
  have hSe : ∀ q ∈ S, 2 ≤ e q := by
    intro q hq; rw [hSdef, Finset.mem_filter] at hq; exact hq.2
  have hSsum : ∑ q ∈ S, e q ≤ m := by
    rw [← he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun q _ _ => Nat.zero_le _)
  have hmT_add : mT + S.card = ∑ q ∈ S, e q := by
    rw [hmTdef, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun q hq => by have := hSe q hq; omega)
  have hcardS : S.card ≤ mT := by
    rw [hmTdef, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun q hq => by have := hSe q hq; omega)
  have hmT_lt : mT < m := by
    rcases Nat.eq_zero_or_pos S.card with hc | hc
    · have hS0 : S = ∅ := Finset.card_eq_zero.mp hc
      have hz : mT = 0 := by rw [hmTdef, hS0, Finset.sum_empty]
      omega
    · omega
  obtain ⟨f, hsum_f, hprod_f⟩ : ∃ f : Fin S.card → ℕ,
      (∑ i, f i = mT) ∧ (∏ i, b' (f i)) = ∏ q ∈ S, b (e q) := by
    refine ⟨fun i => e ((S.equivFin.symm i : {x // x ∈ S}) : Fin n) - 1, ?_, ?_⟩
    · have h1 : (∑ i : Fin S.card,
            (e ((S.equivFin.symm i : {x // x ∈ S}) : Fin n) - 1)) =
          ∑ q : {x // x ∈ S}, (e (q : Fin n) - 1) :=
        Fintype.sum_equiv S.equivFin.symm _ _ (fun i => rfl)
      rw [h1, hmTdef]
      exact Finset.sum_coe_sort S (fun q => e q - 1)
    · have h1 : (∏ i : Fin S.card,
            b' (e ((S.equivFin.symm i : {x // x ∈ S}) : Fin n) - 1)) =
          ∏ q : {x // x ∈ S}, b' (e (q : Fin n) - 1) :=
        Fintype.prod_equiv S.equivFin.symm _ _ (fun i => rfl)
      rw [h1, Finset.prod_coe_sort S (fun q => b' (e q - 1))]
      refine Finset.prod_congr rfl (fun q hq => ?_)
      have h2 := hSe q hq
      simp only [hb'def]
      congr 1
      omega
  have hmem : f ∈ Finset.Nat.antidiagonalTuple S.card mT :=
    Finset.Nat.mem_antidiagonalTuple.mpr hsum_f
  have hbig : (∏ q ∈ S, b (e q)) ≤ W := by
    rw [← hprod_f, hWdef]
    refine le_trans
      (prodTerm_le_antidiagonalTupleGrid b' hb'nn mT S.card (by omega) f hmem) ?_
    exact antidiagonalTupleGrid_le_window b' hb'nn hmT_lt
  have hsmall : (∏ q ∈ Sc, b (e q)) ≤ Λ ^ Sc.card := by
    calc (∏ q ∈ Sc, b (e q))
        ≤ ∏ _q ∈ Sc, Λ := by
          refine Finset.prod_le_prod₀ (fun q _ => hb _) (fun q hq => ?_)
          rw [hScdef, Finset.mem_filter] at hq
          have hq2 : e q = 0 ∨ e q = 1 := by omega
          rcases hq2 with h | h <;> rw [h]
          · exact h0
          · exact h1
      _ = Λ ^ Sc.card := by rw [Finset.prod_const]
  have hSc_le : Sc.card ≤ m := le_trans (le_trans (Finset.card_filter_le _ _)
    (le_of_eq (Finset.card_univ.trans (Fintype.card_fin n)))) hn
  have hpow : Λ ^ Sc.card ≤ Λ ^ m := pow_le_pow_right₀ hΛ1 hSc_le
  have hsplit : (∏ q : Fin n, b (e q)) = (∏ q ∈ S, b (e q)) * ∏ q ∈ Sc, b (e q) := by
    rw [hSdef, hScdef]
    exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun q => 2 ≤ e q)
      (fun q => b (e q))).symm
  rw [hsplit]
  calc (∏ q ∈ S, b (e q)) * ∏ q ∈ Sc, b (e q)
      ≤ W * Λ ^ m := by
        refine mul_le_mul hbig (le_trans hsmall hpow) (Finset.prod_nonneg (fun q _ => hb _)) hWnn
    _ = Λ ^ m * W := by ring

private lemma gridShift {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) {Λ : ℝ} (hΛ1 : 1 ≤ Λ)
    (h0 : b 0 ≤ Λ) (h1 : b 1 ≤ Λ) {m : ℕ} (hm1 : 1 ≤ m) :
    antidiagonalTupleGrid b m ≤
      Λ ^ m * antidiagonalTupleGridCount m *
        antidiagonalTupleGridWindow (fun j => b (j + 1)) m := by
  classical
  have hb'nn : ∀ j, 0 ≤ (fun j => b (j + 1)) j := fun j => hb _
  set W : ℝ := antidiagonalTupleGridWindow (fun j => b (j + 1)) m with hWdef
  rw [antidiagonalTupleGrid, antidiagonalTupleGridCount]
  have hterm : ∀ n' ∈ Finset.range (m + 1),
      (∑ e ∈ Finset.Nat.antidiagonalTuple n' m, ∏ q : Fin n', b (e q)) ≤
        ((Finset.Nat.antidiagonalTuple n' m).card : ℝ) * (Λ ^ m * W) := by
    intro n' hn'
    have hn'le : n' ≤ m := by have := Finset.mem_range.mp hn'; omega
    calc (∑ e ∈ Finset.Nat.antidiagonalTuple n' m, ∏ q : Fin n', b (e q))
        ≤ ∑ _e ∈ Finset.Nat.antidiagonalTuple n' m, Λ ^ m * W := by
          refine Finset.sum_le_sum (fun e he => ?_)
          exact prodShift hb hΛ1 h0 h1 hn'le hm1 e
            (Finset.Nat.mem_antidiagonalTuple.mp he)
      _ = ((Finset.Nat.antidiagonalTuple n' m).card : ℝ) * (Λ ^ m * W) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  calc (∑ n' ∈ Finset.range (m + 1),
          ∑ e ∈ Finset.Nat.antidiagonalTuple n' m, ∏ q : Fin n', b (e q))
      ≤ ∑ n' ∈ Finset.range (m + 1),
          ((Finset.Nat.antidiagonalTuple n' m).card : ℝ) * (Λ ^ m * W) :=
        Finset.sum_le_sum hterm
    _ = Λ ^ m * (∑ n' ∈ Finset.range (m + 1),
          ((Finset.Nat.antidiagonalTuple n' m).card : ℝ)) * W := by
        rw [← Finset.sum_mul]; ring

theorem antidiagonalTupleGridWindowShift {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) {Λ : ℝ} (hΛ1 : 1 ≤ Λ)
    (h0 : b 0 ≤ Λ) (h1 : b 1 ≤ Λ) {k : ℕ} (hk : 1 ≤ k) :
    antidiagonalTupleGridWindow b (k + 1) ≤
      antidiagonalTupleGridWindowShiftConstant Λ k * antidiagonalTupleGridWindow (fun j => b (j + 1)) k := by
  classical
  have hΛ0 : (0 : ℝ) ≤ Λ := le_trans zero_le_one hΛ1
  have hb'nn : ∀ j, 0 ≤ (fun j => b (j + 1)) j := fun j => hb _
  set Wk : ℝ := antidiagonalTupleGridWindow (fun j => b (j + 1)) k with hWkdef
  have hWk_nn : (0 : ℝ) ≤ Wk :=
    antidiagonalTupleGridWindow_nonneg _ hb'nn k
  have hWk_one : (1 : ℝ) ≤ Wk :=
    one_le_antidiagonalTupleGridWindow _ hb'nn (by omega)
  rw [antidiagonalTupleGridWindow, antidiagonalTupleGridWindowShiftConstant, Finset.sum_mul]
  refine Finset.sum_le_sum (fun m hm => ?_)
  have hmk : m ≤ k := by have := Finset.mem_range.mp hm; omega
  have hcoef_nn : (0 : ℝ) ≤ Λ ^ m * antidiagonalTupleGridCount m :=
    mul_nonneg (pow_nonneg hΛ0 m) (antidiagonalTupleGridCount_nonneg m)
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · subst hm0
    rw [antidiagonalTupleGrid_zero, pow_zero, one_mul]
    have hcount : antidiagonalTupleGridCount 0 = 1 := by
      rw [antidiagonalTupleGridCount, Finset.sum_range_one,
        Finset.Nat.antidiagonalTuple_zero_zero]
      norm_num
    rw [hcount, one_mul]
    exact hWk_one
  · refine le_trans (gridShift hb hΛ1 h0 h1 hm1) ?_
    exact mul_le_mul_of_nonneg_left
      (antidiagonalTupleGridWindow_mono _ hb'nn hmk) hcoef_nn


end Combinatorics
end DifferentialGeometry
