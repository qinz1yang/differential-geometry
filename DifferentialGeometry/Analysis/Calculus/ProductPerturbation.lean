module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace DifferentialGeometry.Analysis.Calculus

theorem abs_mul_sub_mul_le {a₁ a₂ b₁ b₂ A B Cₐ Cb J : ℝ}
    (hA : 0 ≤ A) (hCₐ : 0 ≤ Cₐ) (hJ : 0 ≤ J)
    (ha₂ : |a₂| ≤ A) (hb₁ : |b₁| ≤ B)
    (ha : |a₁ - a₂| ≤ Cₐ * J) (hb : |b₁ - b₂| ≤ Cb * J) :
    |a₁ * b₁ - a₂ * b₂| ≤ (Cₐ * B + A * Cb) * J := by
  rw [show a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) by ring]
  calc
    |(a₁ - a₂) * b₁ + a₂ * (b₁ - b₂)| ≤
        |(a₁ - a₂) * b₁| + |a₂ * (b₁ - b₂)| := abs_add_le _ _
    _ = |a₁ - a₂| * |b₁| + |a₂| * |b₁ - b₂| := by rw [abs_mul, abs_mul]
    _ ≤ (Cₐ * J) * B + A * (Cb * J) := add_le_add
      (mul_le_mul ha hb₁ (abs_nonneg _) (mul_nonneg hCₐ hJ))
      (mul_le_mul ha₂ hb (abs_nonneg _) hA)
    _ = (Cₐ * B + A * Cb) * J := by ring

private lemma abs_prod_sub_prod_le_finset {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (a b A B C : ι → ℝ) {J : ℝ}
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hC : ∀ i, 0 ≤ C i) (hJ : 0 ≤ J)
    (ha : ∀ i, |a i| ≤ B i) (hb : ∀ i, |b i| ≤ A i)
    (hd : ∀ i, |a i - b i| ≤ C i * J) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤
      (∑ i ∈ s, C i * (∏ j ∈ s.filter (· < i), A j) *
        (∏ j ∈ s.filter (i < ·), B j)) * J := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert x s hxs ih =>
      have hx_not_mem : x ∉ s := fun h => (lt_irrefl x) (hxs x h)
      have hprodA : ∏ i ∈ s, |a i| ≤ ∏ i ∈ s, B i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ha i
      have hprodB : |∏ i ∈ s, b i| ≤ ∏ i ∈ s, A i := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => hb i
      have hsum_nn : 0 ≤ ∑ i ∈ s, C i * (∏ j ∈ s.filter (· < i), A j) *
          (∏ j ∈ s.filter (i < ·), B j) := by
        refine Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hC i) ?_) ?_
        · exact Finset.prod_nonneg fun j _ => hA j
        · exact Finset.prod_nonneg fun j _ => hB j
      have hterm_nn : ∀ i ∈ s, 0 ≤ C i * (∏ j ∈ s.filter (· < i), A j) *
          (∏ j ∈ s.filter (i < ·), B j) := by
        intro i hi
        exact mul_nonneg (mul_nonneg (hC i)
          (Finset.prod_nonneg fun j _ => hA j))
          (Finset.prod_nonneg fun j _ => hB j)
      rw [Finset.prod_insert hx_not_mem, Finset.prod_insert hx_not_mem]
      rw [show a x * (∏ i ∈ s, a i) - b x * (∏ i ∈ s, b i) =
          ((∏ i ∈ s, a i) - (∏ i ∈ s, b i)) * a x +
            (∏ i ∈ s, b i) * (a x - b x) by ring]
      refine (abs_add_le _ _).trans ?_
      have h₁ : |((∏ i ∈ s, a i) - (∏ i ∈ s, b i)) * a x| ≤
          (∑ i ∈ s, C i * (∏ j ∈ s.filter (· < i), A j) *
            (∏ j ∈ s.filter (i < ·), B j)) * J * B x := by
        rw [abs_mul]
        calc
          |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)| * |a x|
              ≤ ((∑ i ∈ s, C i * (∏ j ∈ s.filter (· < i), A j) *
                  (∏ j ∈ s.filter (i < ·), B j)) * J) * B x :=
                mul_le_mul ih (ha x) (abs_nonneg _)
                  (mul_nonneg hsum_nn hJ)
          _ = (∑ i ∈ s, C i * (∏ j ∈ s.filter (· < i), A j) *
                (∏ j ∈ s.filter (i < ·), B j)) * J * B x := rfl
      have h₂ : |(∏ i ∈ s, b i) * (a x - b x)| ≤
          (∏ i ∈ s, A i) * (C x * J) := by
        rw [abs_mul]
        exact mul_le_mul hprodB (hd x) (abs_nonneg _)
          (Finset.prod_nonneg fun i _ => hA i)
      have hsplit : ∑ i ∈ insert x s, C i * (∏ j ∈ insert x s |>.filter (· < i), A j) *
            (∏ j ∈ insert x s |>.filter (i < ·), B j) =
          B x * (∑ i ∈ s, C i * (∏ j ∈ s.filter (· < i), A j) *
            (∏ j ∈ s.filter (i < ·), B j)) +
          C x * (∏ i ∈ s, A i) := by
        rw [Finset.sum_insert hx_not_mem]
        have hxterm : C x * (∏ j ∈ (insert x s).filter (· < x), A j) *
            (∏ j ∈ (insert x s).filter (x < ·), B j) = C x * (∏ i ∈ s, A i) := by
          have hleft : (insert x s).filter (· < x) = s := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hy, hlt⟩
              rcases hy with rfl | hy
              · exact (lt_irrefl y hlt).elim
              · exact hy
            · intro hy
              exact ⟨Or.inr hy, hxs y hy⟩
          have hright : (insert x s).filter (x < ·) = ∅ := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.notMem_empty, iff_false]
            rintro ⟨rfl | hy, hlt⟩
            · exact lt_irrefl y hlt
            · exact (lt_asymm (hxs y hy) hlt).elim
          rw [hleft, hright, Finset.prod_empty, mul_one]
        have hsum : ∑ i ∈ s, C i * (∏ j ∈ (insert x s).filter (· < i), A j) *
              (∏ j ∈ (insert x s).filter (i < ·), B j) =
            ∑ i ∈ s, B x * (C i * (∏ j ∈ s.filter (· < i), A j) *
              (∏ j ∈ s.filter (i < ·), B j)) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hix : i < x := hxs i hi
          have hleft : (insert x s).filter (· < i) = s.filter (· < i) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hy, hlt⟩
              · exact (lt_asymm hix hlt).elim
              · exact ⟨hy, hlt⟩
            · rintro ⟨hy, hlt⟩
              exact ⟨Or.inr hy, hlt⟩
          have hright : (insert x s).filter (i < ·) = insert x (s.filter (i < ·)) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hy, hlt⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hy, hlt⟩
            · rintro (rfl | ⟨hy, hlt⟩)
              · exact ⟨Or.inl rfl, hix⟩
              · exact ⟨Or.inr hy, hlt⟩
          have hx_not_mem_f : x ∉ s.filter (i < ·) := by
            intro h
            exact hx_not_mem (Finset.mem_filter.mp h).1
          rw [hleft, hright, Finset.prod_insert hx_not_mem_f]
          ring
        rw [hxterm, hsum, Finset.mul_sum]
        ring
      conv_rhs => rw [hsplit]
      have h₁' : ((∑ i ∈ s, C i * (∏ j ∈ s.filter (· < i), A j) *
            (∏ j ∈ s.filter (i < ·), B j)) * J) * B x =
          B x * (∑ i ∈ s, C i * (∏ j ∈ s.filter (· < i), A j) *
            (∏ j ∈ s.filter (i < ·), B j)) * J := by ring
      have h₂' : (∏ i ∈ s, A i) * (C x * J) =
          C x * (∏ i ∈ s, A i) * J := by ring
      calc
        |((∏ i ∈ s, a i) - (∏ i ∈ s, b i)) * a x| +
            |(∏ i ∈ s, b i) * (a x - b x)|
            ≤ (∑ i ∈ s, C i * (∏ j ∈ s.filter (· < i), A j) *
                (∏ j ∈ s.filter (i < ·), B j)) * J * B x +
              (∏ i ∈ s, A i) * (C x * J) := add_le_add h₁ h₂
        _ = (B x * (∑ i ∈ s, C i * (∏ j ∈ s.filter (· < i), A j) *
              (∏ j ∈ s.filter (i < ·), B j)) + C x * (∏ i ∈ s, A i)) * J := by
              rw [h₁', h₂']; ring

theorem abs_prod_sub_prod_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    (a b A B C : ι → ℝ) {J : ℝ}
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (hC : ∀ i, 0 ≤ C i) (hJ : 0 ≤ J)
    (ha : ∀ i, |a i| ≤ B i) (hb : ∀ i, |b i| ≤ A i)
    (hd : ∀ i, |a i - b i| ≤ C i * J) :
    |∏ i, a i - ∏ i, b i| ≤
      (∑ i, C i * (∏ j ∈ Finset.univ.filter (· < i), A j) *
        (∏ j ∈ Finset.univ.filter (i < ·), B j)) * J :=
  abs_prod_sub_prod_le_finset Finset.univ a b A B C hA hB hC hJ ha hb hd

end DifferentialGeometry.Analysis.Calculus
