module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Algebra.Order.Ring.Defs

@[expose] public section

noncomputable section

open scoped ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Estimates

variable {Idx : Type*} [Fintype Idx]

theorem sum_le_of_le_ofReal_mul
    {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) (C : ι → ℝ) (A : ℝ≥0∞)
    (hC : ∀ j ∈ s, 0 ≤ C j)
    (hbd : ∀ j ∈ s, f j ≤ ENNReal.ofReal (C j) * A) :
    ∑ j ∈ s, f j ≤ ENNReal.ofReal (∑ j ∈ s, C j) * A := by
  classical
  calc ∑ j ∈ s, f j
      ≤ ∑ j ∈ s, ENNReal.ofReal (C j) * A := Finset.sum_le_sum hbd
    _ = (∑ j ∈ s, ENNReal.ofReal (C j)) * A := by rw [Finset.sum_mul]
    _ = ENNReal.ofReal (∑ j ∈ s, C j) * A := by
        rw [ENNReal.ofReal_sum_of_nonneg hC]

theorem sum_range_mul_sum_range_le_of_add_le
    {R : Type*} [CommSemiring R] [LinearOrder R] [IsOrderedRing R]
    (a : ℕ → R) (ha : ∀ j, 0 ≤ a j)
    (n p q : ℕ) (hp : p ≤ n + 2) (hq : q ≤ n + 2) (hpq : p + q ≤ 2 * n + 3) :
    (∑ j ∈ Finset.range p, a j) * (∑ j ∈ Finset.range q, a j) ≤
      (∑ j ∈ Finset.range (n + 1), a j) * (∑ j ∈ Finset.range (n + 2), a j) := by
  classical
  have hsum_nonneg : ∀ m : ℕ, 0 ≤ ∑ j ∈ Finset.range m, a j :=
    fun m => Finset.sum_nonneg (fun j _ => ha j)
  have hmono : ∀ {m m' : ℕ}, m ≤ m' →
      (∑ j ∈ Finset.range m, a j) ≤ ∑ j ∈ Finset.range m', a j := by
    intro m m' hmm'
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hmm') (fun j _ _ => ha j)
  rcases lt_or_ge p (n + 2) with hp_lt | hp_ge
  · have hp' : p ≤ n + 1 := by omega
    exact mul_le_mul (hmono hp') (hmono hq) (hsum_nonneg q) (hsum_nonneg (n + 1))
  · have hq' : q ≤ n + 1 := by omega
    calc
      (∑ j ∈ Finset.range p, a j) * (∑ j ∈ Finset.range q, a j)
          = (∑ j ∈ Finset.range q, a j) * (∑ j ∈ Finset.range p, a j) := mul_comm _ _
      _ ≤ (∑ j ∈ Finset.range (n + 1), a j) *
            (∑ j ∈ Finset.range (n + 2), a j) :=
        mul_le_mul (hmono hq') (hmono hp) (hsum_nonneg p) (hsum_nonneg (n + 1))

theorem finset_sum_le_of_le_ofReal_mul_pow_inv
    {ι : Type*} [Fintype ι] {μ : ℝ} (hμ_pos : 0 < μ) (hμ_le_one : μ ≤ 1)
    (x : ι → ℝ≥0∞) (C : ι → ℝ) (e : ι → ℕ) (R : ℝ≥0∞)
    (hC : ∀ i, 0 ≤ C i)
    (hx : ∀ i, x i ≤ ENNReal.ofReal (C i * (μ⁻¹) ^ e i) * R) :
    (∑ i, x i) ≤
      ENNReal.ofReal ((∑ i, C i) * (μ⁻¹) ^ (Finset.univ.sup e)) * R := by
  classical
  have hμ_inv_nonneg : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ_pos.le
  have hμ_inv_ge_one : 1 ≤ μ⁻¹ := (one_le_inv₀ hμ_pos).2 hμ_le_one
  have hpow_le : ∀ i, (μ⁻¹) ^ e i ≤ (μ⁻¹) ^ (Finset.univ.sup e) := by
    intro i
    exact pow_le_pow_right₀ hμ_inv_ge_one
      (Finset.le_sup (f := e) (Finset.mem_univ i))
  have hterm_nonneg : ∀ i, 0 ≤ C i * (μ⁻¹) ^ e i :=
    fun i => mul_nonneg (hC i) (pow_nonneg hμ_inv_nonneg _)
  have hsum_le : (∑ i, C i * (μ⁻¹) ^ e i) ≤
      (∑ i, C i) * (μ⁻¹) ^ (Finset.univ.sup e) := by
    calc
      (∑ i, C i * (μ⁻¹) ^ e i)
          ≤ ∑ i, C i * (μ⁻¹) ^ (Finset.univ.sup e) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hpow_le i) (hC i))
      _ = (∑ i, C i) * (μ⁻¹) ^ (Finset.univ.sup e) := by
        rw [Finset.sum_mul]
  calc
    ∑ i, x i ≤ ENNReal.ofReal (∑ i, C i * (μ⁻¹) ^ e i) * R := by
      exact sum_le_of_le_ofReal_mul Finset.univ x
        (fun i => C i * (μ⁻¹) ^ e i) R (fun i _ => hterm_nonneg i)
        (fun i _ => hx i)
    _ ≤ ENNReal.ofReal ((∑ i, C i) * (μ⁻¹) ^ (Finset.univ.sup e)) * R :=
      mul_le_mul_left (ENNReal.ofReal_le_ofReal hsum_le) R

theorem sum_four_rotate
    (F : Idx -> Idx -> Idx -> Idx -> Real) :
    (∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx, F a b c d) =
      ∑ b : Idx, ∑ c : Idx, ∑ d : Idx, ∑ a : Idx, F a b c d := by
  calc
    (∑ a : Idx, ∑ b : Idx, ∑ c : Idx, ∑ d : Idx, F a b c d) =
        ∑ b : Idx, ∑ a : Idx, ∑ c : Idx, ∑ d : Idx, F a b c d :=
      Finset.sum_comm
    _ = ∑ b : Idx, ∑ c : Idx, ∑ a : Idx, ∑ d : Idx, F a b c d := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b : Idx, ∑ c : Idx, ∑ d : Idx, ∑ a : Idx, F a b c d := by
      refine Finset.sum_congr rfl fun b _ => ?_
      refine Finset.sum_congr rfl fun c _ => Finset.sum_comm

theorem weight_sum_bound
    {A : Type*} [Fintype A] (K : A → ℝ) (hK : ∀ a, 0 ≤ K a)
    (v : A → ℝ≥0∞) :
    (∑ a, ENNReal.ofReal (K a) * v a) ≤
      ENNReal.ofReal (∑ a, K a) * ∑ a, v a := by
  calc
    (∑ a, ENNReal.ofReal (K a) * v a) ≤
        ∑ a, ENNReal.ofReal (∑ b, K b) * v a := by
      refine Finset.sum_le_sum ?_
      intro a ha
      simpa only [mul_comm] using mul_le_mul_right
        (ENNReal.ofReal_le_ofReal
          (Finset.single_le_sum (fun b _ => hK b) ha)) (v a)
    _ = ENNReal.ofReal (∑ b, K b) * ∑ a, v a := by
      rw [Finset.mul_sum]

theorem weight_sum_pos
    {A : Type*} [Fintype A] [Nonempty A] (K : A → ℝ)
    (hK : ∀ a, 0 < K a) :
    0 < ∑ a, K a := by
  classical
  let a : A := Classical.choice inferInstance
  exact Finset.sum_pos' (fun b _ => (hK b).le)
    ⟨a, Finset.mem_univ a, hK a⟩

end Estimates

namespace Sobolev
namespace Tensor

end Tensor
end Sobolev
end Analysis
end DifferentialGeometry
